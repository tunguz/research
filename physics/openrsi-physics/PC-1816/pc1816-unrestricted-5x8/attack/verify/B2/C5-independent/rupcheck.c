/* rupcheck.c -- independent forward RUP checker (verifier C5-independent, track B2 claim C5).
 *
 * Written from scratch for this verification; shares no code with the track's drup_check.c.
 *
 * usage: rupcheck CNF[.gz] PROOF[.gz]
 *
 * Soundness argument: every clause in the database is either an input clause or a lemma that
 * was verified as RUP (reverse unit propagation) w.r.t. the database at the time it was added,
 * so every clause in the database is implied by the input formula.  Deletion lines are IGNORED
 * (keeping more implied clauses cannot make the verdict unsound).  Top-level assigned literals
 * are consequences of the database, hence of the input formula.  The verdict VERIFIED is printed
 * only when unit propagation over the database reaches a conflict with no assumptions, i.e. the
 * empty clause is RUP, which proves the input formula unsatisfiable.  Lemmas that are not RUP
 * (e.g. RAT-only lemmas) are reported as failures; nothing unverified is ever added.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int *a; int n, cap; } vec;
static void vpush(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->a = realloc(v->a, sizeof(int) * v->cap); if (!v->a) { fprintf(stderr, "oom\n"); exit(2); } }
    v->a[v->n++] = x;
}

/* ---------- reading whitespace-separated integers from a (possibly gzipped) file via a pipe */
static FILE *openf(const char *path) {
    size_t L = strlen(path);
    if (L > 3 && strcmp(path + L - 3, ".gz") == 0) {
        char cmd[4096];
        snprintf(cmd, sizeof cmd, "gzip -dc '%s'", path);
        return popen(cmd, "r");
    }
    return fopen(path, "r");
}

/* Reads a file of clauses. Each record: optional 'd' flag, ints, terminated by 0.
 * Lines starting with 'c' are comments; a 'p' line gives the header.
 * Output: flat int array: [flag, len, lits...]* ; flag 0 = add, 1 = delete. */
static void readfile(const char *path, vec *out, int *maxvar, long *hdr_vars, long *hdr_clauses, long *nrec) {
    FILE *f = openf(path);
    if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
    int c;
    vec cur = {0};
    int flag = 0, inrec = 0;
    *nrec = 0;
    while ((c = getc_unlocked(f)) != EOF) {
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') continue;
        if (!inrec && c == 'c') { while ((c = getc_unlocked(f)) != EOF && c != '\n'); continue; }
        if (!inrec && c == 'p') {
            char buf[256]; int k = 0;
            while ((c = getc_unlocked(f)) != EOF && c != '\n' && k < 255) buf[k++] = (char)c;
            buf[k] = 0;
            if (sscanf(buf, " cnf %ld %ld", hdr_vars, hdr_clauses) != 2) { fprintf(stderr, "bad header\n"); exit(2); }
            continue;
        }
        if (!inrec && c == 'd') { flag = 1; inrec = 1; continue; }
        int neg = 0;
        if (c == '-') { neg = 1; c = getc_unlocked(f); }
        if (c < '0' || c > '9') { fprintf(stderr, "parse error in %s (char %d)\n", path, c); exit(2); }
        long x = 0;
        while (c >= '0' && c <= '9') { x = 10 * x + (c - '0'); c = getc_unlocked(f); }
        if (x > 100000000) { fprintf(stderr, "literal too large\n"); exit(2); }
        inrec = 1;
        if (x == 0) {
            vpush(out, flag); vpush(out, cur.n);
            for (int i = 0; i < cur.n; i++) vpush(out, cur.a[i]);
            cur.n = 0; flag = 0; inrec = 0; (*nrec)++;
        } else {
            int l = neg ? -(int)x : (int)x;
            if ((int)x > *maxvar) *maxvar = (int)x;
            vpush(&cur, l);
        }
        if (c == EOF) break;
    }
    if (inrec) { fprintf(stderr, "unterminated record at end of %s\n", path); exit(2); }
    free(cur.a);
    size_t L = strlen(path);
    if (L > 3 && strcmp(path + L - 3, ".gz") == 0) { int st = pclose(f); if (st != 0) { fprintf(stderr, "gzip failed on %s\n", path); exit(2); } }
    else fclose(f);
}

/* ---------- solver state */
static int nv;
static signed char *val;     /* val[v] in {-1,0,1} */
static vec *watch;           /* watch[lidx] = clause refs (offsets into arena) */
static vec arena;            /* clause: [size, lits...] */
static int *trail; static int tsz = 0, qhead = 0;
static int conflict_top = 0;

static inline int lidx(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int lval(int l) { int v = val[l > 0 ? l : -l]; return l > 0 ? v : -v; }
static inline void assign(int l) { val[l > 0 ? l : -l] = (signed char)(l > 0 ? 1 : -1); trail[tsz++] = l; }

/* returns 1 on conflict */
static int propagate(void) {
    while (qhead < tsz) {
        int p = trail[qhead++];
        int fl = -p;                    /* literal that became false */
        vec *w = &watch[lidx(fl)];
        int i = 0, j = 0, n = w->n;
        while (i < n) {
            int cr = w->a[i++];
            int *cl = arena.a + cr + 1;
            int sz = arena.a[cr];
            if (cl[0] == fl) { cl[0] = cl[1]; cl[1] = fl; }
            if (lval(cl[0]) == 1) { w->a[j++] = cr; continue; }
            int found = 0;
            for (int k = 2; k < sz; k++) {
                if (lval(cl[k]) != -1) {
                    int t = cl[1]; cl[1] = cl[k]; cl[k] = t;
                    vpush(&watch[lidx(cl[1])], cr);
                    found = 1; break;
                }
            }
            if (found) continue;
            w->a[j++] = cr;
            if (lval(cl[0]) == -1) {        /* conflict */
                while (i < n) w->a[j++] = w->a[i++];
                w->n = j;
                return 1;
            }
            assign(cl[0]);
        }
        w->n = j;
    }
    return 0;
}

static void backtrack(int to) {
    while (tsz > to) { int l = trail[--tsz]; val[l > 0 ? l : -l] = 0; }
    qhead = tsz;
}

/* dedup literals in place; returns new size, or -1 if tautology */
static int normalize(int *l, int n, int *mark) {
    int m = 0;
    for (int i = 0; i < n; i++) {
        int x = l[i], v = x > 0 ? x : -x, s = x > 0 ? 1 : 2;
        if (mark[v] == s) continue;
        if (mark[v] == 3 - s) { for (int k = 0; k < i; k++) mark[l[k] > 0 ? l[k] : -l[k]] = 0; for (int k = 0; k < m; k++) mark[l[k] > 0 ? l[k] : -l[k]] = 0; return -1; }
        mark[v] = s; l[m++] = x;
    }
    for (int k = 0; k < m; k++) mark[l[k] > 0 ? l[k] : -l[k]] = 0;
    return m;
}

/* store clause in arena (no watch); returns ref */
static int store(int *l, int n) {
    int cr = arena.n;
    vpush(&arena, n);
    for (int i = 0; i < n; i++) vpush(&arena, l[i]);
    return cr;
}

/* add a verified lemma (or input clause after initial load) at top level with proper watches */
static void add_top(int *l, int n) {
    if (conflict_top) return;
    /* order: true literals first, then unassigned, then false */
    int *tmp = malloc(sizeof(int) * (n > 0 ? n : 1)); int m = 0;
    for (int i = 0; i < n; i++) if (lval(l[i]) == 1) tmp[m++] = l[i];
    for (int i = 0; i < n; i++) if (lval(l[i]) == 0) tmp[m++] = l[i];
    int nonfalse = m;
    for (int i = 0; i < n; i++) if (lval(l[i]) == -1) tmp[m++] = l[i];
    if (nonfalse == 0) { conflict_top = 1; free(tmp); return; }
    if (n == 1) {
        if (lval(tmp[0]) == 0) { assign(tmp[0]); if (propagate()) conflict_top = 1; }
        free(tmp); return;
    }
    int cr = store(tmp, n);
    int *cl = arena.a + cr + 1;
    vpush(&watch[lidx(cl[0])], cr);
    vpush(&watch[lidx(cl[1])], cr);
    if (nonfalse == 1 && lval(cl[0]) == 0) { assign(cl[0]); if (propagate()) conflict_top = 1; }
    free(tmp);
}

/* RUP test of clause l (already normalized, non-tautological) */
static int rup(int *l, int n) {
    int saved = tsz;
    int ok = 0;
    for (int i = 0; i < n; i++) {
        int v = lval(l[i]);
        if (v == 1) { ok = 1; break; }
        if (v == 0) assign(-l[i]);
    }
    if (!ok) ok = propagate();
    backtrack(saved);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: rupcheck CNF PROOF\n"); return 2; }
    vec F = {0}, Pf = {0};
    int maxvar = 0; long hv = -1, hc = -1, nF = 0, nP = 0, hv2 = -1, hc2 = -1;
    readfile(argv[1], &F, &maxvar, &hv, &hc, &nF);
    readfile(argv[2], &Pf, &maxvar, &hv2, &hc2, &nP);
    if (hc >= 0 && hc != nF) { printf("c WARNING: header says %ld clauses, read %ld\n", hc, nF); }
    if (hv >= 0 && maxvar > hv) printf("c note: proof/formula uses variable %d > header %ld\n", maxvar, hv);
    nv = maxvar + 1;
    val = calloc(nv + 1, 1);
    watch = calloc(2 * (nv + 1) + 2, sizeof(vec));
    trail = malloc(sizeof(int) * (nv + 2));
    int *mark = calloc(nv + 1, sizeof(int));
    long taut_in = 0, units_in = 0, empty_in = 0, stored = 0;
    /* phase 1: load input clauses (watches on first two literals), then full propagation */
    for (long p = 0; p < F.n;) {
        int flag = F.a[p], n = F.a[p + 1]; int *l = F.a + p + 2; p += 2 + n;
        if (flag) { fprintf(stderr, "deletion in CNF\n"); return 2; }
        int m = normalize(l, n, mark);
        if (m < 0) { taut_in++; continue; }
        if (m == 0) { empty_in++; conflict_top = 1; continue; }
        if (m == 1) {
            units_in++;
            int v = lval(l[0]);
            if (v == -1) conflict_top = 1; else if (v == 0) assign(l[0]);
            continue;
        }
        int cr = store(l, m);
        vpush(&watch[lidx(arena.a[cr + 1])], cr);
        vpush(&watch[lidx(arena.a[cr + 2])], cr);
        stored++;
    }
    if (!conflict_top && propagate()) conflict_top = 1;
    printf("c formula %s: header vars %ld clauses %ld; read %ld clauses (%ld stored, %ld units, %ld tautologies, %ld empty); top-level trail %d%s\n",
           argv[1], hv, hc, nF, stored, units_in, taut_in, empty_in, tsz, conflict_top ? "; INPUT CONFLICT AT TOP LEVEL" : "");
    long lemmas = 0, dels = 0, taut = 0, fails = 0, at = -1, emptyline = -1;
    long idx = 0;
    for (long p = 0; p < Pf.n && !conflict_top;) {
        int flag = Pf.a[p], n = Pf.a[p + 1]; int *l = Pf.a + p + 2; p += 2 + n;
        if (flag) { dels++; continue; }
        idx++; lemmas++;
        int m = normalize(l, n, mark);
        if (m < 0) { taut++; continue; }
        if (m == 0) emptyline = idx;
        if (!rup(l, m)) {
            fails++;
            if (fails <= 5) { printf("c FAIL: lemma %ld (size %d) is not RUP:", idx, m); for (int k = 0; k < m && k < 12; k++) printf(" %d", l[k]); printf("\n"); }
            continue;   /* never added */
        }
        if (m == 0) { conflict_top = 1; at = idx; break; }
        add_top(l, m);
        if (conflict_top) { at = idx; break; }
    }
    printf("c proof %s: %ld records; %ld lemmas checked, %ld deletions ignored, %ld tautologies, %ld RUP failures; explicit empty clause at lemma %ld; top-level conflict at lemma %ld\n",
           argv[2], nP, lemmas, dels, taut, fails, emptyline, at);
    if (conflict_top && fails == 0) { printf("s VERIFIED\n"); return 0; }
    if (conflict_top) { printf("s VERIFIED-WITH-SKIPPED-LEMMAS (UNSAT is still proven: unverified lemmas were never added)\n"); return 0; }
    printf("s NOT VERIFIED\n");
    return 1;
}
