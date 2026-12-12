/* Forward DRUP checker (independent of drat-trim), written for the C1 audit.
 * usage: rupcheck CNF PROOF        (plain-text DIMACS CNF and DRAT proof; use <(gzip -dc ...))
 * Every added lemma must be RUP (reverse unit propagation) w.r.t. the original clauses plus all
 * previously added lemmas.  Deletion lines ('d ...') are IGNORED: this is sound, because unit
 * propagation is monotone in the clause set, so a lemma that is RUP w.r.t. the solver's (smaller)
 * database is RUP w.r.t. our superset, and every clause in our database is implied by the CNF.
 * (RAT-only lemmas would be reported as failures; none are expected from CaDiCaL.)
 * The proof is accepted iff every lemma is RUP and the empty clause is reached (top-level conflict).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int *a; int n, cap; } vec;
static void vpush(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->a = realloc(v->a, sizeof(int) * v->cap); }
    v->a[v->n++] = x;
}

static int nv = 0;
static vec store;            /* all literals of all clauses (literal indices) */
static vec off, len;         /* clause offset / length */
static vec *watches;         /* per literal index */
static signed char *val;     /* per literal index: 1 true, -1 false, 0 unassigned */
static int *trail; static int tsz = 0, qhead = 0;
static int inconsistent = 0;

static inline int L(int d) { return d > 0 ? 2 * d : 2 * (-d) + 1; }

static inline void assign(int p) { val[p] = 1; val[p ^ 1] = -1; trail[tsz++] = p; }

/* returns 1 on conflict */
static int propagate(void) {
    while (qhead < tsz) {
        int p = trail[qhead++];
        int fl = p ^ 1;
        vec *ws = &watches[fl];
        int i, j = 0, n = ws->n;
        for (i = 0; i < n; i++) {
            int c = ws->a[i];
            int *cl = store.a + off.a[c];
            int cn = len.a[c];
            if (cl[0] == fl) { cl[0] = cl[1]; cl[1] = fl; }
            if (val[cl[0]] == 1) { ws->a[j++] = c; continue; }
            int k, found = 0;
            for (k = 2; k < cn; k++) {
                if (val[cl[k]] != -1) {
                    int t = cl[1]; cl[1] = cl[k]; cl[k] = t;
                    vpush(&watches[cl[1]], c);
                    found = 1; break;
                }
            }
            if (found) continue;
            ws->a[j++] = c;
            if (val[cl[0]] == -1) {           /* conflict */
                for (i = i + 1; i < n; i++) ws->a[j++] = ws->a[i];
                ws->n = j;
                return 1;
            }
            assign(cl[0]);
        }
        ws->n = j;
    }
    return 0;
}

/* add a clause (literal indices in buf, deduplicated, no tautology) to the top-level database */
static void add_clause(int *buf, int n) {
    int i, nf = 0;
    if (inconsistent) return;
    for (i = 0; i < n; i++) if (val[buf[i]] == 1) return;      /* satisfied at top level forever */
    /* move non-false literals to the front */
    for (i = 0; i < n; i++) if (val[buf[i]] != -1) { int t = buf[nf]; buf[nf] = buf[i]; buf[i] = t; nf++; }
    if (nf == 0) { inconsistent = 1; return; }
    if (nf == 1) {
        assign(buf[0]);
        if (propagate()) inconsistent = 1;
        return;
    }
    int c = off.n;
    vpush(&off, store.n); vpush(&len, n);
    for (i = 0; i < n; i++) vpush(&store, buf[i]);
    vpush(&watches[buf[0]], c);
    vpush(&watches[buf[1]], c);
}

/* RUP check of a lemma; returns 1 if RUP */
static int rup(int *buf, int n) {
    int i, ok = 0;
    if (inconsistent) return 1;
    for (i = 0; i < n; i++) if (val[buf[i]] == 1) return 1;
    int save = tsz;
    for (i = 0; i < n; i++) if (val[buf[i]] == 0) assign(buf[i] ^ 1);
    int saveq = qhead;
    qhead = save;   /* propagate the new assumptions (top level is already fully propagated) */
    ok = propagate();
    (void)saveq;
    while (tsz > save) { int p = trail[--tsz]; val[p] = 0; val[p ^ 1] = 0; }
    qhead = save;
    return ok;
}

static int readclause(FILE *f, int *buf, int *n, int *isdel, int maxn) {
    /* returns 0 at EOF; handles 'd' prefix, comments, header */
    int c;
    *n = 0; *isdel = 0;
    for (;;) {
        c = fgetc(f);
        while (c == ' ' || c == '\t' || c == '\n' || c == '\r') c = fgetc(f);
        if (c == EOF) return 0;
        if (c == 'c' || c == 'p') { while (c != '\n' && c != EOF) c = fgetc(f); continue; }
        if (c == 'd') { *isdel = 1; continue; }
        ungetc(c, f);
        int x;
        while (fscanf(f, "%d", &x) == 1) {
            if (x == 0) return 1;
            if (*n >= maxn) { fprintf(stderr, "clause too long\n"); exit(2); }
            buf[(*n)++] = x;
        }
        fprintf(stderr, "parse error\n"); exit(2);
    }
}

static int normalize(int *raw, int n, int *buf, unsigned char *mark) {
    /* convert to literal indices, dedupe; return -1 if tautology */
    int i, m = 0, taut = 0;
    for (i = 0; i < n; i++) {
        int p = L(raw[i]);
        if (abs(raw[i]) > nv) { fprintf(stderr, "variable %d > nv %d\n", abs(raw[i]), nv); exit(2); }
        if (mark[p]) continue;
        if (mark[p ^ 1]) taut = 1;
        mark[p] = 1; buf[m++] = p;
    }
    for (i = 0; i < m; i++) mark[buf[i]] = 0;
    return taut ? -1 : m;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: rupcheck CNF PROOF\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("cnf"); return 2; }
    int ncl = 0;
    char line[256];
    /* header */
    for (;;) {
        if (!fgets(line, sizeof line, f)) { fprintf(stderr, "no header\n"); return 2; }
        if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nv, &ncl); break; }
    }
    watches = calloc(2 * (nv + 1) + 2, sizeof(vec));
    val = calloc(2 * (nv + 1) + 2, 1);
    trail = malloc(sizeof(int) * (2 * (nv + 1) + 2));
    unsigned char *mark = calloc(2 * (nv + 1) + 2, 1);
    int maxn = 100000;
    int *raw = malloc(sizeof(int) * maxn), *buf = malloc(sizeof(int) * maxn);
    int n, isdel, cnt = 0;
    while (readclause(f, raw, &n, &isdel, maxn)) {
        int m = normalize(raw, n, buf, mark);
        cnt++;
        if (m < 0) continue;
        add_clause(buf, m);
    }
    fclose(f);
    fprintf(stderr, "read %d clauses (header says %d), nv=%d, inconsistent after CNF: %d\n", cnt, ncl, nv, inconsistent);
    FILE *g = fopen(argv[2], "r");
    if (!g) { perror("proof"); return 2; }
    long added = 0, deleted = 0, failed = 0, empty_seen = 0, firstfail = -1;
    while (readclause(g, raw, &n, &isdel, maxn)) {
        if (isdel) { deleted++; continue; }
        added++;
        int m = normalize(raw, n, buf, mark);
        if (m < 0) continue;
        if (!rup(buf, m)) {
            failed++;
            if (firstfail < 0) firstfail = added;
            if (failed <= 5) fprintf(stderr, "lemma %ld (len %d) is NOT RUP\n", added, m);
            /* do not add a failing lemma */
            continue;
        }
        if (m == 0) { empty_seen = 1; if (!inconsistent) { fprintf(stderr, "empty clause claimed but no top-level conflict?\n"); } }
        add_clause(buf, m);
        if (added % 50000 == 0) fprintf(stderr, "checked %ld lemmas, failures %ld\n", added, failed);
    }
    fclose(g);
    int verified = (failed == 0 && inconsistent);
    printf("{\"lemmas_added\": %ld, \"deletions_ignored\": %ld, \"non_rup\": %ld, \"first_failure\": %ld, "
           "\"empty_clause_line_seen\": %ld, \"top_level_conflict\": %d, \"VERIFIED_UNSAT\": %s}\n",
           added, deleted, failed, firstfail, empty_seen, inconsistent, verified ? "true" : "false");
    return verified ? 0 : 1;
}
