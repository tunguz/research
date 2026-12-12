/*
 * rupcheck.c -- independent forward RUP (DRUP/DRAT-addition) proof checker.
 * Written from scratch for the C6 adversarial verification (does not reuse drup_check.c).
 *
 * usage: rupcheck [-D] FORMULA.cnf PROOF.drat
 *   plain-text DIMACS formula and plain-text DRAT proof (lines "l1 ... lk 0", deletions "d l1 ... lk 0").
 *   default: deletions are IGNORED (sound: every stored clause is implied by the formula).
 *   -D     : deletions are HONOURED (clause removed from propagation; top-level literals that were
 *            already derived are kept, which is sound since they are implied by the formula).
 *
 * Every added lemma is checked by reverse unit propagation (assign the negation of its literals at
 * level 1, unit-propagate over all stored clauses, require a conflict) until unit propagation at
 * level 0 itself yields a conflict; from then on the formula is refuted and no further check is needed.
 * A lemma that fails its RUP check is counted as a failure and NOT added.
 * Output: statistics and "s VERIFIED" iff zero failures and a level-0 conflict was reached.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { int *d; int n, cap; } Vec;

static void vpush(Vec *v, int x) {
    if (v->n == v->cap) {
        v->cap = v->cap ? 2 * v->cap : 4;
        v->d = (int *)realloc(v->d, sizeof(int) * (size_t)v->cap);
        if (!v->d) { fprintf(stderr, "oom\n"); exit(2); }
    }
    v->d[v->n++] = x;
}

static int nvars;           /* max variable index */
static signed char *val;    /* val[var] in {-1,0,1} */
static int *trail; static int trail_n, qhead;
static Vec *wl;             /* watch lists indexed by literal code */
static int *arena; static size_t arena_n, arena_cap;  /* clause store: [size, lits...]; size<0 = deleted */
static unsigned *stamp; static unsigned cur_stamp;    /* per literal code */
static int conflict0 = 0;   /* level-0 conflict reached */

/* deletion lookup */
static int honour_del = 0;
#define HBITS 22
static int *hhead;          /* bucket -> clause number (or -1) */
static Vec cl_off;          /* clause number -> arena offset */
static Vec cl_next;         /* chain */
static Vec cl_hash;

static inline int LC(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int VAL(int l) { int v = val[l > 0 ? l : -l]; return l > 0 ? v : -v; }
static inline void assign(int l) { val[l > 0 ? l : -l] = (signed char)(l > 0 ? 1 : -1); trail[trail_n++] = l; }

static uint64_t mix(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
static unsigned clause_hash(const int *l, int n) {
    uint64_t s = 0, x = 0, p = 1;
    for (int i = 0; i < n; i++) { uint64_t m = mix((uint64_t)(int64_t)l[i]); s += m; x ^= m; p *= (m | 1); }
    return (unsigned)((s ^ (x * 0x2545F4914F6CDD1DULL) ^ (p >> 7)) >> 11) & ((1u << HBITS) - 1);
}

static void ensure_arena(size_t extra) {
    if (arena_n + extra > arena_cap) {
        while (arena_n + extra > arena_cap) arena_cap = arena_cap ? 2 * arena_cap : (1u << 20);
        arena = (int *)realloc(arena, sizeof(int) * arena_cap);
        if (!arena) { fprintf(stderr, "oom\n"); exit(2); }
    }
}

/* unit propagation from qhead; returns 1 on conflict */
static int propagate(void) {
    while (qhead < trail_n) {
        int x = trail[qhead++];
        int nx = -x;                       /* nx just became false */
        Vec *w = &wl[LC(nx)];
        int *d = w->d; int n = w->n, i = 0, j = 0;
        while (i < n) {
            int c = d[i++];
            int sz = arena[c];
            if (sz < 0) continue;          /* deleted clause: drop the watch */
            int *lits = &arena[c + 1];
            if (lits[0] == nx) { lits[0] = lits[1]; lits[1] = nx; }
            if (lits[1] != nx) { fprintf(stderr, "internal error: watch invariant\n"); exit(3); }
            if (VAL(lits[0]) == 1) { d[j++] = c; continue; }
            int k, moved = 0;
            for (k = 2; k < sz; k++) {
                if (VAL(lits[k]) != -1) {
                    int t = lits[k]; lits[k] = nx; lits[1] = t;
                    vpush(&wl[LC(t)], c);
                    moved = 1; break;
                }
            }
            if (moved) continue;
            d[j++] = c;
            if (VAL(lits[0]) == -1) {      /* all literals false: conflict */
                while (i < n) d[j++] = d[i++];
                w->n = j;
                return 1;
            }
            assign(lits[0]);
        }
        w->n = j;
    }
    return 0;
}

static void backtrack(int T) {
    for (int i = trail_n - 1; i >= T; i--) { int l = trail[i]; val[l > 0 ? l : -l] = 0; }
    trail_n = T; qhead = T;
}

/* dedupe into buf; returns new length, or -1 if tautology */
static int normalize(const int *in, int n, int *buf) {
    cur_stamp++;
    if (cur_stamp == 0) { memset(stamp, 0, sizeof(unsigned) * (size_t)(2 * nvars + 2)); cur_stamp = 1; }
    int m = 0;
    for (int i = 0; i < n; i++) {
        int l = in[i];
        if (stamp[LC(-l)] == cur_stamp) return -1;
        if (stamp[LC(l)] == cur_stamp) continue;
        stamp[LC(l)] = cur_stamp; buf[m++] = l;
    }
    return m;
}

/* RUP check at level 0 (no conflict at level 0 assumed). returns 1 if RUP holds */
static int rup(const int *l, int n) {
    int T = trail_n, confl = 0;
    for (int i = 0; i < n; i++) {
        int v = VAL(l[i]);
        if (v == 1) { confl = 1; break; }  /* literal already implied at level 0 */
        if (v == 0) assign(-l[i]);
    }
    if (!confl) confl = propagate();
    backtrack(T);
    return confl;
}

/* add a (normalized, non-tautological) clause at level 0 */
static long n_units_formula = 0;
static void add_clause(int *l, int n) {
    if (conflict0) return;
    if (n == 0) { conflict0 = 1; return; }
    /* order: true, unassigned, false */
    int a = 0;
    for (int pass = 1; pass >= -1; pass--)
        for (int i = a; i < n; i++)
            if (VAL(l[i]) == pass) { int t = l[a]; l[a] = l[i]; l[i] = t; a++; }
    if (n == 1) {
        int v = VAL(l[0]);
        if (v == 1) return;
        if (v == -1) { conflict0 = 1; return; }
        assign(l[0]);
        if (propagate()) conflict0 = 1;
        return;
    }
    ensure_arena((size_t)n + 1);
    size_t c = arena_n;
    arena[c] = n; memcpy(&arena[c + 1], l, sizeof(int) * (size_t)n); arena_n += (size_t)n + 1;
    if (c > (size_t)INT32_MAX) { fprintf(stderr, "arena too large\n"); exit(2); }
    vpush(&wl[LC(l[0])], (int)c); vpush(&wl[LC(l[1])], (int)c);
    if (honour_del) {
        unsigned h = clause_hash(l, n);
        int id = cl_off.n;
        vpush(&cl_off, (int)c); vpush(&cl_hash, (int)h); vpush(&cl_next, hhead[h]); hhead[h] = id;
    }
    int v0 = VAL(l[0]), v1 = VAL(l[1]);
    if (v0 == -1) { conflict0 = 1; return; }                    /* all false */
    if (v0 == 0 && v1 == -1) { assign(l[0]); if (propagate()) conflict0 = 1; }
}

static long del_done = 0, del_notfound = 0, del_unit = 0;
static void delete_clause(int *l, int n) {
    if (n <= 1) { del_unit++; return; }                         /* unit deletions ignored */
    unsigned h = clause_hash(l, n);
    cur_stamp++;
    for (int i = 0; i < n; i++) stamp[LC(l[i])] = cur_stamp;
    for (int id = hhead[h], prev = -1; id >= 0; prev = id, id = cl_next.d[id]) {
        int c = cl_off.d[id];
        if (arena[c] != n) continue;
        int ok = 1;
        for (int i = 0; i < n; i++) if (stamp[LC(arena[c + 1 + i])] != cur_stamp) { ok = 0; break; }
        if (!ok) continue;
        arena[c] = -n;                                          /* mark deleted */
        if (prev < 0) hhead[h] = cl_next.d[id]; else cl_next.d[prev] = cl_next.d[id];
        del_done++;
        return;
    }
    del_notfound++;
}

static char *slurp(const char *fn, size_t *len) {
    FILE *f = fopen(fn, "rb"); if (!f) { perror(fn); exit(2); }
    fseek(f, 0, SEEK_END); long L = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = (char *)malloc((size_t)L + 2); if (!b) { fprintf(stderr, "oom\n"); exit(2); }
    if (fread(b, 1, (size_t)L, f) != (size_t)L) { fprintf(stderr, "read error\n"); exit(2); }
    fclose(f); b[L] = '\n'; b[L + 1] = 0; *len = (size_t)L; return b;
}

/* scan max var in a text buffer (very permissive) */
static int scan_maxvar(const char *b) {
    int mx = 0; const char *p = b;
    while (*p) {
        if (*p == 'c' || *p == 'p') {                       /* comment / header line: skip */
            if (*p == 'p') { int nv; if (sscanf(p, "p cnf %d", &nv) == 1 && nv > mx) mx = nv; }
            while (*p && *p != '\n') p++;
            continue;
        }
        if (*p == '-' || (*p >= '0' && *p <= '9')) {
            if (*p == '-') p++;
            long v = 0; while (*p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
            if (v > mx) mx = (int)v;
            continue;
        }
        p++;
    }
    return mx;
}

int main(int argc, char **argv) {
    int ai = 1;
    if (ai < argc && strcmp(argv[ai], "-D") == 0) { honour_del = 1; ai++; }
    if (argc - ai != 2) { fprintf(stderr, "usage: rupcheck [-D] F.cnf P.drat\n"); return 2; }
    size_t lf, lp;
    char *F = slurp(argv[ai], &lf), *P = slurp(argv[ai + 1], &lp);
    int mv1 = scan_maxvar(F), mv2 = scan_maxvar(P);
    nvars = mv1 > mv2 ? mv1 : mv2;
    val = (signed char *)calloc((size_t)nvars + 1, 1);
    trail = (int *)malloc(sizeof(int) * ((size_t)nvars + 2));
    wl = (Vec *)calloc((size_t)(2 * nvars + 2), sizeof(Vec));
    stamp = (unsigned *)calloc((size_t)(2 * nvars + 2), sizeof(unsigned));
    if (honour_del) { hhead = (int *)malloc(sizeof(int) * (1u << HBITS)); for (unsigned i = 0; i < (1u << HBITS); i++) hhead[i] = -1; }
    int *cur = (int *)malloc(sizeof(int) * (size_t)(4 * nvars + 16)); int curn = 0;
    int *buf = (int *)malloc(sizeof(int) * (size_t)(4 * nvars + 16));
    int hdr_vars = -1; long hdr_cls = -1, nclauses = 0, ntaut_f = 0;

    /* ---- formula ---- */
    const char *p = F;
    while (*p) {
        if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
        if (*p == 'p') { if (sscanf(p, "p cnf %d %ld", &hdr_vars, &hdr_cls) != 2) { fprintf(stderr, "bad header\n"); return 2; } while (*p && *p != '\n') p++; continue; }
        if (*p == '-' || (*p >= '0' && *p <= '9')) {
            int neg = 0; if (*p == '-') { neg = 1; p++; }
            long v = 0; while (*p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
            if (v == 0) {
                nclauses++;
                int m = normalize(cur, curn, buf);
                if (m < 0) ntaut_f++; else { if (m == 1) n_units_formula++; add_clause(buf, m); }
                curn = 0;
            } else {
                if (curn >= 4 * nvars + 8) { fprintf(stderr, "clause too long\n"); return 2; }
                cur[curn++] = neg ? -(int)v : (int)v;
            }
            continue;
        }
        p++;
    }
    if (curn) { fprintf(stderr, "formula: unterminated clause\n"); return 2; }
    printf("c formula: header %d vars %ld clauses; parsed %ld clauses (%ld tautologies, %ld unit); max var over files %d; level-0 trail %d; conflict-after-formula %d\n",
           hdr_vars, hdr_cls, nclauses, ntaut_f, n_units_formula, nvars, trail_n, conflict0);
    if (hdr_cls != nclauses) printf("c WARNING: header clause count mismatch\n");

    /* ---- proof ---- */
    long nlem = 0, ndel = 0, nfail = 0, first_fail = -1, conflict_at = conflict0 ? 0 : -1, empty_at = -1, ntaut_l = 0, nlines = 0;
    long nchecked = 0;
    p = P;
    int isdel = 0; curn = 0; int inclause = 0;
    while (*p) {
        char ch = *p;
        if (ch == 'c' && !inclause) { while (*p && *p != '\n') p++; continue; }
        if (ch == 'd' && !inclause) { isdel = 1; inclause = 1; p++; continue; }
        if (ch == '-' || (ch >= '0' && ch <= '9')) {
            int neg = 0; if (ch == '-') { neg = 1; p++; }
            long v = 0; while (*p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
            inclause = 1;
            if (v == 0) {
                nlines++;
                int m = normalize(cur, curn, buf);
                if (isdel) {
                    ndel++;
                    if (honour_del && m >= 0 && !conflict0) delete_clause(buf, m);
                } else {
                    nlem++;
                    if (curn == 0 && empty_at < 0) empty_at = nlem;
                    if (m < 0) ntaut_l++;
                    else if (!conflict0) {
                        nchecked++;
                        if (!rup(buf, m)) { nfail++; if (first_fail < 0) first_fail = nlem; }
                        else { add_clause(buf, m); if (conflict0 && conflict_at < 0) conflict_at = nlem; }
                    }
                }
                curn = 0; isdel = 0; inclause = 0;
            } else {
                if (curn >= 4 * nvars + 8) { fprintf(stderr, "lemma too long\n"); return 2; }
                cur[curn++] = neg ? -(int)v : (int)v;
            }
            continue;
        }
        if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') { p++; continue; }
        fprintf(stderr, "unexpected char '%c' in proof\n", ch); return 2;
    }
    if (curn || isdel) printf("c WARNING: unterminated final proof line\n");
    printf("c proof: %ld lines, %ld lemma lines (%ld tautological), %ld deletion lines; mode=%s",
           nlines, nlem, ntaut_l, ndel, honour_del ? "honour-deletions" : "ignore-deletions");
    if (honour_del) printf(" (performed %ld, unit-ignored %ld, not-found %ld)", del_done, del_unit, del_notfound);
    printf("\nc RUP checks performed %ld; failures %ld (first at lemma %ld); level-0 conflict at lemma %ld; first empty-clause line at lemma %ld; final level-0 trail %d\n",
           nchecked, nfail, first_fail, conflict_at, empty_at, trail_n);
    if (nfail == 0 && conflict0) { printf("s VERIFIED\n"); return 0; }
    printf("s NOT VERIFIED\n");
    return 1;
}
