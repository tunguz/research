/* Minimal forward DRUP checker (own code).  usage: drup_check CNF PROOF [skip_last_k_cnf_clauses]
 * Every added lemma must be RUP (reverse unit propagation) w.r.t. the original clauses plus all earlier
 * lemmas.  Deletion lines are IGNORED: keeping clauses can only make RUP checks easier, so this is sound
 * (every lemma is then implied by the original formula), merely slower.  Reports VERIFIED when unit
 * propagation at the top level yields a conflict after adding RUP-verified lemmas, FAIL at the first lemma
 * that is not RUP.  The optional third argument drops the last k clauses of the CNF (negative control). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int *a; int n, cap; } vec;
static void push(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->a = realloc(v->a, sizeof(int) * v->cap); }
    v->a[v->n++] = x;
}
static int nvars;
static long *cstart; static int *csize; static long ncls, capcls;
static int *L; static long nL, capL;
static vec *watch; static signed char *val; static int *trail; static int trail_n, qhead;
static inline int code(int lit) { return lit > 0 ? 2 * lit : 2 * (-lit) + 1; }
static inline int neg(int c) { return c ^ 1; }
static void assign(int c) { val[c] = 1; val[neg(c)] = -1; trail[trail_n++] = c; }

static int propagate(void) {
    while (qhead < trail_n) {
        int p = trail[qhead++];
        int fl = neg(p);
        vec *w = &watch[fl];
        int i = 0, j = 0;
        while (i < w->n) {
            int ci = w->a[i++];
            int *c = L + cstart[ci];
            int sz = csize[ci];
            if (c[0] == fl) { c[0] = c[1]; c[1] = fl; }
            if (val[c[0]] == 1) { w->a[j++] = ci; continue; }
            int found = 0;
            for (int k = 2; k < sz; k++) {
                if (val[c[k]] != -1) { c[1] = c[k]; c[k] = fl; push(&watch[c[1]], ci); found = 1; break; }
            }
            if (found) continue;
            w->a[j++] = ci;
            if (val[c[0]] == -1) { while (i < w->n) w->a[j++] = w->a[i++]; w->n = j; return 1; }
            assign(c[0]);
        }
        w->n = j;
    }
    return 0;
}

static int tmp_seen_gen = 0; static int *seen;
/* normalise: drop duplicate literals; return -1 if tautology, else new size */
static int normalise(int *cl, int sz) {
    tmp_seen_gen++;
    int m = 0;
    for (int k = 0; k < sz; k++) {
        int c = cl[k];
        if (seen[neg(c)] == tmp_seen_gen) return -1;
        if (seen[c] == tmp_seen_gen) continue;
        seen[c] = tmp_seen_gen; cl[m++] = c;
    }
    return m;
}

/* add clause at top level (state fully propagated, no conflict). returns 1 on top-level conflict */
static int add_clause(int *cl, int sz) {
    sz = normalise(cl, sz);
    if (sz < 0) return 0;
    if (sz == 0) return 1;
    if (sz == 1) {
        int c = cl[0];
        if (val[c] == 1) return 0;
        if (val[c] == -1) return 1;
        assign(c); return propagate();
    }
    if (ncls == capcls) { capcls = capcls ? 2 * capcls : 1024; cstart = realloc(cstart, sizeof(long) * capcls); csize = realloc(csize, sizeof(int) * capcls); }
    if (nL + sz > capL) { while (nL + sz > capL) capL = capL ? 2 * capL : 1 << 20; L = realloc(L, sizeof(int) * capL); }
    int *c = L + nL;
    memcpy(c, cl, sizeof(int) * sz);
    int nf = 0;
    for (int k = 0; k < sz && nf < 2; k++) {
        if (val[c[k]] != -1) { int t = c[nf]; c[nf] = c[k]; c[k] = t; nf++; }
    }
    long ci = ncls++;
    cstart[ci] = nL; csize[ci] = sz; nL += sz;
    if (nf == 0) return 1;
    push(&watch[c[0]], (int)ci); push(&watch[c[1]], (int)ci);
    if (nf == 1 && val[c[0]] == 0) { assign(c[0]); return propagate(); }
    return 0;
}

static int rup(int *cl, int sz) {
    int save = trail_n, conflict = 0;
    for (int k = 0; k < sz; k++) {
        int c = cl[k];
        if (val[c] == 1) { conflict = 1; break; }
        if (val[c] == 0) assign(neg(c));
    }
    if (!conflict) conflict = propagate();
    for (int t = save; t < trail_n; t++) { int c = trail[t]; val[c] = 0; val[neg(c)] = 0; }
    trail_n = save; qhead = save;
    return conflict;
}

static char *slurp(const char *fn, long *len) {
    FILE *f = fopen(fn, "rb"); if (!f) { perror(fn); exit(2); }
    fseek(f, 0, SEEK_END); *len = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = malloc(*len + 1); if (fread(b, 1, *len, f) != (size_t)*len) { exit(2); } b[*len] = 0; fclose(f); return b;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    long skip = argc > 3 ? atol(argv[3]) : 0;
    long len; char *b = slurp(argv[1], &len); char *p = b;
    long ncl_decl = 0;
    while (*p) {
        if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
        if (*p == 'p') { sscanf(p, "p cnf %d %ld", &nvars, &ncl_decl); while (*p && *p != '\n') p++; break; }
        p++;
    }
    watch = calloc(2 * nvars + 2, sizeof(vec)); val = calloc(2 * nvars + 2, 1);
    trail = malloc(sizeof(int) * (nvars + 2)); seen = calloc(2 * nvars + 2, sizeof(int));
    int *cl = malloc(sizeof(int) * (nvars * 2 + 16)); int sz = 0;
    long read_cls = 0; int unsat = 0;
    long keep = ncl_decl - skip;
    while (*p && read_cls < keep) {
        while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++;
        if (!*p) break;
        if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
        int lit = (int)strtol(p, &p, 10);
        if (lit == 0) {
            read_cls++;
            if (!unsat && add_clause(cl, sz)) unsat = 1;
            sz = 0;
        } else {
            if (abs(lit) > nvars) { fprintf(stderr, "var out of range\n"); return 2; }
            cl[sz++] = code(lit);
        }
    }
    printf("cnf: declared %ld clauses, used %ld (skipped last %ld), vars %d\n", ncl_decl, read_cls, skip, nvars);
    if (unsat) { printf("CNF already UNSAT by unit propagation\n"); return 0; }
    long plen; char *q = slurp(argv[2], &plen); char *r = q;
    long nadd = 0, ndel = 0, line = 0;
    while (*r) {
        while (*r == ' ' || *r == '\n' || *r == '\r' || *r == '\t') r++;
        if (!*r) break;
        line++;
        int isdel = 0;
        if (*r == 'd') { isdel = 1; r++; }
        sz = 0;
        for (;;) {
            int lit = (int)strtol(r, &r, 10);
            if (lit == 0) break;
            if (abs(lit) > nvars) { fprintf(stderr, "proof var out of range at line %ld\n", line); return 2; }
            cl[sz++] = code(lit);
        }
        if (isdel) { ndel++; continue; }
        nadd++;
        int s2 = normalise(cl, sz);
        if (s2 >= 0) {
            if (!rup(cl, s2)) {
                printf("FAIL: lemma %ld (proof line %ld, size %d) is not RUP\n", nadd, line, s2);
                return 1;
            }
            if (add_clause(cl, s2)) {
                printf("VERIFIED: top-level conflict after lemma %ld (proof line %ld); additions %ld, deletions ignored %ld\n", nadd, line, nadd, ndel);
                return 0;
            }
        }
    }
    printf("FAIL: proof ended without a top-level conflict (additions %ld, deletions %ld)\n", nadd, ndel);
    return 1;
}
