/* rupcheck.c -- independent forward RUP (DRUP) proof checker, written for the
 * C4 verification (run2).  Not derived from the track's drup_check.c.
 *
 * Soundness argument: every addition line of the proof must be a RUP lemma
 * with respect to (original clauses + all earlier lemmas).  Deletion lines are
 * IGNORED (the database only grows).  Since every earlier lemma is implied by
 * the formula, a lemma that is RUP w.r.t. a superset of implied clauses is
 * still implied, so ignoring deletions is sound for RUP-only proofs (a RAT
 * lemma that is not RUP is reported as a failure).  The formula is reported
 * UNSAT only if the empty clause is derived: either a top-level unit
 * propagation conflict arises, or a size-0 lemma passes the RUP check.
 *
 * usage: rupcheck formula.cnf proof.drat   (plain-text DIMACS / DRAT)
 * exit code 0 = VERIFIED, 1 = lemma failure, 2 = no empty clause, 3 = io error
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int *d; int n, cap; } vec;
static void vpush(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->d = realloc(v->d, sizeof(int) * (size_t)v->cap); if (!v->d) { fprintf(stderr, "oom\n"); exit(3);} }
    v->d[v->n++] = x;
}

/* ---------- parsing: file -> sequence of (flag, lits..., 0) ---------- */
typedef struct { int *a; long n, cap; long nclauses; long ndel; int maxvar; } seq;
static void spush(seq *s, int x) {
    if (s->n == s->cap) { s->cap = s->cap ? 2 * s->cap : 1 << 20; s->a = realloc(s->a, sizeof(int) * (size_t)s->cap); if (!s->a) { fprintf(stderr, "oom\n"); exit(3);} }
    s->a[s->n++] = x;
}
static char *slurp(const char *fn, long *len) {
    FILE *f = fopen(fn, "rb"); if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(3); }
    fseek(f, 0, SEEK_END); *len = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = malloc((size_t)*len + 1); if (fread(b, 1, (size_t)*len, f) != (size_t)*len) { fprintf(stderr, "read error\n"); exit(3);} b[*len] = 0; fclose(f); return b;
}
/* each clause stored as: flag (0 add, 1 delete), then literals, then 0 */
static void parse(const char *fn, seq *s, int is_cnf, long *hdr_vars, long *hdr_cls) {
    long len; char *b = slurp(fn, &len); char *p = b, *e = b + len;
    int in_clause = 0; int flag = 0;
    while (p < e) {
        char ch = *p;
        if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') { p++; continue; }
        if (!in_clause && (ch == 'c')) { while (p < e && *p != '\n') p++; continue; }
        if (!in_clause && ch == 'p') { /* p cnf V C */
            if (is_cnf) { sscanf(p, "p cnf %ld %ld", hdr_vars, hdr_cls); }
            while (p < e && *p != '\n') p++; continue; }
        if (!in_clause && ch == 'd') { flag = 1; p++; continue; }
        int neg = 0; if (ch == '-') { neg = 1; p++; }
        if (p >= e || *p < '0' || *p > '9') { fprintf(stderr, "parse error in %s at offset %ld\n", fn, (long)(p - b)); exit(3); }
        long v = 0; while (p < e && *p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
        if (!in_clause) { spush(s, flag); in_clause = 1; }
        if (v == 0) { spush(s, 0); in_clause = 0; if (flag) s->ndel++; else s->nclauses++; flag = 0; continue; }
        if (v > s->maxvar) s->maxvar = (int)v;
        spush(s, neg ? -(int)v : (int)v);
    }
    if (in_clause) { fprintf(stderr, "warning: %s ends inside a clause; closing it\n", fn); spush(s, 0); if (flag) s->ndel++; else s->nclauses++; }
    free(b);
}

/* ---------- solver state ---------- */
static int *arena; static long arena_n = 0, arena_cap = 0;
static long *coff; static int ncls = 0, ccap = 0;
static signed char *val;        /* by literal code */
static vec *watch;              /* by literal code */
static int *trail; static int trail_n = 0, qhead = 0;
static long props = 0;

static inline int code(int l) { return l > 0 ? 2 * l : 2 * (-l) + 1; }
static inline void assign(int c) { val[c] = 1; val[c ^ 1] = -1; trail[trail_n++] = c; }

static int add_clause(const int *L, int sz) {          /* sz >= 2, watches L[0], L[1] */
    if (arena_n + sz + 1 > arena_cap) { arena_cap = (arena_cap + sz + 1) * 2; arena = realloc(arena, sizeof(int) * (size_t)arena_cap); if (!arena) { fprintf(stderr, "oom\n"); exit(3);} }
    if (ncls == ccap) { ccap = ccap ? 2 * ccap : 1 << 16; coff = realloc(coff, sizeof(long) * (size_t)ccap); }
    coff[ncls] = arena_n; arena[arena_n++] = sz;
    for (int k = 0; k < sz; k++) arena[arena_n++] = L[k];
    vpush(&watch[L[0]], ncls); vpush(&watch[L[1]], ncls);
    return ncls++;
}

static int propagate(void) {    /* returns 1 on conflict */
    while (qhead < trail_n) {
        int p = trail[qhead++]; int fl = p ^ 1; props++;
        vec *ws = &watch[fl]; int *d = ws->d; int n = ws->n, i = 0, j = 0;
        while (i < n) {
            int ci = d[i++]; int *c = &arena[coff[ci]]; int sz = c[0]; int *L = c + 1;
            if (L[0] == fl) { L[0] = L[1]; L[1] = fl; }
            if (L[1] != fl) { fprintf(stderr, "internal error: watch invariant\n"); exit(3); }
            if (val[L[0]] == 1) { d[j++] = ci; continue; }
            int found = 0;
            for (int k = 2; k < sz; k++) if (val[L[k]] != -1) { int t = L[1]; L[1] = L[k]; L[k] = t; vpush(&watch[L[1]], ci); found = 1; break; }
            if (found) continue;
            d[j++] = ci;
            if (val[L[0]] == -1) { while (i < n) d[j++] = d[i++]; ws->n = j; return 1; }
            assign(L[0]);
        }
        ws->n = j;
    }
    return 0;
}
static void backtrack(int to) { while (trail_n > to) { int c = trail[--trail_n]; val[c] = 0; val[c ^ 1] = 0; } qhead = to; }

static int cmpint(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }
/* normalise: codes, sorted, unique; returns -1 if tautology else new size */
static int normalise(int *buf, int sz) {
    for (int k = 0; k < sz; k++) buf[k] = code(buf[k]);
    qsort(buf, (size_t)sz, sizeof(int), cmpint);
    int m = 0; for (int k = 0; k < sz; k++) { if (m > 0 && buf[m - 1] == buf[k]) continue; buf[m++] = buf[k]; }
    for (int k = 0; k + 1 < m; k++) if ((buf[k] ^ 1) == buf[k + 1]) return -1;
    return m;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s formula.cnf proof.drat\n", argv[0]); return 3; }
    clock_t t0 = clock();
    seq F = {0}, P = {0}; long hv = -1, hc = -1, dummy1, dummy2;
    parse(argv[1], &F, 1, &hv, &hc); parse(argv[2], &P, 0, &dummy1, &dummy2);
    int nv = F.maxvar > P.maxvar ? F.maxvar : P.maxvar; if (hv > nv) nv = (int)hv;
    printf("c formula %s: header vars=%ld clauses=%ld; parsed clauses=%ld (deletion lines in formula: %ld), max var=%d\n", argv[1], hv, hc, F.nclauses, F.ndel, F.maxvar);
    printf("c proof %s: additions=%ld deletions=%ld max var=%d\n", argv[2], P.nclauses, P.ndel, P.maxvar);
    if (P.maxvar > hv) printf("c NOTE: proof uses variables beyond the header (%d > %ld)\n", P.maxvar, hv);
    val = calloc((size_t)(2 * nv + 4), 1); watch = calloc((size_t)(2 * nv + 4), sizeof(vec)); trail = malloc(sizeof(int) * (size_t)(nv + 2));
    int *buf = malloc(sizeof(int) * 1000000);
    /* load formula */
    vec units = {0}; long taut = 0, empty_in_formula = 0; int top_conflict = 0;
    for (long k = 0; k < F.n;) {
        int flag = F.a[k++]; int sz = 0; while (F.a[k] != 0) buf[sz++] = F.a[k++]; k++;
        if (flag) { fprintf(stderr, "deletion line inside formula?\n"); return 3; }
        int m = normalise(buf, sz);
        if (m < 0) { taut++; continue; }
        if (m == 0) { empty_in_formula++; continue; }
        if (m == 1) { vpush(&units, buf[0]); continue; }
        add_clause(buf, m);
    }
    for (int k = 0; k < units.n; k++) { int c = units.d[k]; if (val[c] == -1) { top_conflict = 1; break; } if (val[c] == 0) assign(c); }
    if (!top_conflict && propagate()) top_conflict = 1;
    printf("c loaded: %d long clauses, %d unit clauses, %ld tautologies, %ld empty; top-level trail %d%s\n", ncls, units.n, taut, empty_in_formula, trail_n, top_conflict ? " (TOP-LEVEL CONFLICT FROM FORMULA ALONE)" : "");
    if (empty_in_formula) top_conflict = 1;
    /* check proof */
    long lem = 0, checked = 0, tautl = 0, reached_at = -1, explicit_empty_at = -1, after = 0;
    int how = 0; /* 1 = top-level conflict, 2 = explicit empty lemma */
    if (top_conflict) { reached_at = 0; how = 1; }
    for (long k = 0; k < P.n;) {
        int flag = P.a[k++]; int sz = 0; while (P.a[k] != 0) buf[sz++] = P.a[k++]; k++;
        if (flag) continue;                         /* deletions ignored */
        lem++;
        if (how) { after++; if (sz == 0 && explicit_empty_at < 0) explicit_empty_at = lem; continue; }
        int m = normalise(buf, sz);
        if (m < 0) { tautl++; continue; }
        /* RUP check */
        int saved = trail_n, confl = 0;
        for (int q = 0; q < m; q++) { int c = buf[q]; if (val[c] == 1) { confl = 1; break; } if (val[c] == 0) assign(c ^ 1); }
        if (!confl) confl = propagate();
        backtrack(saved);
        checked++;
        if (!confl) {
            printf("c FAILURE: lemma #%ld (size %d) is not RUP:", lem, m);
            for (int q = 0; q < m && q < 30; q++) printf(" %d", (buf[q] & 1) ? -(buf[q] >> 1) : (buf[q] >> 1));
            printf("\ns NOT VERIFIED\n"); return 1;
        }
        if (m == 0) { how = 2; reached_at = lem; explicit_empty_at = lem; continue; }
        if (m == 1) {
            int c = buf[0];
            if (val[c] == -1) { how = 1; reached_at = lem; continue; }
            if (val[c] == 0) { assign(c); if (propagate()) { how = 1; reached_at = lem; } }
            continue;
        }
        /* order: true first, then unassigned, then false */
        int w = 0;
        for (int q = 0; q < m; q++) if (val[buf[q]] == 1) { int t = buf[w]; buf[w] = buf[q]; buf[q] = t; w++; }
        for (int q = w; q < m; q++) if (val[buf[q]] == 0) { int t = buf[w]; buf[w] = buf[q]; buf[q] = t; w++; }
        add_clause(buf, m);
        if (val[buf[0]] == -1) { how = 1; reached_at = lem; continue; }
        if (val[buf[1]] == -1 && val[buf[0]] == 0) { assign(buf[0]); if (propagate()) { how = 1; reached_at = lem; } }
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("c lemmas (addition lines)=%ld, RUP-checked=%ld, tautological lemmas=%ld, lemmas after UNSAT point=%ld, propagations=%ld, %.1f s\n", lem, checked, tautl, after, props, secs);
    if (how) {
        printf("c empty clause derived at lemma #%ld via %s; explicit empty-clause line at lemma #%ld\n", reached_at, how == 1 ? "top-level unit-propagation conflict" : "explicit empty lemma (RUP)", explicit_empty_at);
        printf("s VERIFIED\n"); return 0;
    }
    printf("s NOT VERIFIED (all lemmas RUP but empty clause not derived)\n"); return 2;
}
