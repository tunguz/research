/* drup_check.c -- small forward RUP checker for DRAT/DRUP proofs (track B2, PC-1816).
 *
 * usage: drup_check FORMULA.cnf[.gz] PROOF.drat[.gz]
 *
 * Every clause put into the database is either an input clause or a proof lemma that was first
 * verified to be RUP (reverse unit propagation) with respect to the input clauses and the
 * lemmas verified before it.  Deletion lines are ignored: keeping deleted clauses can only make
 * unit propagation stronger, so every accepted step is still a valid derivation (RUP is monotone
 * in the clause set).  A lemma that is not RUP (e.g. a RAT-only lemma) is reported and the proof
 * is rejected.  The proof is accepted iff the empty clause is derived, i.e. unit propagation on
 * the input clauses plus verified lemmas reaches a top-level conflict.
 *
 * Exit code 0 and "s VERIFIED" on success, exit code 1 and "s NOT VERIFIED" otherwise.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib.h>

typedef struct { int *d; long n, cap; } vec;

static void vpush(vec *v, int x) {
    if (v->n == v->cap) {
        v->cap = v->cap ? 2 * v->cap : 4;
        v->d = (int *)realloc(v->d, sizeof(int) * v->cap);
        if (!v->d) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    v->d[v->n++] = x;
}

static int nvars = 0;           /* allocated number of variables */
static signed char *val = 0;    /* val[lit]: 1 true, -1 false, 0 unassigned */
static vec *watches = 0;        /* watches[lit]: indices of clauses watching lit */
static int *trail = 0;
static long trail_n = 0, qhead = 0;
static vec arena;               /* clause storage: len, lit_0, ..., lit_{len-1} */
static vec cstart;              /* offset of each stored clause in arena */
static int refuted = 0;
static unsigned char *mark = 0; /* scratch for duplicate/tautology detection, indexed by lit */

#define LIT(x) ((x) > 0 ? 2 * (x) : 2 * (-(x)) + 1)
#define NEG(l) ((l) ^ 1)

static void grow(int v) {
    if (v <= nvars) return;
    int nv = nvars ? nvars : 16;
    while (nv < v) nv *= 2;
    val = (signed char *)realloc(val, 2 * (size_t)(nv + 1));
    mark = (unsigned char *)realloc(mark, 2 * (size_t)(nv + 1));
    watches = (vec *)realloc(watches, sizeof(vec) * 2 * (size_t)(nv + 1));
    trail = (int *)realloc(trail, sizeof(int) * (size_t)(nv + 1));
    if (!val || !mark || !watches || !trail) { fprintf(stderr, "out of memory\n"); exit(2); }
    for (long l = nvars ? 2 * (long)(nvars + 1) : 0; l < 2 * (long)(nv + 1); l++) {
        val[l] = 0; mark[l] = 0; watches[l].d = 0; watches[l].n = watches[l].cap = 0;
    }
    nvars = nv;
}

static inline void assign(int lit) {
    val[lit] = 1; val[NEG(lit)] = -1; trail[trail_n++] = lit;
}

/* returns 1 on conflict */
static int propagate(void) {
    while (qhead < trail_n) {
        int p = trail[qhead++];
        int fl = NEG(p);                     /* literal that just became false */
        vec *ws = &watches[fl];
        long i = 0, j = 0, n = ws->n;
        int *w = ws->d;
        while (i < n) {
            int ci = w[i++];
            int *c = &arena.d[cstart.d[ci]];
            int len = c[0];
            int *lits = c + 1;
            if (lits[0] == fl) { lits[0] = lits[1]; lits[1] = fl; }
            if (val[lits[0]] == 1) { w[j++] = ci; continue; }
            int found = 0;
            for (int k = 2; k < len; k++) {
                if (val[lits[k]] != -1) {
                    lits[1] = lits[k]; lits[k] = fl;
                    vpush(&watches[lits[1]], ci);   /* a different list: lits[1] != fl */
                    found = 1;
                    break;
                }
            }
            if (found) continue;
            w[j++] = ci;
            if (val[lits[0]] == -1) {               /* all literals false: conflict */
                while (i < n) w[j++] = w[i++];
                ws->n = j;
                return 1;
            }
            assign(lits[0]);                        /* unit */
        }
        ws->n = j;
    }
    return 0;
}

/* normalise in place: drop duplicate literals; return -1 for a tautology, else new length */
static int normalise(int *lits, int len) {
    int k = 0, taut = 0;
    for (int i = 0; i < len; i++) {
        int l = lits[i];
        if (mark[l]) continue;
        if (mark[NEG(l)]) taut = 1;
        mark[l] = 1;
        lits[k++] = l;
    }
    for (int i = 0; i < k; i++) mark[lits[i]] = 0;
    return taut ? -1 : k;
}

/* add a clause at top level (trail fully propagated, no temporary assignments) */
static void add_clause(int *lits, int len) {
    if (refuted) return;
    int nonfalse = 0;
    for (int i = 0; i < len; i++) {
        if (val[lits[i]] == 1) return;            /* satisfied forever (top level never undone) */
        if (val[lits[i]] == 0) {                  /* move unassigned literals to the front */
            int t = lits[nonfalse]; lits[nonfalse] = lits[i]; lits[i] = t;
            nonfalse++;
        }
    }
    if (nonfalse == 0) { refuted = 1; return; }
    if (nonfalse == 1) {
        assign(lits[0]);
        if (propagate()) refuted = 1;
        return;                                   /* satisfied forever from now on */
    }
    int ci = (int)cstart.n;
    vpush(&cstart, (int)arena.n);
    vpush(&arena, len);
    for (int i = 0; i < len; i++) vpush(&arena, lits[i]);
    vpush(&watches[lits[0]], ci);
    vpush(&watches[lits[1]], ci);
}

/* RUP test at top level; restores the top-level state */
static int rup(const int *lits, int len) {
    long saved = trail_n;
    int conflict = 0;
    for (int i = 0; i < len && !conflict; i++) {
        int l = lits[i];
        if (val[l] == 1) conflict = 1;            /* lemma already true at top level */
        else if (val[l] == 0) assign(NEG(l));
    }
    if (!conflict) conflict = propagate();
    for (long t = trail_n - 1; t >= saved; t--) { int l = trail[t]; val[l] = 0; val[NEG(l)] = 0; }
    trail_n = saved; qhead = saved;
    return conflict;
}

/* ---------------------------------------------------------------- tokenizer */
static gzFile in;
static int peekc = -2;
static int getc_(void) {
    if (peekc != -2) { int c = peekc; peekc = -2; return c; }
    return gzgetc(in);
}
static void skip_line(void) { int c; while ((c = getc_()) != EOF && c != '\n') ; }

/* reads next token; returns 0 at EOF.  kind: 'i' integer, 'd' deletion marker, 'p' header, 'c' comment */
static int next_tok(char *kind, long *x) {
    int c;
    for (;;) {
        c = getc_();
        if (c == EOF) return 0;
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') continue;
        if (c == 'c') { skip_line(); continue; }
        if (c == 'd') { *kind = 'd'; return 1; }
        if (c == 'p') { *kind = 'p'; return 1; }
        break;
    }
    int neg = 0;
    if (c == '-') { neg = 1; c = getc_(); }
    if (c < '0' || c > '9') { fprintf(stderr, "parse error near character '%c'\n", c); exit(2); }
    long v = 0;
    while (c >= '0' && c <= '9') { v = 10 * v + (c - '0'); c = getc_(); }
    peekc = c;
    *kind = 'i';
    *x = neg ? -v : v;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: %s FORMULA PROOF\n", argv[0]); return 2; }
    clock_t t0 = clock();
    in = gzopen(argv[1], "rb");
    if (!in) { fprintf(stderr, "cannot open %s\n", argv[1]); return 2; }
    char kind; long x;
    long hdr_vars = -1, hdr_clauses = -1, nclauses = 0;
    vec cur = {0, 0, 0};
    while (next_tok(&kind, &x)) {
        if (kind == 'p') {
            char buf[8] = {0}; int k = 0, c;
            while ((c = getc_()) == ' ') ;
            while (c != ' ' && c != EOF && k < 7) { buf[k++] = (char)c; c = getc_(); }
            if (strcmp(buf, "cnf")) { fprintf(stderr, "bad header\n"); return 2; }
            if (!next_tok(&kind, &hdr_vars) || !next_tok(&kind, &hdr_clauses)) { fprintf(stderr, "bad header\n"); return 2; }
            grow((int)hdr_vars + 1);
            continue;
        }
        if (kind != 'i') { fprintf(stderr, "unexpected token in formula\n"); return 2; }
        if (x == 0) {
            nclauses++;
            int len = normalise(cur.d, (int)cur.n);
            if (len >= 0) add_clause(cur.d, len);
            cur.n = 0;
        } else {
            long v = x > 0 ? x : -x;
            if (v > (1L << 29)) { fprintf(stderr, "variable too large\n"); return 2; }
            grow((int)v);
            vpush(&cur, LIT((int)x));
        }
    }
    gzclose(in);
    if (cur.n) { fprintf(stderr, "formula: last clause not terminated\n"); return 2; }
    printf("c formula: header %ld vars %ld clauses; read %ld clauses; stored %ld; top-level units %ld%s\n",
           hdr_vars, hdr_clauses, nclauses, (long)cstart.n, (long)trail_n, refuted ? "; refuted by input units" : "");
    if (hdr_clauses >= 0 && hdr_clauses != nclauses) printf("c warning: header clause count differs\n");

    in = gzopen(argv[2], "rb");
    if (!in) { fprintf(stderr, "cannot open %s\n", argv[2]); return 2; }
    peekc = -2;
    long nlem = 0, ndel = 0, nfail = 0, ntaut = 0, empty_line = -1, refuted_at = refuted ? 0 : -1;
    int is_del = 0;
    cur.n = 0;
    while (next_tok(&kind, &x)) {
        if (kind == 'd') { is_del = 1; continue; }
        if (kind != 'i') { fprintf(stderr, "unexpected token in proof\n"); return 2; }
        if (x != 0) {
            long v = x > 0 ? x : -x;
            if (v > (1L << 29)) { fprintf(stderr, "variable too large\n"); return 2; }
            grow((int)v);
            vpush(&cur, LIT((int)x));
            continue;
        }
        if (is_del) { ndel++; is_del = 0; cur.n = 0; continue; }
        nlem++;
        if (refuted) { cur.n = 0; continue; }     /* everything after a refutation is redundant */
        int len = normalise(cur.d, (int)cur.n);
        if (len < 0) { ntaut++; cur.n = 0; continue; }
        if (len == 0) {
            /* empty clause: RUP iff top-level propagation conflicts (refuted would be set) */
            empty_line = nlem;
            if (!refuted) {
                nfail++;
                printf("c lemma %ld (empty clause) is not RUP\n", nlem);
                break;
            }
            cur.n = 0;
            continue;
        }
        if (!rup(cur.d, len)) {
            nfail++;
            printf("c lemma %ld is not RUP:", nlem);
            for (int i = 0; i < len; i++) printf(" %d", (cur.d[i] & 1) ? -(cur.d[i] >> 1) : (cur.d[i] >> 1));
            printf(" 0\n");
            break;
        }
        add_clause(cur.d, len);
        if (refuted && refuted_at < 0) refuted_at = nlem;
        cur.n = 0;
    }
    gzclose(in);
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("c proof: %ld lemmas read, %ld deletions ignored, %ld tautologies skipped, %ld failures; "
           "empty-clause line at lemma %ld; top-level conflict reached at lemma %ld; %.1f s\n", nlem, ndel, ntaut, nfail, empty_line, refuted_at, secs);
    if (refuted && nfail == 0) { printf("s VERIFIED\n"); return 0; }
    printf("s NOT VERIFIED\n");
    return 1;
}
