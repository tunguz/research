/* Independent forward RUP checker (verifier for claim M1/C1).  Written from scratch.
 * Usage: myrup <cnf (plain DIMACS)> <proof (plain DRAT text)>
 * Every added lemma is checked by reverse unit propagation against ALL clauses added so far
 * (original + previous lemmas).  Deletion lines are ignored, which is sound (a larger clause
 * database only strengthens propagation and contains only implied clauses).
 * Prints VERIFIED when the empty clause (or a top-level conflict) is reached with every lemma RUP.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int nvars, *arena, arena_n, arena_cap;
static int *cstart, *clen, ncl, cl_cap;
static int **wl, *wn, *wc;          /* watch lists per literal */
static signed char *val;            /* per literal: 1 true, -1 false, 0 unassigned */
static int *trail, tn, qhead;

static int L(int x) { return x > 0 ? 2 * x : 2 * (-x) + 1; }
static int NEG(int l) { return l ^ 1; }

static void watch(int l, int c) {
    if (wn[l] == wc[l]) { wc[l] = wc[l] ? 2 * wc[l] : 4; wl[l] = realloc(wl[l], wc[l] * sizeof(int)); }
    wl[l][wn[l]++] = c;
}
static void assign(int l) { val[l] = 1; val[NEG(l)] = -1; trail[tn++] = l; }

/* returns 1 on conflict */
static int propagate(void) {
    while (qhead < tn) {
        int p = trail[qhead++];
        int fl = NEG(p);               /* literal that became false */
        int *ws = wl[fl];
        int i = 0, j = 0, n = wn[fl];
        while (i < n) {
            int c = ws[i++];
            int *cl = arena + cstart[c];
            if (cl[0] == fl) { cl[0] = cl[1]; cl[1] = fl; }
            if (val[cl[0]] == 1) { ws[j++] = c; continue; }
            int k, found = 0;
            for (k = 2; k < clen[c]; k++) {
                if (val[cl[k]] != -1) {
                    int t = cl[1]; cl[1] = cl[k]; cl[k] = t;
                    watch(cl[1], c); found = 1; break;
                }
            }
            if (found) continue;
            ws[j++] = c;
            if (val[cl[0]] == -1) {     /* conflict */
                while (i < n) ws[j++] = ws[i++];
                wn[fl] = j;
                return 1;
            }
            assign(cl[0]);
        }
        wn[fl] = j;
    }
    return 0;
}

static int topconflict = 0;

/* add clause (lits as internal literals), at top level. */
static void add_clause(int *lits, int n) {
    /* dedupe, drop tautologies */
    int m = 0;
    for (int i = 0; i < n; i++) {
        int dup = 0;
        for (int j = 0; j < m; j++) {
            if (lits[j] == lits[i]) dup = 1;
            if (lits[j] == NEG(lits[i])) return;   /* tautology */
        }
        if (!dup) lits[m++] = lits[i];
    }
    n = m;
    if (topconflict) return;
    if (n == 0) { topconflict = 1; return; }
    /* order: non-false literals first */
    int a = 0;
    for (int i = 0; i < n; i++) if (val[lits[i]] != -1) { int t = lits[a]; lits[a] = lits[i]; lits[i] = t; a++; }
    if (ncl == cl_cap) { cl_cap = cl_cap ? 2 * cl_cap : 1024; cstart = realloc(cstart, cl_cap * sizeof(int)); clen = realloc(clen, cl_cap * sizeof(int)); }
    if (arena_n + n > arena_cap) { while (arena_n + n > arena_cap) arena_cap = arena_cap ? 2 * arena_cap : 1 << 20; arena = realloc(arena, arena_cap * sizeof(int)); }
    int c = ncl++;
    cstart[c] = arena_n; clen[c] = n;
    memcpy(arena + arena_n, lits, n * sizeof(int)); arena_n += n;
    if (n == 1) {
        if (val[lits[0]] == -1) { topconflict = 1; return; }
        if (val[lits[0]] == 0) { assign(lits[0]); if (propagate()) topconflict = 1; }
        return;
    }
    int *cl = arena + cstart[c];
    watch(cl[0], c); watch(cl[1], c);
    if (a == 0) { topconflict = 1; return; }
    if (a == 1 && val[cl[0]] == 0) { assign(cl[0]); if (propagate()) topconflict = 1; }
}

static int rup(int *lits, int n) {
    if (topconflict) return 1;
    int save = tn, ok = 0;
    for (int i = 0; i < n; i++) {
        int l = lits[i];
        if (val[l] == 1) { ok = 1; break; }
        if (val[l] == 0) assign(NEG(l));
    }
    if (!ok) ok = propagate();
    while (tn > save) { int l = trail[--tn]; val[l] = 0; val[NEG(l)] = 0; }
    qhead = tn;
    return ok;
}

static int readclause(FILE *f, int *buf, int *n, int *isdel, int *eof) {
    int c, x, k = 0; *isdel = 0; *eof = 0;
    for (;;) {
        c = fgetc(f);
        while (c == ' ' || c == '\n' || c == '\r' || c == '\t') c = fgetc(f);
        if (c == EOF) { *eof = 1; return 0; }
        if (c == 'c' || c == 'p') { while (c != '\n' && c != EOF) c = fgetc(f); continue; }
        if (c == 'd') { *isdel = 1; continue; }
        ungetc(c, f);
        if (fscanf(f, "%d", &x) != 1) { *eof = 1; return 0; }
        if (x == 0) { *n = k; return 1; }
        if (abs(x) > nvars) { fprintf(stderr, "var %d out of range\n", x); exit(2); }
        buf[k++] = L(x);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    char line[256]; int ncls = 0;
    while (fgets(line, sizeof line, f)) { if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nvars, &ncls); break; } }
    nvars += 4000000;  /* proof may introduce no new vars in plain DRUP, but leave room */
    val = calloc(2 * nvars + 4, 1); trail = malloc((nvars + 4) * sizeof(int));
    wl = calloc(2 * nvars + 4, sizeof(int *)); wn = calloc(2 * nvars + 4, sizeof(int)); wc = calloc(2 * nvars + 4, sizeof(int));
    int *buf = malloc(1 << 22), n, isdel, eof, orig = 0;
    while (readclause(f, buf, &n, &isdel, &eof)) { add_clause(buf, n); orig++; }
    fclose(f);
    printf("original clauses read: %d (header %d); top-level conflict already: %d\n", orig, ncls, topconflict);
    FILE *g = fopen(argv[2], "r");
    long lemmas = 0, dels = 0, fails = 0;
    while (readclause(g, buf, &n, &isdel, &eof)) {
        if (isdel) { dels++; continue; }
        lemmas++;
        if (!rup(buf, n)) { fails++; if (fails <= 5) printf("lemma %ld NOT RUP (len %d)\n", lemmas, n); }
        add_clause(buf, n);
        if (topconflict) { printf("top-level conflict after lemma %ld\n", lemmas); break; }
    }
    fclose(g);
    printf("lemmas checked %ld, deletions ignored %ld, failures %ld, conflict %d\n", lemmas, dels, fails, topconflict);
    if (topconflict && fails == 0) { printf("VERIFIED\n"); return 0; }
    printf("NOT VERIFIED\n");
    return 1;
}
