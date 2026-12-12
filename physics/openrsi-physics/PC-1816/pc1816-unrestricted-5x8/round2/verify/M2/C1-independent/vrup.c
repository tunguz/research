/* vrup.c -- verifier's own forward RUP checker (claim C1 verification, track M2 round 2).
 * Written from scratch.  Usage: vrup FORMULA.cnf PROOF.drat   (plain text DIMACS / DRAT, no gzip)
 * Every non-deletion proof line must be a RUP lemma w.r.t. formula + earlier lemmas
 * (deletions are ignored: sound for refutations, the clause set only grows).
 * Succeeds when the top-level unit propagation of formula + lemmas reaches a conflict.
 * Two-watched-literal propagation; all temporary assignments are undone after each check.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int nv = 0;
static int *arena = NULL; static long asz = 0, acap = 0;   /* clause storage: [len, lits...] */
static long **wl = NULL; static int *wn = NULL, *wc = NULL;  /* watch lists per literal index (clause offsets) */
static signed char *val = NULL;                           /* val[var]: 0 unassigned, 1 true, -1 false */
static int *trail = NULL; static int tn = 0, qh = 0;

static inline int lidx(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int lval(int l) { int v = val[abs(l)]; return l > 0 ? v : -v; }
static void die(const char *m) { fprintf(stderr, "error: %s\n", m); exit(2); }

static void watch(int l, long off) {
    int i = lidx(l);
    if (wn[i] == wc[i]) { wc[i] = wc[i] ? 2 * wc[i] : 4; wl[i] = realloc(wl[i], sizeof(long) * wc[i]); if (!wl[i]) die("oom"); }
    wl[i][wn[i]++] = off;
}
static void assign(int l) { val[abs(l)] = l > 0 ? 1 : -1; trail[tn++] = l; }

/* returns 1 on conflict */
static int propagate(void) {
    while (qh < tn) {
        int fl = -trail[qh++];          /* literal that became false */
        int i = lidx(fl);
        long *w = wl[i]; int n = wn[i], j = 0, k;
        for (k = 0; k < n; k++) {
            long off = w[k];
            int *c = arena + off; int len = c[0]; int *L = c + 1;
            if (L[0] == fl) { L[0] = L[1]; L[1] = fl; }
            if (lval(L[0]) == 1) { w[j++] = off; continue; }
            int found = 0;
            for (int t = 2; t < len; t++) {
                if (lval(L[t]) != -1) { int tmp = L[1]; L[1] = L[t]; L[t] = tmp; watch(L[1], off); found = 1; break; }
            }
            if (found) continue;
            w[j++] = off;
            if (lval(L[0]) == -1) {             /* conflict: keep remaining watches */
                for (k = k + 1; k < n; k++) w[j++] = w[k];
                wn[i] = j; return 1;
            }
            assign(L[0]);
        }
        wn[i] = j;
    }
    return 0;
}

static long store(int *lits, int len) {
    if (asz + len + 1 > acap) { acap = (asz + len + 1) * 2; arena = realloc(arena, sizeof(int) * acap); if (!arena) die("oom"); }
    long off = asz; arena[asz++] = len; for (int i = 0; i < len; i++) arena[asz++] = lits[i];
    return off;
}

/* read next clause (terminated by 0) from f into buf; returns length, -1 at EOF; *isdel set for 'd' lines */
static int readcl(FILE *f, int **buf, int *cap, int *isdel) {
    int c, len = 0; *isdel = 0;
    for (;;) {
        c = fgetc(f);
        if (c == EOF) return -1;
        if (c == 'c') { while ((c = fgetc(f)) != '\n' && c != EOF); continue; }
        if (c == 'p') { while ((c = fgetc(f)) != '\n' && c != EOF); continue; }
        if (c == 'd') { *isdel = 1; continue; }
        if (c == ' ' || c == '\n' || c == '\t' || c == '\r') continue;
        ungetc(c, f); break;
    }
    for (;;) {
        int x; if (fscanf(f, "%d", &x) != 1) die("parse");
        if (x == 0) return len;
        if (len == *cap) { *cap *= 2; *buf = realloc(*buf, sizeof(int) * *cap); }
        (*buf)[len++] = x;
    }
}

static int normalize(int *L, int len) {   /* remove duplicates; return -1 for tautology */
    int n = 0;
    for (int i = 0; i < len; i++) {
        int dup = 0;
        for (int j = 0; j < n; j++) { if (L[j] == L[i]) { dup = 1; break; } if (L[j] == -L[i]) return -1; }
        if (!dup) L[n++] = L[i];
    }
    return n;
}

int main(int argc, char **argv) {
    if (argc < 3) die("usage: vrup F.cnf P.drat");
    FILE *f = fopen(argv[1], "r"); if (!f) die("cnf");
    /* header */
    char line[256]; int ncl = 0;
    while (fgets(line, sizeof line, f)) { if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nv, &ncl); break; } }
    if (nv <= 0) die("header");
    int maxv = nv + 1;
    val = calloc(maxv + 1, 1); trail = malloc(sizeof(int) * (maxv + 1));
    wl = calloc(2 * maxv + 2, sizeof(long *)); wn = calloc(2 * maxv + 2, sizeof(int)); wc = calloc(2 * maxv + 2, sizeof(int));
    int cap = 1024, *buf = malloc(sizeof(int) * cap), isdel, len;
    int *units = malloc(sizeof(int) * 16); int nu = 0, ucap = 16; long nread = 0; int empty_in_formula = 0;
    while ((len = readcl(f, &buf, &cap, &isdel)) >= 0) {
        nread++;
        for (int i = 0; i < len; i++) if (abs(buf[i]) > nv) die("var out of range in formula");
        len = normalize(buf, len);
        if (len < 0) continue;
        if (len == 0) { empty_in_formula = 1; continue; }
        if (len == 1) { if (nu == ucap) { ucap *= 2; units = realloc(units, sizeof(int) * ucap); } units[nu++] = buf[0]; continue; }
        long off = store(buf, len);
        watch(buf[0], off); watch(buf[1], off);
    }
    fclose(f);
    printf("formula: %d vars, %d declared clauses, %ld read, %d units\n", nv, ncl, nread, nu);
    if (empty_in_formula) { printf("s VERIFIED (empty clause in formula)\n"); return 0; }
    int conflict = 0;
    for (int i = 0; i < nu && !conflict; i++) {
        int v = lval(units[i]);
        if (v == -1) conflict = 1; else if (v == 0) assign(units[i]);
    }
    if (!conflict) conflict = propagate();
    if (conflict) { printf("s VERIFIED (top-level conflict in formula)\n"); return 0; }
    FILE *p = fopen(argv[2], "r"); if (!p) die("proof");
    long lem = 0, dels = 0, fails = 0;
    while ((len = readcl(p, &buf, &cap, &isdel)) >= 0) {
        if (isdel) { dels++; continue; }
        lem++;
        for (int i = 0; i < len; i++) if (abs(buf[i]) > nv) die("var out of range in proof (no extension vars allowed)");
        len = normalize(buf, len);
        if (len < 0) continue;                      /* tautology: trivially implied, not needed */
        /* RUP check */
        int save = tn, sat = 0;
        for (int i = 0; i < len; i++) { int v = lval(buf[i]); if (v == 1) { sat = 1; break; } }
        if (!sat) {
            for (int i = 0; i < len; i++) if (lval(buf[i]) == 0) assign(-buf[i]);
            qh = save;
            int ok = propagate();
            while (tn > save) val[abs(trail[--tn])] = 0;
            qh = tn;
            if (!ok) { fails++; printf("FAIL: lemma %ld is not RUP\n", lem); return 1; }
        }
        /* add lemma */
        if (len == 0) { printf("s VERIFIED (empty lemma %ld is RUP)\n", lem); return 0; }
        /* order: non-false literals first */
        int nf = 0;
        for (int i = 0; i < len; i++) if (lval(buf[i]) != -1) { int t = buf[nf]; buf[nf] = buf[i]; buf[i] = t; nf++; }
        if (nf == 0) { printf("s VERIFIED: top-level conflict after lemma %ld (lemmas %ld, deletions ignored %ld)\n", lem, lem, dels); return 0; }
        if (len == 1) {
            if (lval(buf[0]) == 0) { assign(buf[0]); if (propagate()) { printf("s VERIFIED: top-level conflict after lemma %ld (deletions ignored %ld)\n", lem, dels); return 0; } }
            continue;
        }
        long off = store(buf, len);
        watch(buf[0], off); watch(buf[1], off);
        if (nf == 1 && lval(buf[0]) == 0) {
            assign(buf[0]);
            if (propagate()) { printf("s VERIFIED: top-level conflict after lemma %ld (deletions ignored %ld)\n", lem, dels); return 0; }
        }
    }
    printf("s NOT VERIFIED: proof ended without conflict (lemmas %ld, fails %ld)\n", lem, fails);
    return 1;
}
