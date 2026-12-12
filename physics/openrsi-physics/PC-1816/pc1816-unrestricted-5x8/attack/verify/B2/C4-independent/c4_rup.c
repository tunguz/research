/* c4_rup.c -- independent forward RUP checker for track B2 claim C4 (written from scratch,
 * not derived from the track's drup_check.c).
 *
 * usage:  c4_rup FORMULA.cnf < PROOF.drat        (plain-text DIMACS / DRAT, deletions ignored)
 *
 * Soundness argument (why "VERIFIED" implies the formula is UNSAT):
 *   - deletions are ignored, so the clause database only ever grows: DB = formula + accepted
 *     lemmas;
 *   - a lemma C is accepted only if assigning the negation of its literals and unit-propagating
 *     over DB yields a clause whose literals are ALL false; every unit implication and every
 *     conflict found by the watched-literal propagation is re-validated by a full scan of the
 *     clause (abort on mismatch), so a bug in the watch bookkeeping can only cause spurious
 *     FAILs, never a spurious acceptance;
 *   - hence every accepted lemma is implied by the formula; "VERIFIED" is printed only when
 *     unit propagation over DB at the top level reaches a validated conflict.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int *d; int n, cap; } vec;

static int nvars = 0;
static signed char *asg = NULL;        /* asg[v] in {-1,0,1} */
static vec *wl = NULL;                 /* watch lists indexed by 2*v + (lit<0) */
static int *trail = NULL; static int trail_n = 0, qhead = 0;
static int *pool = NULL; static long pool_n = 0, pool_cap = 0;
static long *cst = NULL; static int *csz = NULL; static int ncl = 0, ncl_cap = 0;
static long n_unit_checks = 0, n_confl_checks = 0;

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); printf("s ERROR\n"); exit(2); }

static void ensure_var(int v) {
    if (v <= nvars) return;
    int nn = v + 1024;
    asg = realloc(asg, (size_t)(nn + 1));
    memset(asg + nvars + 1, 0, (size_t)(nn - nvars));
    wl = realloc(wl, sizeof(vec) * (size_t)(2 * nn + 2));
    memset(wl + 2 * nvars + 2, 0, sizeof(vec) * (size_t)(2 * (nn - nvars)));
    trail = realloc(trail, sizeof(int) * (size_t)(nn + 2));
    if (!asg || !wl || !trail) die("oom");
    nvars = nn;
}
static inline int widx(int l) { return l > 0 ? 2 * l : 2 * (-l) + 1; }
static inline int val(int l) { int a = asg[l > 0 ? l : -l]; return l > 0 ? a : -a; }
static inline void setlit(int l) { asg[l > 0 ? l : -l] = (signed char)(l > 0 ? 1 : -1); trail[trail_n++] = l; }
static void vpush(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->d = realloc(v->d, sizeof(int) * (size_t)v->cap); if (!v->d) die("oom"); }
    v->d[v->n++] = x;
}

/* store a clause (literals already deduplicated, size >= 2), watch positions 0 and 1 */
static int store(const int *c, int n) {
    if (ncl == ncl_cap) {
        ncl_cap = ncl_cap ? 2 * ncl_cap : 1 << 16;
        cst = realloc(cst, sizeof(long) * (size_t)ncl_cap); csz = realloc(csz, sizeof(int) * (size_t)ncl_cap);
        if (!cst || !csz) die("oom");
    }
    if (pool_n + n > pool_cap) {
        while (pool_n + n > pool_cap) pool_cap = pool_cap ? 2 * pool_cap : 1 << 20;
        pool = realloc(pool, sizeof(int) * (size_t)pool_cap); if (!pool) die("oom");
    }
    memcpy(pool + pool_n, c, sizeof(int) * (size_t)n);
    cst[ncl] = pool_n; csz[ncl] = n; pool_n += n;
    vpush(&wl[widx(c[0])], ncl); vpush(&wl[widx(c[1])], ncl);
    return ncl++;
}

/* full-scan validation helpers */
static void check_unit(int ci, int unit) {
    int *c = pool + cst[ci]; int n = csz[ci], seen = 0;
    for (int k = 0; k < n; k++) { if (c[k] == unit) { seen = 1; if (val(c[k]) != 0) die("unit literal not unassigned"); } else if (val(c[k]) != -1) die("bad unit implication"); }
    if (!seen) die("unit literal missing");
    n_unit_checks++;
}
static void check_conflict(int ci) {
    int *c = pool + cst[ci]; int n = csz[ci];
    for (int k = 0; k < n; k++) if (val(c[k]) != -1) die("bad conflict");
    n_confl_checks++;
}

static int propagate(void) {
    while (qhead < trail_n) {
        int p = trail[qhead++];
        int fl = -p;                         /* literal that just became false */
        vec *w = &wl[widx(fl)];
        int i = 0, j = 0, n = w->n;
        int *ws = w->d;
        while (i < n) {
            int ci = ws[i++];
            int *c = pool + cst[ci]; int len = csz[ci];
            if (c[0] == fl) { c[0] = c[1]; c[1] = fl; }
            if (c[1] != fl) die("watch invariant broken");
            if (val(c[0]) == 1) { ws[j++] = ci; continue; }
            int found = 0;
            for (int k = 2; k < len; k++) {
                if (val(c[k]) != -1) {
                    c[1] = c[k]; c[k] = fl;
                    vpush(&wl[widx(c[1])], ci);
                    ws = w->d;              /* (w itself is never pushed to here, but be safe) */
                    found = 1; break;
                }
            }
            if (found) continue;
            ws[j++] = ci;
            if (val(c[0]) == -1) {
                check_conflict(ci);
                while (i < n) ws[j++] = ws[i++];
                w->n = j;
                return 1;
            }
            check_unit(ci, c[0]);
            setlit(c[0]);
        }
        w->n = j;
    }
    return 0;
}

/* tokenizer over stdio */
static int rd_int(FILE *f, int *out, int *is_d) {
    int ch;
    *is_d = 0;
    for (;;) {
        ch = getc_unlocked(f);
        if (ch == EOF) return 0;
        if (ch == ' ' || ch == '\n' || ch == '\r' || ch == '\t') continue;
        if (ch == 'c') { while ((ch = getc_unlocked(f)) != EOF && ch != '\n'); continue; }
        if (ch == 'd') { *is_d = 1; continue; }
        break;
    }
    int neg = 0, v = 0;
    if (ch == '-') { neg = 1; ch = getc_unlocked(f); }
    if (ch < '0' || ch > '9') die("parse error");
    while (ch >= '0' && ch <= '9') { v = v * 10 + (ch - '0'); ch = getc_unlocked(f); }
    *out = neg ? -v : v;
    return 1;
}

static int *buf = NULL; static int buf_cap = 0;
static signed char *mark = NULL; static int mark_n = 0;
/* deduplicate in place; returns new size, or -1 if tautology */
static int dedup(int *c, int n) {
    int maxv = 0;
    for (int k = 0; k < n; k++) { int v = c[k] > 0 ? c[k] : -c[k]; if (v > maxv) maxv = v; }
    ensure_var(maxv);
    if (maxv + 1 > mark_n) { mark = realloc(mark, (size_t)(maxv + 1024)); memset(mark + mark_n, 0, (size_t)(maxv + 1024 - mark_n)); mark_n = maxv + 1024; }
    int m = 0, taut = 0;
    for (int k = 0; k < n; k++) {
        int l = c[k], v = l > 0 ? l : -l; signed char s = l > 0 ? 1 : -1;
        if (mark[v] == s) continue;
        if (mark[v] == -s) { taut = 1; continue; }
        mark[v] = s; c[m++] = l;
    }
    for (int k = 0; k < n; k++) { int v = c[k] > 0 ? c[k] : -c[k]; mark[v] = 0; }
    for (int k = 0; k < m; k++) { int v = c[k] > 0 ? c[k] : -c[k]; mark[v] = 0; }
    return taut ? -1 : m;
}
static int read_clause(FILE *f, int *n_out, int *is_del) {
    int x, d, n = 0, first = 1;
    *is_del = 0;
    for (;;) {
        if (!rd_int(f, &x, &d)) { if (n == 0 && first) return 0; die("truncated clause"); }
        if (first) { *is_del = d; first = 0; }
        if (x == 0) break;
        if (n == buf_cap) { buf_cap = buf_cap ? 2 * buf_cap : 1024; buf = realloc(buf, sizeof(int) * (size_t)buf_cap); }
        buf[n++] = x;
    }
    *n_out = n;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s FORMULA.cnf < PROOF\n", argv[0]); return 2; }
    clock_t t0 = clock();
    FILE *fc = fopen(argv[1], "r"); if (!fc) die("cannot open formula");
    /* header */
    int hv = -1, hc = -1; char line[256];
    while (fgets(line, sizeof line, fc)) {
        if (line[0] == 'c') continue;
        if (line[0] == 'p') { if (sscanf(line, "p cnf %d %d", &hv, &hc) != 2) die("bad header"); break; }
        die("no header");
    }
    if (hv < 0) die("no header");
    ensure_var(hv);
    int top_conflict = 0, nread = 0, ntaut = 0, nstored = 0;
    int *units = NULL; int nunits = 0, units_cap = 0;
    int n, isd;
    while (read_clause(fc, &n, &isd)) {
        if (isd) die("deletion in formula");
        nread++;
        int m = dedup(buf, n);
        if (m < 0) { ntaut++; continue; }
        if (m == 0) { top_conflict = 1; continue; }
        if (m == 1) { if (nunits == units_cap) { units_cap = units_cap ? 2 * units_cap : 64; units = realloc(units, sizeof(int) * (size_t)units_cap); } units[nunits++] = buf[0]; continue; }
        store(buf, m); nstored++;
    }
    fclose(fc);
    if (nread != hc) fprintf(stderr, "warning: header says %d clauses, read %d\n", hc, nread);
    for (int k = 0; k < nunits && !top_conflict; k++) {
        int v = val(units[k]);
        if (v == -1) top_conflict = 1; else if (v == 0) setlit(units[k]);
    }
    if (!top_conflict && propagate()) top_conflict = 1;
    printf("c formula: header %d vars %d clauses; read %d; tautologies %d; stored(>=2) %d; unit clauses %d; top-level trail %d%s\n",
           hv, hc, nread, ntaut, nstored, nunits, trail_n, top_conflict ? " (TOP-LEVEL CONFLICT ALREADY)" : "");
    fflush(stdout);

    long nlem = 0, ndel = 0, nlemtaut = 0, conflict_at = top_conflict ? 0 : -1, empty_line_at = -1, after = 0;
    while (read_clause(stdin, &n, &isd)) {
        if (isd) { ndel++; continue; }
        nlem++;
        if (n == 0 && empty_line_at < 0) empty_line_at = nlem;
        if (top_conflict) { after++; continue; }
        int m = dedup(buf, n);
        if (m < 0) { nlemtaut++; continue; }
        /* RUP check */
        int saved = trail_n, sat = 0;
        for (int k = 0; k < m; k++) if (val(buf[k]) == 1) { sat = 1; break; }
        if (!sat) {
            for (int k = 0; k < m; k++) { int v = val(buf[k]); if (v == 0) setlit(-buf[k]); }
            int confl = propagate();
            for (int t = trail_n - 1; t >= saved; t--) { int l = trail[t]; asg[l > 0 ? l : -l] = 0; }
            trail_n = saved; qhead = saved;
            if (!confl) {
                printf("c FAIL: lemma %ld is not RUP:", nlem);
                for (int k = 0; k < m; k++) printf(" %d", buf[k]);
                printf(" 0\ns NOT VERIFIED\n");
                return 1;
            }
        }
        /* add lemma at top level */
        if (m == 0) { top_conflict = 1; conflict_at = nlem; continue; }
        if (sat) {
            /* satisfied at top level: watch the true literal first */
            if (m == 1) continue;
            int tpos = 0; for (int k = 0; k < m; k++) if (val(buf[k]) == 1) { tpos = k; break; }
            int tmp = buf[0]; buf[0] = buf[tpos]; buf[tpos] = tmp;
            store(buf, m);
            continue;
        }
        int nf = 0;
        for (int k = 0; k < m && nf < 2; k++) if (val(buf[k]) == 0) { int tmp = buf[nf]; buf[nf] = buf[k]; buf[k] = tmp; nf++; }
        if (nf == 0) { top_conflict = 1; conflict_at = nlem; continue; }
        if (m >= 2) store(buf, m);
        if (nf == 1) {
            setlit(buf[0]);
            if (propagate()) { top_conflict = 1; conflict_at = nlem; }
        }
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("c proof: %ld lemmas (%ld tautological skipped), %ld deletions ignored; explicit empty-clause line at lemma %ld; "
           "top-level conflict reached at lemma %ld; %ld lemmas after it not checked; validated units %ld, conflicts %ld; %.1f s\n",
           nlem, nlemtaut, ndel, empty_line_at, conflict_at, after, n_unit_checks, n_confl_checks, secs);
    if (top_conflict) { printf("s VERIFIED\n"); return 0; }
    printf("s NOT VERIFIED (no top-level conflict)\n");
    return 1;
}
