/* Independent forward RUP checker (verification of claim C6).  Written from scratch for this check.
 *
 * usage: rupcheck FORMULA.cnf[.gz] PROOF.drat[.gz]   (text DRAT; gz or plain via zlib)
 *
 * Every added lemma must be RUP with respect to the original clauses plus all earlier lemmas.
 * Deletion lines are IGNORED (keeping more clauses can only make a RUP check succeed for a lemma that is
 * implied anyway, so ignoring deletions is sound; it only costs time).  The checker stops with
 * "VERIFIED" as soon as unit propagation at the top level is conflicting (the empty clause is then RUP),
 * and reports the 1-based index of that lemma (counting added lemmas only, deletions excluded).
 * A RAT-only lemma would be reported as a failure (no RAT support on purpose).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

static int *arena = NULL; static long asz = 0, acap = 0;          /* clauses: [n, l1..ln] */
static int nvars = 0;
static signed char *val = NULL;                                     /* per literal: 1 true, -1 false, 0 */
typedef struct { long *a; int n, cap; } wl_t;
static wl_t *W = NULL;                                              /* watch lists per literal */
static int *trail = NULL; static long tsz = 0, qhead = 0;

static inline int L2I(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int NEG(int i) { return i ^ 1; }

static void ensure_vars(int v) {
  if (v <= nvars) return;
  int nn = v + 1024;
  val = realloc(val, 2 * (size_t)(nn + 1)); memset(val + 2 * (nvars + 1), 0, 2 * (size_t)(nn - nvars));
  W = realloc(W, sizeof(wl_t) * 2 * (size_t)(nn + 1)); memset(W + 2 * (nvars + 1), 0, sizeof(wl_t) * 2 * (size_t)(nn - nvars));
  trail = realloc(trail, sizeof(int) * 2 * (size_t)(nn + 1));
  nvars = nn;
}
static void wpush(int li, long c) {
  wl_t *w = &W[li];
  if (w->n == w->cap) { w->cap = w->cap ? 2 * w->cap : 4; w->a = realloc(w->a, sizeof(long) * w->cap); }
  w->a[w->n++] = c;
}
static inline void assign(int li) { val[li] = 1; val[NEG(li)] = -1; trail[tsz++] = li; }

/* returns 1 on conflict */
static int propagate(void) {
  while (qhead < tsz) {
    int p = trail[qhead++];
    int fl = NEG(p);                 /* literal that became false */
    wl_t *w = &W[fl];
    int i = 0, j = 0, conflict = 0;
    while (i < w->n) {
      long c = w->a[i++];
      int *cl = &arena[c + 1]; int n = arena[c];
      if (cl[0] == fl) { cl[0] = cl[1]; cl[1] = fl; }
      if (val[cl[0]] == 1) { w->a[j++] = c; continue; }
      int k, found = 0;
      for (k = 2; k < n; k++) if (val[cl[k]] != -1) {
        cl[1] = cl[k]; cl[k] = fl; wpush(cl[1], c); found = 1; break;
      }
      if (found) continue;
      w->a[j++] = c;
      if (val[cl[0]] == -1) { conflict = 1; while (i < w->n) w->a[j++] = w->a[i++]; break; }
      assign(cl[0]);
    }
    w->n = j;
    if (conflict) return 1;
  }
  return 0;
}

static int topconflict = 0;
/* add clause (internal literal codes) permanently; returns 1 if top-level conflict arises */
static int add_clause(int *lits, int n) {
  /* dedupe, tautology */
  int m = 0;
  for (int i = 0; i < n; i++) {
    int dup = 0;
    for (int k = 0; k < m; k++) { if (lits[k] == lits[i]) dup = 1; if (lits[k] == NEG(lits[i])) return 0; }
    if (!dup) lits[m++] = lits[i];
  }
  n = m;
  /* move non-false literals to the front */
  int nf = 0;
  for (int i = 0; i < n; i++) if (val[lits[i]] != -1) { int t = lits[nf]; lits[nf] = lits[i]; lits[i] = t; nf++; }
  for (int i = 0; i < n; i++) if (val[lits[i]] == 1) { /* satisfied at top level: still store (harmless) */ }
  if (n == 0 || nf == 0) return 1;             /* falsified at top level */
  if (n == 1 || nf == 1) {
    if (n >= 2) {                               /* store with watches lits[0] (non-false) and lits[1] */
      if (acap < asz + n + 1) { acap = 2 * (asz + n + 1) + 1024; arena = realloc(arena, sizeof(int) * acap); }
      long c = asz; arena[asz++] = n; for (int i = 0; i < n; i++) arena[asz++] = lits[i];
      wpush(lits[0], c); wpush(lits[1], c);
    }
    if (val[lits[0]] == 0) { assign(lits[0]); if (propagate()) return 1; }
    return 0;
  }
  if (acap < asz + n + 1) { acap = 2 * (asz + n + 1) + 1024; arena = realloc(arena, sizeof(int) * acap); }
  long c = asz; arena[asz++] = n; for (int i = 0; i < n; i++) arena[asz++] = lits[i];
  wpush(lits[0], c); wpush(lits[1], c);
  return 0;
}

/* RUP test under the current (conflict-free, fully propagated) top level */
static int rup(int *lits, int n) {
  long save = tsz;
  int ok = 0;
  for (int i = 0; i < n; i++) {
    if (val[lits[i]] == 1) { ok = 1; break; }
    if (val[lits[i]] == 0) assign(NEG(lits[i]));
  }
  if (!ok) ok = propagate();
  while (tsz > save) { int li = trail[--tsz]; val[li] = 0; val[NEG(li)] = 0; }
  qhead = save;
  return ok;
}

/* simple tokenizer over gz stream */
static gzFile gz; static char buf[1 << 16]; static int bpos = 0, blen = 0;
static int gc(void) { if (bpos == blen) { blen = gzread(gz, buf, sizeof buf); bpos = 0; if (blen <= 0) return -1; } return buf[bpos++]; }
static void skipline(void) { int c; while ((c = gc()) != -1 && c != '\n'); }
/* read next token: returns 0 at EOF, 1 int, 2 'd' marker, 3 comment/p line skipped */
static int nexttok(long *x) {
  int c;
  for (;;) {
    c = gc(); if (c == -1) return 0;
    if (c == ' ' || c == '\n' || c == '\t' || c == '\r') continue;
    if (c == 'c' || c == 'p') { skipline(); continue; }
    if (c == 'd') return 2;
    int neg = 0; long v = 0;
    if (c == '-') { neg = 1; c = gc(); }
    if (c < '0' || c > '9') { fprintf(stderr, "parse error char %d\n", c); exit(3); }
    while (c >= '0' && c <= '9') { v = 10 * v + (c - '0'); c = gc(); }
    *x = neg ? -v : v; return 1;
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
  ensure_vars(1);
  int *lits = malloc(sizeof(int) * 1000000); int n = 0; long x; int t;
  gz = gzopen(argv[1], "rb"); if (!gz) { perror(argv[1]); return 2; }
  long ncls = 0;
  while ((t = nexttok(&x)) != 0) {
    if (t == 2) { fprintf(stderr, "d in cnf\n"); return 2; }
    if (x == 0) { ncls++; if (!topconflict && add_clause(lits, n)) topconflict = 1; n = 0; }
    else { int v = (int)(x > 0 ? x : -x); ensure_vars(v); lits[n++] = L2I((int)x); }
  }
  gzclose(gz);
  printf("formula: %ld clauses, top-level conflict after formula: %d\n", ncls, topconflict);
  if (topconflict) { printf("VERIFIED (formula itself propagates to conflict)\n"); return 0; }
  gz = gzopen(argv[2], "rb"); bpos = blen = 0; if (!gz) { perror(argv[2]); return 2; }
  long nadd = 0, ndel = 0; int isdel = 0; n = 0;
  while ((t = nexttok(&x)) != 0) {
    if (t == 2) { isdel = 1; continue; }
    if (x != 0) { int v = (int)(x > 0 ? x : -x); ensure_vars(v); lits[n++] = L2I((int)x); continue; }
    if (isdel) { ndel++; isdel = 0; n = 0; continue; }
    nadd++;
    if (!rup(lits, n)) {
      printf("FAILED: lemma %ld (of size %d) is not RUP\n", nadd, n);
      return 1;
    }
    if (add_clause(lits, n)) {
      printf("VERIFIED: top-level conflict after lemma %ld (deletions seen so far %ld, ignored)\n", nadd, ndel);
      return 0;
    }
    n = 0;
  }
  printf("NOT VERIFIED: proof ended after %ld lemmas without a top-level conflict\n", nadd);
  return 1;
}
