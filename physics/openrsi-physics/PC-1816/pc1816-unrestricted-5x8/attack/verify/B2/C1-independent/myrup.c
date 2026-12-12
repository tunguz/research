/* myrup.c -- independent forward RUP checker (written for this verification; not the track's).
 *
 * usage: myrup formula.cnf proof.drat
 * Every proof lemma must be RUP w.r.t. the original clauses plus all earlier lemmas.
 * Deletion lines ("d ...") are IGNORED (sound: the clause database only grows, and every clause
 * in it is implied by the formula).  RAT-only lemmas are therefore rejected.
 * Accepts iff the empty clause is derived (top-level conflict).  Exit code 0 = VERIFIED.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { long *a; int n, cap; } vec;
static int nv;                 /* number of variables */
static int *arena; static long asz = 0, acap = 0;
static vec *W;                 /* watch lists, indexed by lit index */
static signed char *val;       /* per var: 0, 1, -1 */
static int *trail; static int tlen = 0, qhead = 0;
static int unsat = 0;

static inline int li(int lit) { return lit > 0 ? 2 * lit : -2 * lit + 1; }
static inline int value(int lit) { int v = val[abs(lit)]; return lit > 0 ? v : -v; }
static void vpush(vec *w, long x) {
  if (w->n == w->cap) { w->cap = w->cap ? 2 * w->cap : 4; w->a = realloc(w->a, sizeof(long) * w->cap); }
  w->a[w->n++] = x;
}
static void assign(int lit) { val[abs(lit)] = lit > 0 ? 1 : -1; trail[tlen++] = lit; }

/* returns 1 on conflict */
static int propagate(void) {
  while (qhead < tlen) {
    int p = trail[qhead++];
    int fl = -p;                       /* literal that became false */
    vec *w = &W[li(fl)];
    int i, j = 0, n = w->n;
    for (i = 0; i < n; i++) {
      long off = w->a[i];
      int len = arena[off];
      int *c = &arena[off + 1];
      if (c[0] == fl) { c[0] = c[1]; c[1] = fl; }
      if (value(c[0]) == 1) { w->a[j++] = off; continue; }
      int k, found = 0;
      for (k = 2; k < len; k++) {
        if (value(c[k]) != -1) {
          int t = c[1]; c[1] = c[k]; c[k] = t;
          vpush(&W[li(c[1])], off);
          found = 1; break;
        }
      }
      if (found) continue;
      w->a[j++] = off;
      if (value(c[0]) == -1) {          /* conflict */
        for (i = i + 1; i < n; i++) w->a[j++] = w->a[i];
        w->n = j;
        return 1;
      }
      assign(c[0]);
    }
    w->n = j;
  }
  return 0;
}

static void undo(int saved) {
  while (tlen > saved) { val[abs(trail[--tlen])] = 0; }
  qhead = saved;
}

static int cmpint(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }

/* add clause permanently at top level; lits may be modified */
static void add_clause(int *lits, int n) {
  if (unsat) return;
  /* dedupe, tautology check */
  qsort(lits, n, sizeof(int), cmpint);
  int m = 0, k;
  for (k = 0; k < n; k++) {
    if (m > 0 && lits[m - 1] == lits[k]) continue;
    lits[m++] = lits[k];
  }
  n = m;
  for (k = 0; k < n; k++) {             /* tautology: x and -x both present */
    int x = lits[k];
    if (x > 0) { int t; for (t = 0; t < n; t++) if (lits[t] == -x) return; }
  }
  int nf = 0;
  for (k = 0; k < n; k++) {
    int v = value(lits[k]);
    if (v == 1) return;                 /* satisfied forever at top level */
    if (v == 0) { int t = lits[nf]; lits[nf] = lits[k]; lits[k] = t; nf++; }
  }
  if (nf == 0) { unsat = 1; return; }
  if (nf == 1) {
    assign(lits[0]);
    if (propagate()) unsat = 1;
    return;
  }
  if (asz + n + 1 > acap) { acap = 2 * (asz + n + 1) + 1024; arena = realloc(arena, sizeof(int) * acap); }
  long off = asz;
  arena[asz++] = n;
  for (k = 0; k < n; k++) arena[asz++] = lits[k];
  vpush(&W[li(lits[0])], off);
  vpush(&W[li(lits[1])], off);
}

static int rup(const int *lits, int n) {
  if (unsat) return 1;
  int saved = tlen, k;
  for (k = 0; k < n; k++) {
    int v = value(lits[k]);
    if (v == 1) { undo(saved); return 1; }
    if (v == 0) assign(-lits[k]);
  }
  int conf = propagate();
  undo(saved);
  return conf;
}

static char *slurp(const char *fn, long *len) {
  FILE *f = fopen(fn, "rb");
  if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(2); }
  fseek(f, 0, SEEK_END); *len = ftell(f); fseek(f, 0, SEEK_SET);
  char *b = malloc(*len + 1);
  if (fread(b, 1, *len, f) != (size_t)*len) { fprintf(stderr, "read error\n"); exit(2); }
  b[*len] = 0; fclose(f); return b;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: myrup cnf proof\n"); return 2; }
  long clen, plen;
  char *cb = slurp(argv[1], &clen), *pb = slurp(argv[2], &plen);
  /* header */
  int ncl = 0; char *s = cb;
  while (*s) {
    while (*s == ' ' || *s == '\n' || *s == '\r' || *s == '\t') s++;
    if (*s == 'c') { while (*s && *s != '\n') s++; continue; }
    if (*s == 'p') { if (sscanf(s, "p cnf %d %d", &nv, &ncl) != 2) { fprintf(stderr, "bad header\n"); return 2; } while (*s && *s != '\n') s++; break; }
    break;
  }
  /* max var in proof */
  int maxv = nv; { char *t = pb; while (*t) { if (*t == '-' || (*t >= '0' && *t <= '9')) { long x = strtol(t, &t, 10); if (labs(x) > maxv) maxv = (int)labs(x); } else t++; } }
  nv = maxv;
  W = calloc(2 * (size_t)nv + 4, sizeof(vec));
  val = calloc((size_t)nv + 2, 1);
  trail = malloc(sizeof(int) * ((size_t)nv + 2));
  int *buf = malloc(sizeof(int) * 1000000); int bn = 0;
  long nclauses = 0;
  /* formula */
  while (*s) {
    while (*s == ' ' || *s == '\n' || *s == '\r' || *s == '\t') s++;
    if (!*s) break;
    if (*s == 'c') { while (*s && *s != '\n') s++; continue; }
    long x = strtol(s, &s, 10);
    if (x == 0) { add_clause(buf, bn); bn = 0; nclauses++; }
    else buf[bn++] = (int)x;
  }
  if (nclauses != ncl) fprintf(stderr, "warning: header says %d clauses, read %ld\n", ncl, nclauses);
  if (!unsat && propagate()) unsat = 1;
  fprintf(stderr, "formula: %d vars, %ld clauses; top-level conflict after formula: %d\n", nv, nclauses, unsat);
  /* proof */
  long nlem = 0, ndel = 0, line = 0; char *t = pb; int del = 0, emptyseen = 0;
  bn = 0;
  while (*t) {
    while (*t == ' ' || *t == '\r' || *t == '\t') t++;
    if (*t == '\n') { t++; continue; }
    if (!*t) break;
    if (*t == 'c') { while (*t && *t != '\n') t++; continue; }
    if (*t == 'd') { del = 1; t++; continue; }
    long x = strtol(t, &t, 10);
    if (x != 0) { buf[bn++] = (int)x; continue; }
    line++;
    if (del) { ndel++; del = 0; bn = 0; continue; }
    nlem++;
    if (!rup(buf, bn)) {
      printf("FAILED: lemma %ld (proof clause %ld) is not RUP\n", nlem, line);
      return 1;
    }
    if (bn == 0) emptyseen = 1;
    add_clause(buf, bn);
    bn = 0;
    if (unsat) break;
  }
  if (unsat) { printf("VERIFIED: empty clause derived after %ld lemmas (%ld deletions ignored; explicit empty lemma reached: %d)\n", nlem, ndel, emptyseen); return 0; }
  printf("FAILED: proof ended (%ld lemmas) without deriving the empty clause\n", nlem);
  return 1;
}
