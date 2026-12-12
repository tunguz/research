/*
 * rupfwd.c -- independent forward RUP checker for text DRAT/DRUP proofs (verification of claim C2).
 * Written from scratch for the C2 adversarial check; it shares no code with the track's drup_check.c.
 *
 *   usage: rupfwd FORMULA.cnf PROOF.drat [--keep-going]
 *
 * Semantics.  Every non-deletion proof line must be a RUP consequence of (original clauses + all
 * earlier lemmas).  Deletion lines are read and ignored: if a lemma is RUP w.r.t. a clause set S it is
 * RUP w.r.t. every superset of S, and every clause in the growing set is implied by the formula, so
 * ignoring deletions can only make the check more permissive in a sound way (every accepted lemma is
 * still implied by the formula).  The formula is declared refuted as soon as unit propagation on the
 * top-level clause set yields a conflict (equivalently the empty clause is RUP).
 *
 * Implementation: two-watched-literal unit propagation.  Top-level assignments are never undone
 * (deletions are ignored), so clauses are stored with their top-level-false literals removed and
 * clauses satisfied at top level are dropped.  Plain text input only (decompress .gz first).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int *d; int sz, cap; } vec;

static int nvars = 0, maxvar = 0;
static signed char *vval;  /* value of the positive literal of each variable */
static int *trail; static int trail_sz = 0, qhead = 0;
static vec *watches;       /* indexed by 2*v + (lit<0) */
static int *arena; static long arena_sz = 0, arena_cap = 0;
static long props = 0;

static inline int lidx(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int value(int l) { int v = vval[l > 0 ? l : -l]; return l > 0 ? v : -v; }
static void push(vec *w, int x) {
  if (w->sz == w->cap) { w->cap = w->cap ? 2 * w->cap : 4; w->d = realloc(w->d, sizeof(int) * w->cap);
    if (!w->d) { fprintf(stderr, "oom\n"); exit(3); } }
  w->d[w->sz++] = x;
}
static inline void assign(int l) { vval[l > 0 ? l : -l] = l > 0 ? 1 : -1; trail[trail_sz++] = l; }

/* returns 1 on conflict */
static int propagate(void) {
  while (qhead < trail_sz) {
    int p = trail[qhead++];
    int fl = -p;                      /* literal that just became false */
    vec *w = &watches[lidx(fl)];
    int i = 0, j = 0, n = w->sz, conflict = 0;
    props++;
    while (i < n) {
      int cref = w->d[i++];
      int sz = arena[cref];
      int *c = &arena[cref + 1];
      if (c[0] == fl) { c[0] = c[1]; c[1] = fl; }
      if (c[1] != fl) { fprintf(stderr, "watch invariant broken\n"); exit(4); }
      if (value(c[0]) == 1) { w->d[j++] = cref; continue; }
      int found = 0;
      for (int k = 2; k < sz; k++) {
        if (value(c[k]) != -1) {
          c[1] = c[k]; c[k] = fl;
          push(&watches[lidx(c[1])], cref);
          found = 1; break;
        }
      }
      if (found) continue;
      w->d[j++] = cref;
      if (value(c[0]) == -1) {
        conflict = 1;
        while (i < n) w->d[j++] = w->d[i++];
        break;
      }
      assign(c[0]);
    }
    w->sz = j;
    if (conflict) return 1;
  }
  return 0;
}

static void ensure_var(int v) {
  if (v > maxvar) { fprintf(stderr, "literal %d exceeds variable bound %d\n", v, maxvar); exit(5); }
}

/* normalise: remove duplicates; returns -1 if tautology, else new size */
static int *mark; /* per literal index, stamp */
static int stamp = 1;
static int normalise(int *lits, int n) {
  stamp++;
  int m = 0;
  for (int k = 0; k < n; k++) {
    int l = lits[k];
    ensure_var(l > 0 ? l : -l);
    if (mark[lidx(-l)] == stamp) return -1;
    if (mark[lidx(l)] == stamp) continue;
    mark[lidx(l)] = stamp;
    lits[m++] = l;
  }
  return m;
}

/* add clause at top level (state fully propagated, no conflict). returns 1 if top-level conflict */
static int add_top(int *lits, int n, long *n_sat, long *n_stored) {
  for (int k = 0; k < n; k++) if (value(lits[k]) == 1) { (*n_sat)++; return 0; }
  int m = 0;
  for (int k = 0; k < n; k++) if (value(lits[k]) == 0) lits[m++] = lits[k];
  if (m == 0) return 1;
  if (m == 1) { assign(lits[0]); return propagate(); }
  if (arena_sz + m + 1 > arena_cap) {
    while (arena_sz + m + 1 > arena_cap) arena_cap = arena_cap ? 2 * arena_cap : (1 << 20);
    arena = realloc(arena, sizeof(int) * arena_cap);
    if (!arena) { fprintf(stderr, "oom\n"); exit(3); }
  }
  if (arena_sz > 2000000000L) { fprintf(stderr, "arena overflow\n"); exit(3); }
  int cref = (int)arena_sz;
  arena[arena_sz++] = m;
  for (int k = 0; k < m; k++) arena[arena_sz++] = lits[k];
  push(&watches[lidx(lits[0])], cref);
  push(&watches[lidx(lits[1])], cref);
  (*n_stored)++;
  return 0;
}

/* RUP check from the (propagated, conflict-free) top-level state */
static int rup(int *lits, int n) {
  for (int k = 0; k < n; k++) if (value(lits[k]) == 1) return 1;
  int save = trail_sz;
  for (int k = 0; k < n; k++) if (value(lits[k]) == 0) assign(-lits[k]);
  int conf = propagate();
  while (trail_sz > save) { int l = trail[--trail_sz]; vval[l > 0 ? l : -l] = 0; }
  qhead = save;
  return conf;
}

static char *slurp(const char *fn, long *len) {
  FILE *f = fopen(fn, "rb");
  if (!f) { perror(fn); exit(2); }
  fseek(f, 0, SEEK_END); *len = ftell(f); fseek(f, 0, SEEK_SET);
  char *b = malloc(*len + 1);
  if (fread(b, 1, *len, f) != (size_t)*len) { fprintf(stderr, "read error %s\n", fn); exit(2); }
  b[*len] = 0; fclose(f);
  return b;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s formula.cnf proof.drat [--keep-going]\n", argv[0]); return 2; }
  int keep_going = (argc > 3 && !strcmp(argv[3], "--keep-going"));
  clock_t t0 = clock();
  long flen; char *fb = slurp(argv[1], &flen);
  char *p = fb;
  long hdr_clauses = -1;
  /* header */
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
    if (*p == 'p') {
      if (sscanf(p, "p cnf %d %ld", &nvars, &hdr_clauses) != 2) { fprintf(stderr, "bad header\n"); return 2; }
      while (*p && *p != '\n') p++;
      break;
    }
    fprintf(stderr, "no header\n"); return 2;
  }
  maxvar = nvars + 1000; /* small slack for extension variables; checked by ensure_var */
  vval = calloc(maxvar + 1, 1);
  trail = malloc(sizeof(int) * (maxvar + 2));
  watches = calloc(2 * (maxvar + 1) + 2, sizeof(vec));
  mark = calloc(2 * (maxvar + 1) + 2, sizeof(int));
  int buf_cap = 1 << 16; int *buf = malloc(sizeof(int) * buf_cap); int bn = 0;
  long n_read = 0, n_taut = 0, n_sat = 0, n_stored = 0, n_units = 0, n_empty_orig = 0;
  int refuted = 0; long refuted_at = -2; /* -1 = by the formula alone */
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (!*p) break;
    if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
    char *e; long v = strtol(p, &e, 10);
    if (e == p) { fprintf(stderr, "parse error in formula near: %.20s\n", p); return 2; }
    p = e;
    if (v == 0) {
      n_read++;
      int m = normalise(buf, bn); bn = 0;
      if (m < 0) { n_taut++; continue; }
      if (m == 0) n_empty_orig++;
      if (m == 1) n_units++;
      if (!refuted && add_top(buf, m, &n_sat, &n_stored)) { refuted = 1; refuted_at = -1; }
    } else {
      if (v > nvars || v < -nvars) { fprintf(stderr, "formula literal %ld out of header range\n", v); return 2; }
      if (bn == buf_cap) { buf_cap *= 2; buf = realloc(buf, sizeof(int) * buf_cap); }
      buf[bn++] = (int)v;
    }
  }
  if (bn) { fprintf(stderr, "formula: unterminated clause\n"); return 2; }
  printf("c formula: header vars %d clauses %ld; read %ld; tautologies %ld; unit %ld; empty %ld; stored %ld; satisfied-at-top %ld; top-level trail %d\n",
         nvars, hdr_clauses, n_read, n_taut, n_units, n_empty_orig, n_stored, n_sat, trail_sz);
  if (n_read != hdr_clauses) printf("c WARNING: clause count differs from header\n");
  free(fb);
  if (refuted) { printf("c formula refuted by unit propagation alone\ns VERIFIED\n"); return 0; }

  long plen; char *pb = slurp(argv[2], &plen);
  p = pb;
  long n_lemma = 0, n_del = 0, n_ltaut = 0, n_lsat_top = 0, n_fail = 0, first_fail = -1, empty_line_at = -1;
  long n_lines_after = 0;
  int is_del = 0;
  long lemma_sat = 0, lemma_stored = 0;
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (!*p) break;
    if (*p == 'c') { while (*p && *p != '\n') p++; continue; }
    if (*p == 'd') { if (bn) { fprintf(stderr, "'d' inside clause\n"); return 2; } is_del = 1; p++; continue; }
    char *e; long v = strtol(p, &e, 10);
    if (e == p) { fprintf(stderr, "parse error in proof near: %.20s\n", p); return 2; }
    p = e;
    if (v != 0) {
      if (bn == buf_cap) { buf_cap *= 2; buf = realloc(buf, sizeof(int) * buf_cap); }
      buf[bn++] = (int)v;
      continue;
    }
    /* end of a proof line */
    if (is_del) { n_del++; is_del = 0; bn = 0; continue; }
    n_lemma++;
    if (refuted) { n_lines_after++; if (bn == 0 && empty_line_at < 0) empty_line_at = n_lemma; bn = 0; continue; }
    if (bn == 0 && empty_line_at < 0) empty_line_at = n_lemma;
    int m = normalise(buf, bn); bn = 0;
    if (m < 0) { n_ltaut++; continue; }
    int ok = rup(buf, m);
    if (!ok) {
      n_fail++;
      if (first_fail < 0) first_fail = n_lemma;
      if (n_fail <= 5) {
        printf("c FAIL lemma %ld:", n_lemma);
        for (int k = 0; k < m && k < 30; k++) printf(" %d", buf[k]);
        printf(" 0\n");
      }
      if (!keep_going) break;
      continue; /* with --keep-going a failed lemma is NOT added */
    }
    for (int k = 0; k < m; k++) if (value(buf[k]) == 1) { n_lsat_top++; break; }
    if (add_top(buf, m, &lemma_sat, &lemma_stored)) { refuted = 1; refuted_at = n_lemma; }
  }
  if (is_del || bn) printf("c WARNING: proof ends inside an unterminated line\n");
  double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
  printf("c proof: lemmas read %ld (processed up to refutation), deletions read+ignored %ld, tautological lemmas %ld, "
         "lemmas already satisfied at top %ld, stored %ld, failures %ld (first %ld), empty-clause line at lemma %ld, "
         "lemmas after refutation %ld, propagations %ld, %.1f s\n",
         n_lemma, n_del, n_ltaut, n_lsat_top, lemma_stored, n_fail, first_fail, empty_line_at, n_lines_after, props, secs);
  if (refuted && n_fail == 0) {
    printf("c top-level conflict reached after lemma %ld\ns VERIFIED\n", refuted_at);
    return 0;
  }
  if (n_fail) printf("s NOT VERIFIED (RUP failure)\n");
  else printf("s NOT VERIFIED (no top-level conflict reached)\n");
  return 1;
}
