/*
 * drup2lrat.c — Untrusted offline pure-DRUP -> backward-trimmed LRAT compiler
 * with live-interval clause deletion hints (`d <cids...> 0`).
 *
 * Strictly for proof GENERATION (never trusted by `verify_round6.py`).
 * Reads:
 *   argv[1]: base CNF file (plain DIMACS: `p cnf <nvars> <nclauses>`, 1-indexed clauses)
 *   argv[2]: DRUP proof file (`<lit...> 0` additions, `d <lit...> 0` deletions)
 *   argv[3]: output trimmed LRAT file (`<new_cid> <lit...> 0 <hint_cids...> 0` and `d <cids...> 0`)
 *   argv[4]: output used-base-IDs file (sorted 1-indexed base clause IDs used in trimmed proof)
 *   argv[5] (optional): "remap" to renumber surviving base clauses densely 1..M_used?
 *                       No — caller reads used_base_ids, or we keep original 1..M IDs and output
 *                       derived IDs M+1..M+K (and caller can map lemma IDs if desired, OR pass
 *                       `--keep-base <N_fixed>` so base clauses 1..N_fixed keep IDs 1..N_fixed
 *                       and used extra clauses > N_fixed are printed & compacted immediately!).
 *
 * Build: /usr/bin/clang -O3 -Wall -Wextra drup2lrat.c -o drup2lrat
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>

typedef struct {
    int32_t *lits;
    int32_t len;
    int32_t w0, w1;
    uint8_t active;
    uint8_t is_base;
    uint8_t needed;
    int32_t *hints;
    int32_t nhints;
    int32_t new_id;
    int32_t last_use;
    uint64_t hash;
    int32_t hnext;
} Clause;

typedef struct {
    int32_t *data;
    int32_t len, cap;
} IntVec;

static inline void iv_push(IntVec *v, int32_t x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int32_t *)realloc(v->data, (size_t)v->cap * sizeof(int32_t));
        if (!v->data) { fprintf(stderr, "OOM\n"); exit(2); }
    }
    v->data[v->len++] = x;
}

static int cmp_i32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a;
    int32_t y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static uint64_t hash_sorted_clause(const int32_t *lits, int32_t len) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)len;
    for (int32_t i = 0; i < len; i++) {
        uint64_t u = (uint64_t)(uint32_t)lits[i];
        h ^= u;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int32_t lit_idx(int32_t lit) {
    return (lit > 0) ? (2 * lit) : (2 * (-lit) + 1);
}

/* Global solver state */
static Clause *C = NULL;
static int32_t C_len = 0, C_cap = 0;

static IntVec *watches = NULL;
static int32_t max_var = 0;
static int32_t w_cap_vars = 0;

static int8_t *val = NULL;      /* 0 unassigned, +1 lit>0 true, -1 lit<0 true */
static int32_t *reason = NULL;  /* clause cid for assigned var, 0 if assumption */
static int32_t *trail = NULL;
static int32_t *stamp = NULL;
static int32_t cur_stamp = 1;

static IntVec base_units = {NULL, 0, 0};

/* Clause hash table for DRUP deletions */
#define HT_BITS 21
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
static int32_t *ht_head = NULL;

/* Arena for clause literals and hints to avoid millions of mallocs */
typedef struct ArenaBlock {
    int32_t *buf;
    size_t used, cap;
    struct ArenaBlock *next;
} ArenaBlock;

static ArenaBlock *arena_head = NULL;
static int32_t *arena_alloc(int32_t n) {
    if (n <= 0) return NULL;
    size_t need = (size_t)n;
    if (!arena_head || arena_head->used + need > arena_head->cap) {
        size_t cap = (need > (1 << 22)) ? need : (1 << 22);
        ArenaBlock *b = (ArenaBlock *)malloc(sizeof(ArenaBlock));
        b->buf = (int32_t *)malloc(cap * sizeof(int32_t));
        if (!b || !b->buf) { fprintf(stderr, "OOM arena\n"); exit(2); }
        b->used = 0; b->cap = cap; b->next = arena_head;
        arena_head = b;
    }
    int32_t *p = arena_head->buf + arena_head->used;
    arena_head->used += need;
    return p;
}

static void ensure_vars(int32_t v) {
    if (v <= w_cap_vars) return;
    int32_t ncap = w_cap_vars ? w_cap_vars : 1024;
    while (ncap < v) ncap *= 2;
    size_t old_w = (size_t)(2 * (w_cap_vars + 1));
    size_t new_w = (size_t)(2 * (ncap + 1));
    watches = (IntVec *)realloc(watches, new_w * sizeof(IntVec));
    memset(watches + old_w, 0, (new_w - old_w) * sizeof(IntVec));
    val = (int8_t *)realloc(val, (size_t)(ncap + 1));
    memset(val + w_cap_vars + 1, 0, (size_t)(ncap - w_cap_vars));
    reason = (int32_t *)realloc(reason, (size_t)(ncap + 1) * sizeof(int32_t));
    trail = (int32_t *)realloc(trail, (size_t)(ncap + 2) * sizeof(int32_t));
    stamp = (int32_t *)realloc(stamp, (size_t)(ncap + 1) * sizeof(int32_t));
    memset(stamp + w_cap_vars + 1, 0, (size_t)(ncap - w_cap_vars) * sizeof(int32_t));
    w_cap_vars = ncap;
}

static inline int lit_val(int32_t lit) {
    int32_t v = lit > 0 ? lit : -lit;
    int8_t s = val[v];
    return lit > 0 ? s : -s;
}

static int32_t add_clause_struct(const int32_t *sorted_lits, int32_t len, uint8_t is_base, int32_t *hints, int32_t nhints) {
    if (C_len == C_cap) {
        C_cap = C_cap ? C_cap * 2 : 65536;
        C = (Clause *)realloc(C, (size_t)C_cap * sizeof(Clause));
        if (!C) { fprintf(stderr, "OOM clauses\n"); exit(2); }
    }
    int32_t cid = C_len++;
    Clause *cl = &C[cid];
    cl->lits = arena_alloc(len);
    if (len > 0) memcpy(cl->lits, sorted_lits, (size_t)len * sizeof(int32_t));
    cl->len = len;
    cl->active = 1;
    cl->is_base = is_base;
    cl->needed = 0;
    cl->hints = hints;
    cl->nhints = nhints;
    cl->new_id = 0;
    cl->last_use = 0;
    cl->hash = hash_sorted_clause(sorted_lits, len);
    int32_t b = (int32_t)(cl->hash & HT_MASK);
    cl->hnext = ht_head[b];
    ht_head[b] = cid;

    if (len == 1) {
        cl->w0 = sorted_lits[0];
        cl->w1 = 0;
        iv_push(&base_units, cid);
    } else if (len >= 2) {
        cl->w0 = sorted_lits[0];
        cl->w1 = sorted_lits[1];
        iv_push(&watches[lit_idx(cl->w0)], cid);
        iv_push(&watches[lit_idx(cl->w1)], cid);
    } else {
        cl->w0 = cl->w1 = 0;
    }
    return cid;
}

static void delete_clause_by_lits(const int32_t *sorted_lits, int32_t len) {
    uint64_t h = hash_sorted_clause(sorted_lits, len);
    int32_t b = (int32_t)(h & HT_MASK);
    for (int32_t cid = ht_head[b]; cid != 0; cid = C[cid].hnext) {
        Clause *cl = &C[cid];
        if (!cl->active || cl->len != len || cl->hash != h) continue;
        if (len == 0 || memcmp(cl->lits, sorted_lits, (size_t)len * sizeof(int32_t)) == 0) {
            cl->active = 0;
            return;
        }
    }
}

/* Dedup, sort, check tautology. Returns -1 if tautology, else new len. */
static int32_t normalize_clause(int32_t *buf, int32_t len) {
    if (len <= 0) return 0;
    qsort(buf, (size_t)len, sizeof(int32_t), cmp_i32);
    int32_t w = 0;
    for (int32_t i = 0; i < len; i++) {
        if (w == 0 || buf[i] != buf[w - 1]) buf[w++] = buf[i];
    }
    /* Check tautology: sorted order has negatives ascending then positives ascending */
    int32_t lo = 0, hi = w - 1;
    while (lo < hi && buf[lo] < 0 && buf[hi] > 0) {
        int32_t a = -buf[lo], b = buf[hi];
        if (a == b) return -1;
        if (a > b) lo++; else hi--;
    }
    return w;
}

/* Verify RUP for `lits[0..len-1]` via 2WL BCP and extract minimal forward-ordered hints. */
static int32_t *tmp_hints = NULL;
static int32_t tmp_hints_cap = 0;

static int verify_rup(const int32_t *lits, int32_t len, int32_t **out_hints, int32_t *out_nhints) {
    int32_t tlen = 0, qhead = 0;
    int32_t conflict_cid = 0;

    /* Assign negations of clause literals */
    for (int32_t i = 0; i < len; i++) {
        int32_t nl = -lits[i];
        int32_t v = nl > 0 ? nl : -nl;
        int8_t s = nl > 0 ? 1 : -1;
        if (val[v] == 0) {
            val[v] = s;
            reason[v] = 0;
            trail[tlen++] = nl;
        } else if (val[v] != s) {
            /* Tautology (should have been filtered) */
            for (int32_t k = 0; k < tlen; k++) { int32_t tv = trail[k]; val[tv > 0 ? tv : -tv] = 0; }
            return -1;
        }
    }

    /* Enqueue active unit clauses (compacting deleted ones occasionally) */
    int32_t uw = 0;
    for (int32_t i = 0; i < base_units.len; i++) {
        int32_t cid = base_units.data[i];
        if (!C[cid].active) continue;
        base_units.data[uw++] = cid;
        int32_t ul = C[cid].lits[0];
        int32_t v = ul > 0 ? ul : -ul;
        int8_t s = ul > 0 ? 1 : -1;
        if (val[v] == 0) {
            val[v] = s;
            reason[v] = cid;
            trail[tlen++] = ul;
        } else if (val[v] != s) {
            conflict_cid = cid;
            /* Finish copying remaining units */
            for (int32_t j = i + 1; j < base_units.len; j++)
                if (C[base_units.data[j]].active) base_units.data[uw++] = base_units.data[j];
            break;
        }
    }
    base_units.len = uw;

    /* 2-watched-literal propagation */
    while (!conflict_cid && qhead < tlen) {
        int32_t p = trail[qhead++];
        int32_t fals = -p;
        IntVec *wl = &watches[lit_idx(fals)];
        int32_t j = 0;
        for (int32_t i = 0; i < wl->len; i++) {
            int32_t cid = wl->data[i];
            Clause *cl = &C[cid];
            if (!cl->active) continue;
            int32_t other = (cl->w0 == fals) ? cl->w1 : cl->w0;
            if (lit_val(other) == 1) {
                wl->data[j++] = cid;
                continue;
            }
            int32_t found = 0;
            int32_t clen = cl->len;
            const int32_t *clits = cl->lits;
            for (int32_t k = 0; k < clen; k++) {
                int32_t lk = clits[k];
                if (lk != cl->w0 && lk != cl->w1 && lit_val(lk) != -1) {
                    if (cl->w0 == fals) cl->w0 = lk; else cl->w1 = lk;
                    iv_push(&watches[lit_idx(lk)], cid);
                    found = 1;
                    break;
                }
            }
            if (found) continue;
            wl->data[j++] = cid;
            if (lit_val(other) == -1) {
                conflict_cid = cid;
                for (int32_t r = i + 1; r < wl->len; r++) wl->data[j++] = wl->data[r];
                break;
            } else {
                int32_t ov = other > 0 ? other : -other;
                val[ov] = other > 0 ? 1 : -1;
                reason[ov] = cid;
                trail[tlen++] = other;
            }
        }
        wl->len = j;
    }

    if (!conflict_cid) {
        for (int32_t k = 0; k < tlen; k++) { int32_t tv = trail[k]; val[tv > 0 ? tv : -tv] = 0; }
        return 0;
    }

    /* Backward trail marking for minimal antecedent hints */
    cur_stamp++;
    if (cur_stamp == 0x7fffffff) {
        memset(stamp, 0, (size_t)(w_cap_vars + 1) * sizeof(int32_t));
        cur_stamp = 1;
    }
    Clause *cc = &C[conflict_cid];
    for (int32_t i = 0; i < cc->len; i++) {
        int32_t lv = cc->lits[i]; if (lv < 0) lv = -lv;
        stamp[lv] = cur_stamp;
    }
    int32_t nh = 0;
    if (tmp_hints_cap < tlen + 2) {
        tmp_hints_cap = (tlen + 2) * 2;
        tmp_hints = (int32_t *)realloc(tmp_hints, (size_t)tmp_hints_cap * sizeof(int32_t));
    }
    tmp_hints[nh++] = conflict_cid;
    for (int32_t k = tlen - 1; k >= 0; k--) {
        int32_t p = trail[k];
        int32_t v = p > 0 ? p : -p;
        if (stamp[v] != cur_stamp) continue;
        int32_t rcid = reason[v];
        if (rcid == 0) continue;
        tmp_hints[nh++] = rcid;
        Clause *rc = &C[rcid];
        for (int32_t i = 0; i < rc->len; i++) {
            int32_t lv = rc->lits[i]; if (lv < 0) lv = -lv;
            stamp[lv] = cur_stamp;
        }
    }

    /* Undo trail */
    for (int32_t k = 0; k < tlen; k++) { int32_t tv = trail[k]; val[tv > 0 ? tv : -tv] = 0; }

    /* Reverse tmp_hints into forward unit-propagation order */
    int32_t *hbuf = arena_alloc(nh);
    for (int32_t i = 0; i < nh; i++) hbuf[i] = tmp_hints[nh - 1 - i];
    *out_hints = hbuf;
    *out_nhints = nh;
    return 1;
}

/* Fix subtle bug in watch loop above: we wrote cl->lits[0] = ... — replace with safe helper! */
int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <cnf> <drup> <out_lrat> <out_used_base> [n_fixed_base]\n", argv[0]);
        return 1;
    }
    const char *cnf_path = argv[1];
    const char *drup_path = argv[2];
    const char *out_lrat = argv[3];
    const char *out_used = argv[4];
    int32_t n_fixed = (argc >= 6) ? atoi(argv[5]) : -1;

    ht_head = (int32_t *)calloc(HT_SIZE, sizeof(int32_t));
    if (!ht_head) { fprintf(stderr, "OOM ht\n"); return 2; }

    /* Reserve cid 0 unused (1-indexed LRAT IDs) */
    C_cap = 65536;
    C = (Clause *)calloc((size_t)C_cap, sizeof(Clause));
    C_len = 1;
    ensure_vars(4096);

    IntVec lbuf = {NULL, 0, 0};

    /* 1. Read base CNF */
    FILE *fc = fopen(cnf_path, "r");
    if (!fc) { perror(cnf_path); return 2; }
    char line_ch;
    int32_t empty_cid = 0;
    int ch;
    while ((ch = fgetc(fc)) != EOF) {
        if (isspace(ch)) continue;
        if (ch == 'c' || ch == 'p') {
            while ((ch = fgetc(fc)) != EOF && ch != '\n') {}
            continue;
        }
        ungetc(ch, fc);
        int32_t lit;
        if (fscanf(fc, "%d", &lit) != 1) break;
        if (lit == 0) {
            int32_t nlen = normalize_clause(lbuf.data, lbuf.len);
            if (nlen < 0) {
                /* Keep base slot numbering exact even if tautology */
                int32_t cid = add_clause_struct(NULL, 0, 1, NULL, 0);
                C[cid].active = 0;
            } else {
                int32_t cid = add_clause_struct(lbuf.data, nlen, 1, NULL, 0);
                if (nlen == 0 && !empty_cid) empty_cid = cid;
            }
            lbuf.len = 0;
        } else {
            int32_t v = lit > 0 ? lit : -lit;
            if (v > max_var) { max_var = v; ensure_vars(v); }
            iv_push(&lbuf, lit);
        }
    }
    fclose(fc);
    int32_t M = C_len - 1;
    (void)line_ch;

    /* 2. Stream DRUP file */
    int32_t raw_adds = 0;
    if (!empty_cid) {
        FILE *fd = fopen(drup_path, "r");
        if (!fd) { perror(drup_path); return 2; }
        while ((ch = fgetc(fd)) != EOF) {
            if (isspace(ch)) continue;
            if (ch == 'c') {
                while ((ch = fgetc(fd)) != EOF && ch != '\n') {}
                continue;
            }
            int is_del = 0;
            if (ch == 'd') {
                is_del = 1;
            } else {
                ungetc(ch, fd);
            }
            lbuf.len = 0;
            int32_t lit;
            while (fscanf(fd, "%d", &lit) == 1 && lit != 0) {
                int32_t v = lit > 0 ? lit : -lit;
                if (v > max_var) { max_var = v; ensure_vars(v); }
                iv_push(&lbuf, lit);
            }
            int32_t nlen = normalize_clause(lbuf.data, lbuf.len);
            if (is_del) {
                if (nlen >= 0) delete_clause_by_lits(lbuf.data, nlen);
                continue;
            }
            if (nlen < 0) continue; /* skip tautology */
            raw_adds++;
            int32_t *hints = NULL;
            int32_t nhints = 0;
            int ok = verify_rup(lbuf.data, nlen, &hints, &nhints);
            if (ok != 1) {
                fprintf(stderr, "NOT_RUP at raw_add=%d len=%d\n", raw_adds, nlen);
                fclose(fd);
                return 3;
            }
            int32_t cid = add_clause_struct(lbuf.data, nlen, 0, hints, nhints);
            if (nlen == 0) {
                empty_cid = cid;
                break;
            }
        }
        fclose(fd);
    }

    if (!empty_cid) {
        /* Try deriving empty clause directly if DRUP omitted final 0 */
        int32_t *hints = NULL;
        int32_t nhints = 0;
        if (verify_rup(NULL, 0, &hints, &nhints) == 1) {
            empty_cid = add_clause_struct(NULL, 0, 0, hints, nhints);
        } else {
            fprintf(stderr, "NO_EMPTY_CLAUSE\n");
            return 4;
        }
    }

    /* 3. Whole-proof backward trim from empty_cid */
    C[empty_cid].needed = 1;
    for (int32_t cid = empty_cid; cid >= M + 1; cid--) {
        if (!C[cid].needed) continue;
        for (int32_t i = 0; i < C[cid].nhints; i++) {
            C[C[cid].hints[i]].needed = 1;
        }
    }

    /* 4. Assign new IDs:
     *    If n_fixed >= 0: base clauses 1..n_fixed keep IDs 1..n_fixed;
     *                     used extra clauses in (n_fixed+1)..M get packed densely n_fixed+1..M_eff;
     *    Else:            all base clauses 1..M keep IDs 1..M (M_eff = M).
     */
    FILE *fu = fopen(out_used, "w");
    if (!fu) { perror(out_used); return 2; }
    int32_t next_id = 1;
    if (n_fixed >= 0 && n_fixed <= M) {
        for (int32_t cid = 1; cid <= n_fixed; cid++) {
            C[cid].new_id = next_id++;
            if (C[cid].needed) fprintf(fu, "%d\n", cid);
        }
        for (int32_t cid = n_fixed + 1; cid <= M; cid++) {
            if (C[cid].needed) {
                C[cid].new_id = next_id++;
                fprintf(fu, "%d\n", cid);
            }
        }
    } else {
        for (int32_t cid = 1; cid <= M; cid++) {
            C[cid].new_id = next_id++;
            if (C[cid].needed) fprintf(fu, "%d\n", cid);
        }
    }
    fclose(fu);

    int32_t trimmed_adds = 0;
    int32_t step_idx = 0;
    for (int32_t cid = M + 1; cid <= empty_cid; cid++) {
        if (!C[cid].needed) continue;
        C[cid].new_id = next_id++;
        trimmed_adds++;
        step_idx++;
        for (int32_t i = 0; i < C[cid].nhints; i++) {
            int32_t h = C[cid].hints[i];
            if (h > M) C[h].last_use = step_idx;
        }
    }

    /* Bucket derived clauses by last_use for streaming deletion hints `d ... 0` */
    IntVec *del_at = (IntVec *)calloc((size_t)(trimmed_adds + 2), sizeof(IntVec));
    for (int32_t cid = M + 1; cid < empty_cid; cid++) {
        if (!C[cid].needed) continue;
        if (C[cid].last_use > 0 && C[cid].last_use < trimmed_adds) {
            iv_push(&del_at[C[cid].last_use], C[cid].new_id);
        }
    }

    /* 5. Emit trimmed LRAT with deletion lines */
    FILE *fo = fopen(out_lrat, "w");
    if (!fo) { perror(out_lrat); return 2; }
    static char outbuf[1 << 20];
    setvbuf(fo, outbuf, _IOFBF, sizeof(outbuf));

    if (empty_cid <= M) {
        /* Base clause itself was empty: emit 1 trivial derived empty clause referencing it */
        fprintf(fo, "%d 0 %d 0\n", next_id, C[empty_cid].new_id);
        trimmed_adds = 1;
    } else {
        int32_t s = 0;
        IntVec pending_dels = {NULL, 0, 0};
        for (int32_t cid = M + 1; cid <= empty_cid; cid++) {
            if (!C[cid].needed) continue;
            s++;
            Clause *cl = &C[cid];
            fprintf(fo, "%d", cl->new_id);
            for (int32_t i = 0; i < cl->len; i++) fprintf(fo, " %d", cl->lits[i]);
            fprintf(fo, " 0");
            for (int32_t i = 0; i < cl->nhints; i++) fprintf(fo, " %d", C[cl->hints[i]].new_id);
            fprintf(fo, " 0\n");

            for (int32_t i = 0; i < del_at[s].len; i++) {
                iv_push(&pending_dels, del_at[s].data[i]);
            }
            if (pending_dels.len >= 64) {
                fprintf(fo, "d");
                for (int32_t i = 0; i < pending_dels.len; i++) fprintf(fo, " %d", pending_dels.data[i]);
                fprintf(fo, " 0\n");
                pending_dels.len = 0;
            }
        }
        if (pending_dels.len > 0) {
            fprintf(fo, "d");
            for (int32_t i = 0; i < pending_dels.len; i++) fprintf(fo, " %d", pending_dels.data[i]);
            fprintf(fo, " 0\n");
        }
        free(pending_dels.data);
    }
    fclose(fo);

    printf("OK base=%d raw_adds=%d trimmed_adds=%d\n", M, raw_adds, trimmed_adds);
    return 0;
}
