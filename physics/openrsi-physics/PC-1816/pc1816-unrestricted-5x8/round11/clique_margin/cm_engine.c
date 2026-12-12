/*
 * cm_engine.c — Fast pair-margin & clique-margin descent engine for PC-1816
 * Round 11 Line 1 (round11/clique_margin/).
 *
 * Implements:
 *   1. Exact 9D conic Frobenius projection onto single-word viability cone K(w)
 *      and pair-incompatibility cone K_2(w, w') with certified primal-dual bounds
 *      [mu_lb, mu_ub].
 *   2. Exact analytical Danskin/Envelope gradients of nu(w; A, G) and
 *      mu(w, w'; A, G) wrt Alice ONBs A in U(3)^5 / O(3)^5 (polar whitening)
 *      and state marginal G = W W^dag / Tr(W W^dag) (fixed I_3/3 or free G).
 *   3. Exact bitset Tomita branch-and-bound max-clique omega(bar J) and exact
 *      binary-search bottleneck k-clique margin Phi_k(A, G) = max_{|S|=k} min_{e in S} mu_e.
 *   4. Stage 1: Diverse viable m=5 sampling from Haar-random U(3)^5 & O(3)^5 starts.
 *   5. Stage 2: Mandatory k=10 Unaided Cabello Rediscovery Gate (both Motzkin-Straus
 *      smooth clique descent + active-set Phi_10 cutting-plane L-BFGS, with viability barrier).
 *   6. Stage 3: k=9 (5x8 target) clique-margin descent from diverse viable starts,
 *      Stage-2 endpoints, and perturbed Cabello/Real/E57 starts (at I_3/3 and free G).
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#include <pthread.h>

#define M_SET 5
#define N_WORDS 243
#define SQRT2 1.41421356237309504880
#define INV_SQRT2 0.70710678118654752440

typedef struct { double re, im; } cpx;

static inline cpx c_mk(double r, double i) { cpx z = {r, i}; return z; }
static inline cpx c_add(cpx a, cpx b) { return c_mk(a.re + b.re, a.im + b.im); }
static inline cpx c_sub(cpx a, cpx b) { return c_mk(a.re - b.re, a.im - b.im); }
static inline cpx c_mul(cpx a, cpx b) { return c_mk(a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re); }
static inline cpx c_conj(cpx a) { return c_mk(a.re, -a.im); }
static inline cpx c_sc(cpx a, double s) { return c_mk(a.re*s, a.im*s); }
static inline double c_abs2(cpx a) { return a.re*a.re + a.im*a.im; }
static inline double c_abs(cpx a) { return sqrt(a.re*a.re + a.im*a.im); }

/* Deterministic xoshiro256** PRNG */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static double rng_norm(rng_t *r) {
    double u1 = rng_u01(r); if (u1 < 1e-15) u1 = 1e-15;
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * rng_u01(r));
}

/* ==================== 9D Hermitian Representation ====================
 * h[0]=H00, h[1]=H11, h[2]=H22,
 * h[3]=sqrt2*Re(H01), h[4]=sqrt2*Im(H01),
 * h[5]=sqrt2*Re(H02), h[6]=sqrt2*Im(H02),
 * h[7]=sqrt2*Re(H12), h[8]=sqrt2*Im(H12).
 * Exact Euclidean inner product: dot9(a,b) == Tr(A B). */
static inline double dot9(const double a[9], const double b[9]) {
    double s = 0.0;
    for (int i = 0; i < 9; i++) s += a[i] * b[i];
    return s;
}

static inline void vec_to_rank1_h9(const cpx v[3], double h[9]) {
    h[0] = c_abs2(v[0]);
    h[1] = c_abs2(v[1]);
    h[2] = c_abs2(v[2]);
    cpx v01 = c_mul(v[0], c_conj(v[1]));
    cpx v02 = c_mul(v[0], c_conj(v[2]));
    cpx v12 = c_mul(v[1], c_conj(v[2]));
    h[3] = SQRT2 * v01.re; h[4] = SQRT2 * v01.im;
    h[5] = SQRT2 * v02.re; h[6] = SQRT2 * v02.im;
    h[7] = SQRT2 * v12.re; h[8] = SQRT2 * v12.im;
}

static inline void h9_to_mat(const double h[9], cpx H[3][3]) {
    H[0][0] = c_mk(h[0], 0.0);
    H[1][1] = c_mk(h[1], 0.0);
    H[2][2] = c_mk(h[2], 0.0);
    H[0][1] = c_mk(h[3]*INV_SQRT2, h[4]*INV_SQRT2);  H[1][0] = c_conj(H[0][1]);
    H[0][2] = c_mk(h[5]*INV_SQRT2, h[6]*INV_SQRT2);  H[2][0] = c_conj(H[0][2]);
    H[1][2] = c_mk(h[7]*INV_SQRT2, h[8]*INV_SQRT2);  H[2][1] = c_conj(H[1][2]);
}

static inline void mat_to_h9(const cpx H[3][3], double h[9]) {
    h[0] = H[0][0].re; h[1] = H[1][1].re; h[2] = H[2][2].re;
    h[3] = SQRT2 * H[0][1].re; h[4] = SQRT2 * H[0][1].im;
    h[5] = SQRT2 * H[0][2].re; h[6] = SQRT2 * H[0][2].im;
    h[7] = SQRT2 * H[1][2].re; h[8] = SQRT2 * H[1][2].im;
}

/* 3x3 Hermitian Jacobi eigendecomposition */
static void herm3_eig(const cpx S_in[3][3], double lam[3], cpx Q[3][3]) {
    cpx H[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            H[i][j] = S_in[i][j];
            Q[i][j] = c_mk(i == j ? 1.0 : 0.0, 0.0);
        }
    for (int i = 0; i < 3; i++) {
        H[i][i].im = 0.0;
        for (int j = i + 1; j < 3; j++) {
            cpx avg = c_sc(c_add(H[i][j], c_conj(H[j][i])), 0.5);
            H[i][j] = avg; H[j][i] = c_conj(avg);
        }
    }
    const int pairs[3][2] = {{0,1},{0,2},{1,2}};
    for (int sw = 0; sw < 12; sw++) {
        double off = c_abs(H[0][1]) + c_abs(H[0][2]) + c_abs(H[1][2]);
        if (off < 1e-15) break;
        for (int idx = 0; idx < 3; idx++) {
            int p = pairs[idx][0], q = pairs[idx][1];
            double r = c_abs(H[p][q]);
            if (r < 1e-16) continue;
            cpx u = c_sc(H[p][q], 1.0 / r), uc = c_conj(u);
            double a = H[p][p].re, b = H[q][q].re;
            double tau = (b - a) / (2.0 * r);
            double t = (tau >= 0.0) ? (-1.0 / (tau + sqrt(1.0 + tau*tau)))
                                    : ( 1.0 / (-tau + sqrt(1.0 + tau*tau)));
            double c = 1.0 / sqrt(1.0 + t*t), s = t * c;
            H[p][p] = c_mk(a + t*r, 0.0);
            H[q][q] = c_mk(b - t*r, 0.0);
            H[p][q] = H[q][p] = c_mk(0.0, 0.0);
            int k = 3 - p - q;
            cpx hpk = H[p][k], hqk = H[q][k];
            cpx npk = c_add(c_sc(hpk, c), c_mul(c_sc(u, s), hqk));
            cpx nqk = c_add(c_mul(c_sc(uc, -s), hpk), c_sc(hqk, c));
            H[p][k] = npk; H[k][p] = c_conj(npk);
            H[q][k] = nqk; H[k][q] = c_conj(nqk);
            for (int i = 0; i < 3; i++) {
                cpx qp = Q[i][p], qq = Q[i][q];
                Q[i][p] = c_add(c_sc(qp, c), c_mul(c_sc(uc, s), qq));
                Q[i][q] = c_add(c_mul(c_sc(u, -s), qp), c_sc(qq, c));
            }
        }
    }
    for (int i = 0; i < 3; i++) lam[i] = H[i][i].re;
}

/* Polar whitening U(3): Z (3x3) -> U = (Z Z^dag)^{-1/2} Z */
typedef struct {
    cpx Z[3][3], U[3][3], Q[3][3], Sinv2[3][3];
    double s_eig[3];
} polar3_t;

static void polar3_fwd(const cpx Z[3][3], polar3_t *pc) {
    memcpy(pc->Z, Z, sizeof(pc->Z));
    cpx S[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int c = 0; c < 3; c++) sum = c_add(sum, c_mul(Z[i][c], c_conj(Z[j][c])));
            S[i][j] = sum;
        }
        S[i][i].re += 1e-18;
    }
    double lam[3];
    herm3_eig(S, lam, pc->Q);
    for (int i = 0; i < 3; i++) pc->s_eig[i] = sqrt(lam[i] > 1e-18 ? lam[i] : 1e-18);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_sc(c_mul(pc->Q[i][r], c_conj(pc->Q[j][r])), 1.0 / pc->s_eig[r]));
            pc->Sinv2[i][j] = sum;
        }
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < 3; c++) {
            cpx sum = c_mk(0,0);
            for (int j = 0; j < 3; j++) sum = c_add(sum, c_mul(pc->Sinv2[i][j], Z[j][c]));
            pc->U[i][c] = sum;
        }
}

static void polar3_bwd(const polar3_t *pc, const cpx G_U[3][3], cpx G_Z[3][3]) {
    cpx A[3][3], HA[3][3], tmp[3][3], tH[3][3], B[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int c = 0; c < 3; c++) sum = c_add(sum, c_mul(G_U[i][c], c_conj(pc->Z[j][c])));
            A[i][j] = sum;
        }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            HA[i][j] = c_sc(c_add(A[i][j], c_conj(A[j][i])), 0.5);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int r = 0; r < 3; r++) sum = c_add(sum, c_mul(HA[i][r], pc->Q[r][j]));
            tmp[i][j] = sum;
        }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int r = 0; r < 3; r++) sum = c_add(sum, c_mul(c_conj(pc->Q[r][i]), tmp[r][j]));
            double d = -1.0 / (pc->s_eig[i] * pc->s_eig[j] * (pc->s_eig[i] + pc->s_eig[j]));
            tH[i][j] = c_sc(sum, d);
        }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int r = 0; r < 3; r++) sum = c_add(sum, c_mul(pc->Q[i][r], tH[r][j]));
            tmp[i][j] = sum;
        }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx sum = c_mk(0,0);
            for (int r = 0; r < 3; r++) sum = c_add(sum, c_mul(tmp[i][r], c_conj(pc->Q[j][r])));
            B[i][j] = sum;
        }
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < 3; c++) {
            cpx s1 = c_mk(0,0), s2 = c_mk(0,0);
            for (int j = 0; j < 3; j++) {
                s1 = c_add(s1, c_mul(pc->Sinv2[i][j], G_U[j][c]));
                s2 = c_add(s2, c_mul(B[i][j], pc->Z[j][c]));
            }
            G_Z[i][c] = c_add(s1, c_sc(s2, 2.0));
        }
}

/* ==================== Plane Projection Helper ====================
 * Project 3x3 Hermitian M (in h9) onto PSD(span(up, uq)) = { B Y B^dag : Y >= 0 }.
 * Outputs 2x2 Hermitian Y >= 0 (y00, y11, y01) and 9-vector T = B Y B^dag.
 * Also returns min eigenvalue of B^dag M B if lam_min_out != NULL. */
typedef struct {
    double y00, y11;
    cpx y01;
} herm2_t;

static void restrict_2x2(const cpx H[3][3], const cpx up[3], const cpx uq[3], herm2_t *C) {
    cpx Hp[3], Hq[3];
    for (int i = 0; i < 3; i++) {
        cpx sp = c_mk(0,0), sq = c_mk(0,0);
        for (int j = 0; j < 3; j++) {
            sp = c_add(sp, c_mul(H[i][j], up[j]));
            sq = c_add(sq, c_mul(H[i][j], uq[j]));
        }
        Hp[i] = sp; Hq[i] = sq;
    }
    cpx c00 = c_mk(0,0), c11 = c_mk(0,0), c01 = c_mk(0,0);
    for (int i = 0; i < 3; i++) {
        c00 = c_add(c00, c_mul(c_conj(up[i]), Hp[i]));
        c11 = c_add(c11, c_mul(c_conj(uq[i]), Hq[i]));
        c01 = c_add(c01, c_mul(c_conj(up[i]), Hq[i]));
    }
    C->y00 = c00.re; C->y11 = c11.re; C->y01 = c01;
}

static double eig_min_2x2(const herm2_t *C) {
    double tr = C->y00 + C->y11;
    double diff = C->y00 - C->y11;
    double disc = sqrt(diff*diff + 4.0*c_abs2(C->y01));
    return 0.5 * (tr - disc);
}

static void proj_psd_2x2(const herm2_t *C, herm2_t *Y) {
    double tr = C->y00 + C->y11;
    double diff = C->y00 - C->y11;
    double r2 = c_abs2(C->y01);
    double disc = sqrt(diff*diff + 4.0*r2);
    double l1 = 0.5 * (tr + disc);
    double l2 = 0.5 * (tr - disc);
    if (l2 >= 0.0) { *Y = *C; return; }
    if (l1 <= 0.0 || disc < 1e-24) {
        Y->y00 = 0.0; Y->y11 = 0.0; Y->y01 = c_mk(0.0, 0.0);
        return;
    }
    double f = l1 / disc;
    Y->y00 = f * 0.5 * (disc + diff);
    Y->y11 = f * 0.5 * (disc - diff);
    Y->y01 = c_sc(C->y01, f);
}

static void lift_2x2_to_h9(const herm2_t *Y, const cpx up[3], const cpx uq[3], double h[9]) {
    cpx T[3][3];
    for (int i = 0; i < 3; i++) {
        cpx a = c_add(c_sc(up[i], Y->y00), c_mul(uq[i], c_conj(Y->y01)));
        cpx b = c_add(c_mul(up[i], Y->y01), c_sc(uq[i], Y->y11));
        for (int j = 0; j < 3; j++) {
            T[i][j] = c_add(c_mul(a, c_conj(up[j])), c_mul(b, c_conj(uq[j])));
        }
    }
    mat_to_h9(T, h);
}

/* ==================== Configuration State (5 ONBs + G) ==================== */
typedef struct {
    int is_real;      /* 0 = complex U(3)^5, 1 = real O(3)^5 */
    int free_G;       /* 0 = fixed G=I_3/3, 1 = free G = W W^dag / Tr(W W^dag) */
    int fix_a0;       /* 1 = fix A_0 = I_3 */
    int n_vars;
    int off_A[M_SET];
    int off_G;
} cfg_spec_t;

typedef struct {
    polar3_t pc[M_SET];
    cpx rays[15][3];     /* ray[3*x + a] = col a of U_x */
    cpx G_mat[3][3];
    double G_h9[9];
    cpx W_G[3][3];
    double W_tr;
    /* Precomputed cross lines for all 15x15 ray pairs (only for non-parallel pairs) */
    int line_valid[15][15]; /* 1 = cross line valid, 0 = parallel rays */
    cpx line_c[15][15][3];  /* unnormalized r x s */
    double line_n2[15][15]; /* ||r x s||^2 */
    double line_h9[15][15][9]; /* |ell><ell| where ell = conj(r x s)/||r x s|| */
} cfg_eval_t;

static uint8_t WORDS[N_WORDS][M_SET];
static int WORDS_INIT = 0;

static void init_words(void) {
    if (WORDS_INIT) return;
    for (int w = 0; w < N_WORDS; w++) {
        int tmp = w;
        for (int x = M_SET - 1; x >= 0; x--) {
            WORDS[w][x] = (uint8_t)(tmp % 3);
            tmp /= 3;
        }
    }
    WORDS_INIT = 1;
}

static void spec_init(cfg_spec_t *sp, int is_real, int free_G, int fix_a0) {
    init_words();
    sp->is_real = is_real; sp->free_G = free_G; sp->fix_a0 = fix_a0;
    int cdim = is_real ? 1 : 2;
    int off = 0;
    for (int x = 0; x < M_SET; x++) {
        sp->off_A[x] = off;
        off += 9 * cdim;
    }
    sp->off_G = off;
    if (free_G) off += 9 * cdim;
    sp->n_vars = off;
}

static void unpack_c3x3(const double *th, int off, int is_real, cpx Z[3][3]) {
    int k = off;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            if (is_real) Z[i][j] = c_mk(th[k++], 0.0);
            else { double r = th[k++], im = th[k++]; Z[i][j] = c_mk(r, im); }
        }
}

static void pack_c3x3(double *th, int off, int is_real, const cpx Z[3][3]) {
    int k = off;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            if (is_real) th[k++] = Z[i][j].re;
            else { th[k++] = Z[i][j].re; th[k++] = Z[i][j].im; }
        }
}

static inline void cross_c3(const cpx a[3], const cpx b[3], cpx out[3]) {
    out[0] = c_sub(c_mul(a[1], b[2]), c_mul(a[2], b[1]));
    out[1] = c_sub(c_mul(a[2], b[0]), c_mul(a[0], b[2]));
    out[2] = c_sub(c_mul(a[0], b[1]), c_mul(a[1], b[0]));
}

static void eval_cfg(const cfg_spec_t *sp, const double *th, cfg_eval_t *ce) {
    cpx Z[3][3];
    for (int x = 0; x < M_SET; x++) {
        if (x == 0 && sp->fix_a0) {
            memset(Z, 0, sizeof(Z));
            Z[0][0] = Z[1][1] = Z[2][2] = c_mk(1.0, 0.0);
        } else {
            unpack_c3x3(th, sp->off_A[x], sp->is_real, Z);
        }
        polar3_fwd(Z, &ce->pc[x]);
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < 3; i++)
                ce->rays[3*x + a][i] = ce->pc[x].U[i][a];
    }
    if (!sp->free_G) {
        memset(ce->G_mat, 0, sizeof(ce->G_mat));
        ce->G_mat[0][0] = ce->G_mat[1][1] = ce->G_mat[2][2] = c_mk(1.0/3.0, 0.0);
        ce->W_tr = 1.0;
    } else {
        unpack_c3x3(th, sp->off_G, sp->is_real, ce->W_G);
        double tr = 0.0;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) tr += c_abs2(ce->W_G[i][j]);
        if (tr < 1e-24) tr = 1e-24;
        ce->W_tr = tr;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                cpx s = c_mk(0,0);
                for (int k = 0; k < 3; k++) s = c_add(s, c_mul(ce->W_G[i][k], c_conj(ce->W_G[j][k])));
                ce->G_mat[i][j] = c_sc(s, 1.0 / tr);
            }
    }
    mat_to_h9(ce->G_mat, ce->G_h9);

    /* Precompute all 15x15 cross lines */
    for (int i = 0; i < 15; i++) {
        ce->line_valid[i][i] = 0;
        for (int j = i + 1; j < 15; j++) {
            cpx c[3];
            cross_c3(ce->rays[i], ce->rays[j], c);
            double n2 = c_abs2(c[0]) + c_abs2(c[1]) + c_abs2(c[2]);
            if (n2 > 1e-16) {
                ce->line_valid[i][j] = ce->line_valid[j][i] = 1;
                double invn = 1.0 / sqrt(n2);
                cpx ell[3];
                for (int r = 0; r < 3; r++) {
                    ce->line_c[i][j][r] = c[r];
                    ce->line_c[j][i][r] = c_sc(c[r], -1.0);
                    ell[r] = c_sc(c_conj(c[r]), invn);
                }
                ce->line_n2[i][j] = ce->line_n2[j][i] = n2;
                vec_to_rank1_h9(ell, ce->line_h9[i][j]);
                memcpy(ce->line_h9[j][i], ce->line_h9[i][j], sizeof(double)*9);
            } else {
                ce->line_valid[i][j] = ce->line_valid[j][i] = 0;
                ce->line_n2[i][j] = ce->line_n2[j][i] = 0.0;
            }
        }
    }
}

static void rewhiten_cfg(const cfg_spec_t *sp, double *th) {
    cfg_eval_t ce;
    eval_cfg(sp, th, &ce);
    for (int x = 0; x < M_SET; x++) {
        if (!(x == 0 && sp->fix_a0))
            pack_c3x3(th, sp->off_A[x], sp->is_real, ce.pc[x].U);
    }
    if (sp->free_G) {
        double sc = 1.0 / sqrt(ce.W_tr);
        cpx Wn[3][3];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Wn[i][j] = c_sc(ce.W_G[i][j], sc);
        pack_c3x3(th, sp->off_G, sp->is_real, Wn);
    }
}

/* ==================== Exact Conic Solvers ==================== */
/* 1. Single-word viability projection: nu(w; A, G) = dist_F(G, K(w)) */
typedef struct {
    double nu_ub, nu_lb;
    double R[9];       /* G - X* */
    herm2_t Y[M_SET];  /* optimal 2x2 PSD blocks in r_x^perp */
} word_proj_t;

static void solve_word_viab(const cfg_eval_t *ce, int w, int max_iter, word_proj_t *out) {
    const uint8_t *wf = WORDS[w];
    double T_h9[M_SET][9], Z_h9[M_SET][9], T_prev[M_SET][9];
    memset(T_h9, 0, sizeof(T_h9));
    memset(Z_h9, 0, sizeof(Z_h9));
    memset(out->Y, 0, sizeof(out->Y));

    /* Warm-start with 10 sweeps of exact step-1.0 cyclic Gauss-Seidel on the 5 planes */
    double R_gs[9]; memcpy(R_gs, ce->G_h9, sizeof(R_gs));
    for (int sw = 0; sw < 10; sw++) {
        for (int x = 0; x < M_SET; x++) {
            double cand[9];
            for (int k = 0; k < 9; k++) cand[k] = T_h9[x][k] + R_gs[k];
            cpx Cm[3][3]; h9_to_mat(cand, Cm);
            int a = wf[x];
            const cpx *up = ce->rays[3*x + (a+1)%3];
            const cpx *uq = ce->rays[3*x + (a+2)%3];
            herm2_t C, Y; restrict_2x2(Cm, up, uq, &C);
            proj_psd_2x2(&C, &Y);
            out->Y[x] = Y;
            double newT[9]; lift_2x2_to_h9(&Y, up, uq, newT);
            for (int k = 0; k < 9; k++) { R_gs[k] += T_h9[x][k] - newT[k]; T_h9[x][k] = newT[k]; }
        }
        if (dot9(R_gs, R_gs) < 1e-26) break;
    }
    memcpy(Z_h9, T_h9, sizeof(T_h9));
    double sumZ[9]; for (int k = 0; k < 9; k++) sumZ[k] = ce->G_h9[k] - R_gs[k];
    double step = 1.0 / (double)M_SET;
    double t_nes = 1.0;

    for (int it = 0; it < max_iter && dot9(R_gs, R_gs) >= 1e-26; it++) {
        double R[9];
        for (int k = 0; k < 9; k++) R[k] = ce->G_h9[k] - sumZ[k];

        /* Compute gradient step from extrapolated Z_h9 */
        memcpy(T_prev, T_h9, sizeof(T_h9));
        double sumT[9]; memset(sumT, 0, sizeof(sumT));
        double restart_dot = 0.0;

        for (int x = 0; x < M_SET; x++) {
            double cand[9];
            for (int k = 0; k < 9; k++) cand[k] = Z_h9[x][k] + step * R[k];
            cpx Cm[3][3]; h9_to_mat(cand, Cm);
            int a = wf[x];
            const cpx *up = ce->rays[3*x + (a+1)%3];
            const cpx *uq = ce->rays[3*x + (a+2)%3];
            herm2_t C, Y; restrict_2x2(Cm, up, uq, &C);
            proj_psd_2x2(&C, &Y);
            out->Y[x] = Y;
            lift_2x2_to_h9(&Y, up, uq, T_h9[x]);
            for (int k = 0; k < 9; k++) {
                sumT[k] += T_h9[x][k];
                restart_dot += (Z_h9[x][k] - T_h9[x][k]) * (T_h9[x][k] - T_prev[x][k]);
            }
        }

        /* Check certified primal-dual gap strictly on primal-feasible R_T = G - sumT */
        if (it % 15 == 14 || it == max_iter - 1) {
            double RT[9];
            for (int k = 0; k < 9; k++) RT[k] = ce->G_h9[k] - sumT[k];
            double r2t = dot9(RT, RT);
            if (r2t < 1e-26) break;
            cpx mRm[3][3];
            double mR[9]; for (int k = 0; k < 9; k++) mR[k] = -RT[k];
            h9_to_mat(mR, mRm);
            double smin = 1e300;
            for (int x = 0; x < M_SET; x++) {
                int a = wf[x];
                const cpx *up = ce->rays[3*x + (a+1)%3];
                const cpx *uq = ce->rays[3*x + (a+2)%3];
                herm2_t C; restrict_2x2(mRm, up, uq, &C);
                double lm = eig_min_2x2(&C);
                if (lm < smin) smin = lm;
            }
            double ub = sqrt(r2t);
            double H[9]; memcpy(H, mR, sizeof(H));
            if (smin < 0.0) { H[0] -= smin; H[1] -= smin; H[2] -= smin; }
            double hn = sqrt(dot9(H, H));
            double v = -dot9(H, ce->G_h9) / (hn + 1e-30);
            double lb = (v > 0.0) ? v : 0.0;
            if (ub - lb < 1e-11 || ub < 1e-12) break;
        }
        if (restart_dot > 0.0) {
            t_nes = 1.0;
            memcpy(Z_h9, T_h9, sizeof(T_h9));
            memcpy(sumZ, sumT, sizeof(sumT));
        } else {
            double t_new = 0.5 * (1.0 + sqrt(1.0 + 4.0 * t_nes * t_nes));
            double beta = (t_nes - 1.0) / t_new;
            t_nes = t_new;
            memset(sumZ, 0, sizeof(sumZ));
            for (int x = 0; x < M_SET; x++)
                for (int k = 0; k < 9; k++) {
                    Z_h9[x][k] = T_h9[x][k] + beta * (T_h9[x][k] - T_prev[x][k]);
                    sumZ[k] += Z_h9[x][k];
                }
        }
    }

    /* Final exact residual & certified lower bound */
    double sumT[9]; memset(sumT, 0, sizeof(sumT));
    for (int x = 0; x < M_SET; x++)
        for (int k = 0; k < 9; k++) sumT[k] += T_h9[x][k];
    for (int k = 0; k < 9; k++) out->R[k] = ce->G_h9[k] - sumT[k];
    out->nu_ub = sqrt(dot9(out->R, out->R));

    cpx mRm[3][3];
    double mR[9]; for (int k = 0; k < 9; k++) mR[k] = -out->R[k];
    h9_to_mat(mR, mRm);
    double smin = 1e300;
    for (int x = 0; x < M_SET; x++) {
        int a = wf[x];
        const cpx *up = ce->rays[3*x + (a+1)%3];
        const cpx *uq = ce->rays[3*x + (a+2)%3];
        herm2_t C; restrict_2x2(mRm, up, uq, &C);
        double lm = eig_min_2x2(&C);
        if (lm < smin) smin = lm;
    }
    {
        double H[9]; memcpy(H, mR, sizeof(H));
        if (smin < 0.0) { H[0] -= smin; H[1] -= smin; H[2] -= smin; }
        double hn = sqrt(dot9(H, H));
        double v = -dot9(H, ce->G_h9) / (hn + 1e-30);
        out->nu_lb = (v > 0.0) ? v : 0.0;
    }
}

/* 2. Pair-incompatibility projection: mu(w1, w2; A, G) = dist_F(G, K_2(w1, w2)) */
typedef struct {
    double mu_ub, mu_lb;
    double R[9];
    int n_planes;
    int pl_x[M_SET], pl_a[M_SET];
    herm2_t Y[M_SET];
    int n_lines;
    int ln_r1[25], ln_r2[25];
    double t_line[25];
} pair_proj_t;

static void solve_pair_margin(const cfg_eval_t *ce, int w1, int w2, int max_iter, pair_proj_t *out) {
    const uint8_t *f1 = WORDS[w1], *f2 = WORDS[w2];
    int n_pl = 0, n_ln = 0;
    int used_ray_pl[15]; memset(used_ray_pl, 0, sizeof(used_ray_pl));

    for (int x = 0; x < M_SET; x++) {
        int r1 = 3*x + f1[x];
        for (int y = 0; y < M_SET; y++) {
            int r2 = 3*y + f2[y];
            if (r1 == r2 || !ce->line_valid[r1][r2]) {
                if (!used_ray_pl[r1]) {
                    used_ray_pl[r1] = 1;
                    out->pl_x[n_pl] = x; out->pl_a[n_pl] = f1[x];
                    n_pl++;
                }
            } else {
                out->ln_r1[n_ln] = r1; out->ln_r2[n_ln] = r2;
                n_ln++;
            }
        }
    }
    out->n_planes = n_pl;
    out->n_lines = n_ln;

    /* Spectral norm L of Gram operator sum_j p_j p_j^T + n_pl * I_9 via 6 power iters */
    double P[25][9];
    for (int j = 0; j < n_ln; j++)
        memcpy(P[j], ce->line_h9[out->ln_r1[j]][out->ln_r2[j]], sizeof(double)*9);
    double v9[9] = {1,1,1,0.5,-0.3,0.4,0.2,-0.6,0.1};
    double L_lines = 0.0;
    if (n_ln > 0) {
        for (int pi = 0; pi < 6; pi++) {
            double nv = sqrt(dot9(v9, v9) + 1e-30);
            for (int k = 0; k < 9; k++) v9[k] /= nv;
            double w9[9] = {0};
            for (int j = 0; j < n_ln; j++) {
                double d = dot9(P[j], v9);
                for (int k = 0; k < 9; k++) w9[k] += d * P[j][k];
            }
            L_lines = sqrt(dot9(w9, w9));
            memcpy(v9, w9, sizeof(v9));
        }
        L_lines *= 1.05; /* safety factor */
    }
    double L = L_lines + (double)n_pl;
    if (L < 1.0) L = 1.0;
    double step = 1.0 / L;

    double t_cur[25], t_z[25], t_prev[25];
    memset(t_cur, 0, sizeof(double)*n_ln);
    memset(t_z, 0, sizeof(double)*n_ln);
    double T_h9[M_SET][9], Z_h9[M_SET][9], T_prev[M_SET][9];
    memset(T_h9, 0, sizeof(T_h9));
    memset(Z_h9, 0, sizeof(Z_h9));
    memset(out->Y, 0, sizeof(out->Y));

    /* Warm-start with 12 sweeps of exact step-1.0 cyclic Gauss-Seidel (||P[j]||=1!) */
    double R_gs[9]; memcpy(R_gs, ce->G_h9, sizeof(R_gs));
    for (int sw = 0; sw < 12; sw++) {
        for (int j = 0; j < n_ln; j++) {
            double d = dot9(P[j], R_gs);
            double nt = t_cur[j] + d;
            if (nt < 0.0) nt = 0.0;
            double delta = nt - t_cur[j];
            if (delta != 0.0) {
                t_cur[j] = nt;
                for (int k = 0; k < 9; k++) R_gs[k] -= delta * P[j][k];
            }
        }
        for (int s = 0; s < n_pl; s++) {
            double cand[9];
            for (int k = 0; k < 9; k++) cand[k] = T_h9[s][k] + R_gs[k];
            cpx Cm[3][3]; h9_to_mat(cand, Cm);
            int x = out->pl_x[s], a = out->pl_a[s];
            const cpx *up = ce->rays[3*x + (a+1)%3];
            const cpx *uq = ce->rays[3*x + (a+2)%3];
            herm2_t C, Y; restrict_2x2(Cm, up, uq, &C);
            proj_psd_2x2(&C, &Y);
            out->Y[s] = Y;
            double newT[9]; lift_2x2_to_h9(&Y, up, uq, newT);
            for (int k = 0; k < 9; k++) { R_gs[k] += T_h9[s][k] - newT[k]; T_h9[s][k] = newT[k]; }
        }
        if (dot9(R_gs, R_gs) < 1e-24) break;
    }
    memcpy(t_z, t_cur, sizeof(double)*n_ln);
    for (int s = 0; s < n_pl; s++) memcpy(Z_h9[s], T_h9[s], sizeof(double)*9);
    double sumZ[9]; for (int k = 0; k < 9; k++) sumZ[k] = ce->G_h9[k] - R_gs[k];
    double t_nes = 1.0;

    for (int it = 0; it < max_iter && dot9(R_gs, R_gs) >= 1e-24; it++) {
        double R[9];
        for (int k = 0; k < 9; k++) R[k] = ce->G_h9[k] - sumZ[k];

        double sumT[9] = {0};
        double restart_dot = 0.0;
        for (int j = 0; j < n_ln; j++) {
            t_prev[j] = t_cur[j];
            double nt = t_z[j] + step * dot9(P[j], R);
            if (nt < 0.0) nt = 0.0;
            t_cur[j] = nt;
            restart_dot += (t_z[j] - nt) * (nt - t_prev[j]);
            if (nt > 0.0) for (int k = 0; k < 9; k++) sumT[k] += nt * P[j][k];
        }
        for (int s = 0; s < n_pl; s++) {
            memcpy(T_prev[s], T_h9[s], sizeof(double)*9);
            double cand[9];
            for (int k = 0; k < 9; k++) cand[k] = Z_h9[s][k] + step * R[k];
            cpx Cm[3][3]; h9_to_mat(cand, Cm);
            int x = out->pl_x[s], a = out->pl_a[s];
            const cpx *up = ce->rays[3*x + (a+1)%3];
            const cpx *uq = ce->rays[3*x + (a+2)%3];
            herm2_t C, Y; restrict_2x2(Cm, up, uq, &C);
            proj_psd_2x2(&C, &Y);
            out->Y[s] = Y;
            lift_2x2_to_h9(&Y, up, uq, T_h9[s]);
            for (int k = 0; k < 9; k++) {
                sumT[k] += T_h9[s][k];
                restart_dot += (Z_h9[s][k] - T_h9[s][k]) * (T_h9[s][k] - T_prev[s][k]);
            }
        }

        /* Check certified primal-dual gap strictly on primal-feasible R_T = G - sumT */
        if (it % 25 == 24 || it == max_iter - 1) {
            double RT[9];
            for (int k = 0; k < 9; k++) RT[k] = ce->G_h9[k] - sumT[k];
            double r2t = dot9(RT, RT);
            if (r2t < 1e-24) break;
            double ub = sqrt(r2t);
            double smin = 1e300;
            for (int j = 0; j < n_ln; j++) {
                double val = -dot9(P[j], RT);
                if (val < smin) smin = val;
            }
            if (n_pl > 0) {
                double mR[9]; for (int k = 0; k < 9; k++) mR[k] = -RT[k];
                cpx mRm[3][3]; h9_to_mat(mR, mRm);
                for (int s = 0; s < n_pl; s++) {
                    int x = out->pl_x[s], a = out->pl_a[s];
                    herm2_t C; restrict_2x2(mRm, ce->rays[3*x+(a+1)%3], ce->rays[3*x+(a+2)%3], &C);
                    double lm = eig_min_2x2(&C);
                    if (lm < smin) smin = lm;
                }
            }
            double H[9]; for (int k = 0; k < 9; k++) H[k] = -RT[k];
            if (smin < 0.0) { H[0] -= smin; H[1] -= smin; H[2] -= smin; }
            double hn = sqrt(dot9(H, H));
            double val = -dot9(H, ce->G_h9) / (hn + 1e-30);
            double lb = (val > 0.0) ? val : 0.0;
            if (ub - lb < 1e-10 || ub < 1e-11) break;
        }
        if (restart_dot > 0.0) {
            t_nes = 1.0;
            memcpy(t_z, t_cur, sizeof(double)*n_ln);
            for (int s = 0; s < n_pl; s++) memcpy(Z_h9[s], T_h9[s], sizeof(double)*9);
            memcpy(sumZ, sumT, sizeof(sumT));
        } else {
            double t_new = 0.5 * (1.0 + sqrt(1.0 + 4.0 * t_nes * t_nes));
            double beta = (t_nes - 1.0) / t_new;
            t_nes = t_new;
            memset(sumZ, 0, sizeof(sumZ));
            for (int j = 0; j < n_ln; j++) {
                t_z[j] = t_cur[j] + beta * (t_cur[j] - t_prev[j]);
                if (t_z[j] != 0.0) for (int k = 0; k < 9; k++) sumZ[k] += t_z[j] * P[j][k];
            }
            for (int s = 0; s < n_pl; s++)
                for (int k = 0; k < 9; k++) {
                    Z_h9[s][k] = T_h9[s][k] + beta * (T_h9[s][k] - T_prev[s][k]);
                    sumZ[k] += Z_h9[s][k];
                }
        }
    }

    double sumT[9] = {0};
    for (int j = 0; j < n_ln; j++) {
        out->t_line[j] = t_cur[j];
        if (t_cur[j] > 0.0) for (int k = 0; k < 9; k++) sumT[k] += t_cur[j] * P[j][k];
    }
    for (int s = 0; s < n_pl; s++)
        for (int k = 0; k < 9; k++) sumT[k] += T_h9[s][k];
    for (int k = 0; k < 9; k++) out->R[k] = ce->G_h9[k] - sumT[k];
    out->mu_ub = sqrt(dot9(out->R, out->R));

    double smin = 1e300;
    for (int j = 0; j < n_ln; j++) {
        double val = -dot9(P[j], out->R);
        if (val < smin) smin = val;
    }
    if (n_pl > 0) {
        double mR[9]; for (int k = 0; k < 9; k++) mR[k] = -out->R[k];
        cpx mRm[3][3]; h9_to_mat(mR, mRm);
        for (int s = 0; s < n_pl; s++) {
            int x = out->pl_x[s], a = out->pl_a[s];
            herm2_t C; restrict_2x2(mRm, ce->rays[3*x+(a+1)%3], ce->rays[3*x+(a+2)%3], &C);
            double lm = eig_min_2x2(&C);
            if (lm < smin) smin = lm;
        }
    }
    {
        double H[9]; for (int k = 0; k < 9; k++) H[k] = -out->R[k];
        if (smin < 0.0) { H[0] -= smin; H[1] -= smin; H[2] -= smin; }
        double hn = sqrt(dot9(H, H));
        double val = -dot9(H, ce->G_h9) / (hn + 1e-30);
        out->mu_lb = (val > 0.0) ? val : 0.0;
    }
}

/* ==================== Exact Analytical Envelope Backprop ==================== */
static void add_plane_env_grad(const cpx H[3][3], const herm2_t *Y,
                               const cpx up[3], const cpx uq[3], double weight,
                               cpx g_up[3], cpx g_uq[3]) {
    cpx Hp[3], Hq[3];
    for (int i = 0; i < 3; i++) {
        cpx sp = c_mk(0,0), sq = c_mk(0,0);
        for (int j = 0; j < 3; j++) {
            sp = c_add(sp, c_mul(H[i][j], up[j]));
            sq = c_add(sq, c_mul(H[i][j], uq[j]));
        }
        Hp[i] = sp; Hq[i] = sq;
    }
    cpx c_y01 = c_conj(Y->y01);
    for (int i = 0; i < 3; i++) {
        cpx dp = c_add(c_sc(Hp[i], 2.0 * Y->y00), c_sc(c_mul(c_y01, Hq[i]), 2.0));
        cpx dq = c_add(c_sc(Hq[i], 2.0 * Y->y11), c_sc(c_mul(Y->y01, Hp[i]), 2.0));
        g_up[i] = c_add(g_up[i], c_sc(dp, weight));
        g_uq[i] = c_add(g_uq[i], c_sc(dq, weight));
    }
}

static void add_line_env_grad(const cpx H[3][3], const cfg_eval_t *ce,
                              int r1, int r2, double t_w,
                              cpx g_r1[3], cpx g_r2[3]) {
    /* H_T = conj(H) = H^T */
    cpx HTc[3];
    const cpx *c = ce->line_c[r1][r2];
    double n2 = ce->line_n2[r1][r2];
    cpx val_c = c_mk(0,0);
    for (int i = 0; i < 3; i++) {
        cpx s = c_mk(0,0);
        for (int j = 0; j < 3; j++) s = c_add(s, c_mul(c_conj(H[i][j]), c[j]));
        HTc[i] = s;
        val_c = c_add(val_c, c_mul(c_conj(c[i]), s));
    }
    double val = val_c.re / n2;
    cpx gc[3];
    double sc = 2.0 * t_w / n2;
    for (int i = 0; i < 3; i++)
        gc[i] = c_sc(c_sub(HTc[i], c_sc(c[i], val)), sc);

    cpx s_conj[3], r_conj[3], gr[3], gs[3];
    for (int i = 0; i < 3; i++) {
        r_conj[i] = c_conj(ce->rays[r1][i]);
        s_conj[i] = c_conj(ce->rays[r2][i]);
    }
    cross_c3(s_conj, gc, gr);
    cross_c3(gc, r_conj, gs);
    for (int i = 0; i < 3; i++) {
        g_r1[i] = c_add(g_r1[i], gr[i]);
        g_r2[i] = c_add(g_r2[i], gs[i]);
    }
}

/* Accumulate gradient of w_coeff * nu(w) into G_U[5][3][3] and G_G[3][3] */
static void acc_word_grad(const cfg_eval_t *ce, int w, const word_proj_t *wp,
                          double w_coeff, cpx G_U[M_SET][3][3], double G_Gh9[9]) {
    if (wp->nu_ub < 1e-15 || fabs(w_coeff) < 1e-30) return;
    double invn = 1.0 / wp->nu_ub;
    double Hh9[9];
    for (int k = 0; k < 9; k++) {
        Hh9[k] = -wp->R[k] * invn;
        G_Gh9[k] += w_coeff * wp->R[k] * invn;
    }
    cpx H[3][3]; h9_to_mat(Hh9, H);
    const uint8_t *wf = WORDS[w];
    for (int x = 0; x < M_SET; x++) {
        int a = wf[x], p = (a+1)%3, q = (a+2)%3;
        cpx gp[3] = {{0,0},{0,0},{0,0}}, gq[3] = {{0,0},{0,0},{0,0}};
        add_plane_env_grad(H, &wp->Y[x], ce->rays[3*x+p], ce->rays[3*x+q], w_coeff, gp, gq);
        for (int i = 0; i < 3; i++) {
            G_U[x][i][p] = c_add(G_U[x][i][p], gp[i]);
            G_U[x][i][q] = c_add(G_U[x][i][q], gq[i]);
        }
    }
}

/* Accumulate gradient of w_coeff * mu(w1, w2) into G_U[5][3][3] and G_Gh9[9] */
static void acc_pair_grad(const cfg_eval_t *ce, const pair_proj_t *pp,
                          double w_coeff, cpx G_U[M_SET][3][3], double G_Gh9[9]) {
    if (pp->mu_ub < 1e-15 || fabs(w_coeff) < 1e-30) return;
    double invn = 1.0 / pp->mu_ub;
    double Hh9[9];
    for (int k = 0; k < 9; k++) {
        Hh9[k] = -pp->R[k] * invn;
        G_Gh9[k] += w_coeff * pp->R[k] * invn;
    }
    cpx H[3][3]; h9_to_mat(Hh9, H);
    for (int s = 0; s < pp->n_planes; s++) {
        int x = pp->pl_x[s], a = pp->pl_a[s], p = (a+1)%3, q = (a+2)%3;
        cpx gp[3] = {{0,0},{0,0},{0,0}}, gq[3] = {{0,0},{0,0},{0,0}};
        add_plane_env_grad(H, &pp->Y[s], ce->rays[3*x+p], ce->rays[3*x+q], w_coeff, gp, gq);
        for (int i = 0; i < 3; i++) {
            G_U[x][i][p] = c_add(G_U[x][i][p], gp[i]);
            G_U[x][i][q] = c_add(G_U[x][i][q], gq[i]);
        }
    }
    for (int j = 0; j < pp->n_lines; j++) {
        if (pp->t_line[j] <= 1e-15) continue;
        int r1 = pp->ln_r1[j], r2 = pp->ln_r2[j];
        cpx g1[3] = {{0,0},{0,0},{0,0}}, g2[3] = {{0,0},{0,0},{0,0}};
        add_line_env_grad(H, ce, r1, r2, w_coeff * pp->t_line[j], g1, g2);
        int x1 = r1/3, a1 = r1%3, x2 = r2/3, a2 = r2%3;
        for (int i = 0; i < 3; i++) {
            G_U[x1][i][a1] = c_add(G_U[x1][i][a1], g1[i]);
            G_U[x2][i][a2] = c_add(G_U[x2][i][a2], g2[i]);
        }
    }
}

static void finish_cfg_grad(const cfg_spec_t *sp, const cfg_eval_t *ce,
                            const cpx G_U[M_SET][3][3], const double G_Gh9[9],
                            double *grad) {
    memset(grad, 0, sizeof(double)*sp->n_vars);
    for (int x = 0; x < M_SET; x++) {
        if (x == 0 && sp->fix_a0) continue;
        cpx G_Z[3][3];
        polar3_bwd(&ce->pc[x], G_U[x], G_Z);
        pack_c3x3(grad, sp->off_A[x], sp->is_real, G_Z);
    }
    if (sp->free_G) {
        cpx Gg[3][3]; h9_to_mat(G_Gh9, Gg);
        double tr_GgG = dot9(G_Gh9, ce->G_h9);
        cpx G_W[3][3];
        double sc = 2.0 / ce->W_tr;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                cpx s = c_mk(0,0);
                for (int k = 0; k < 3; k++) {
                    cpx M_ik = Gg[i][k];
                    if (i == k) M_ik.re -= tr_GgG;
                    s = c_add(s, c_mul(M_ik, ce->W_G[k][j]));
                }
                G_W[i][j] = c_sc(s, sc);
            }
        pack_c3x3(grad, sp->off_G, sp->is_real, G_W);
    }
}

/* ==================== Exact Bitset Max-Clique & Phi_k ==================== */
typedef struct { uint64_t b[4]; } bs243_t;

static inline void bs_zero(bs243_t *a) { a->b[0]=a->b[1]=a->b[2]=a->b[3]=0; }
static inline void bs_set(bs243_t *a, int i) { a->b[i>>6] |= (1ULL << (i&63)); }
static inline void bs_clr(bs243_t *a, int i) { a->b[i>>6] &= ~(1ULL << (i&63)); }
static inline int  bs_empty(const bs243_t *a) { return (a->b[0]|a->b[1]|a->b[2]|a->b[3]) == 0; }
static inline void bs_and(bs243_t *out, const bs243_t *a, const bs243_t *b) {
    for (int i = 0; i < 4; i++) out->b[i] = a->b[i] & b->b[i];
}
static inline int bs_first(const bs243_t *a) {
    for (int i = 0; i < 4; i++) if (a->b[i]) return (i<<6) + __builtin_ctzll(a->b[i]);
    return -1;
}

typedef struct {
    bs243_t adj[N_WORDS];
    int best_sz;
    int best_clq[N_WORDS];
    int cur_clq[N_WORDS];
    int target_k;   /* if > 0, stop as soon as clique of size >= target_k is found */
    int node_cap;
    int nodes;
} clq_ctx_t;

static void tomita_color_sort(const clq_ctx_t *ctx, const bs243_t *P, int verts[], int cols[], int *cnt_out) {
    bs243_t rem = *P;
    int c = 0, idx = 0;
    while (!bs_empty(&rem)) {
        c++;
        bs243_t Q = rem;
        while (!bs_empty(&Q)) {
            int v = bs_first(&Q);
            bs_clr(&Q, v);
            bs_clr(&rem, v);
            verts[idx] = v;
            cols[idx] = c;
            idx++;
            /* Q &= ~adj[v] */
            for (int i = 0; i < 4; i++) Q.b[i] &= ~ctx->adj[v].b[i];
        }
    }
    *cnt_out = idx;
}

static void tomita_dfs(clq_ctx_t *ctx, bs243_t P, int depth) {
    if (ctx->target_k > 0 && ctx->best_sz >= ctx->target_k) return;
    if (++ctx->nodes > ctx->node_cap) return;
    int verts[N_WORDS], cols[N_WORDS], cnt = 0;
    tomita_color_sort(ctx, &P, verts, cols, &cnt);
    for (int i = cnt - 1; i >= 0; i--) {
        if (depth + cols[i] <= ctx->best_sz) return;
        if (ctx->target_k > 0 && depth + cols[i] < ctx->target_k) return;
        int v = verts[i];
        ctx->cur_clq[depth] = v;
        bs243_t nP;
        bs_and(&nP, &P, &ctx->adj[v]);
        if (bs_empty(&nP)) {
            if (depth + 1 > ctx->best_sz) {
                ctx->best_sz = depth + 1;
                memcpy(ctx->best_clq, ctx->cur_clq, sizeof(int)*(depth + 1));
                if (ctx->target_k > 0 && ctx->best_sz >= ctx->target_k) return;
            }
        } else {
            tomita_dfs(ctx, nP, depth + 1);
            if (ctx->target_k > 0 && ctx->best_sz >= ctx->target_k) return;
        }
        bs_clr(&P, v);
    }
}

/* Compute exact omega(bar J) at threshold thr, returning clique vertices */
static int exact_max_clique(const double M[N_WORDS][N_WORDS], double thr,
                            int clq_out[N_WORDS], int target_k, int node_cap) {
    clq_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.target_k = target_k;
    ctx.node_cap = node_cap;
    bs243_t all; bs_zero(&all);
    for (int i = 0; i < N_WORDS; i++) {
        bs_zero(&ctx.adj[i]);
        bs_set(&all, i);
    }
    for (int i = 0; i < N_WORDS; i++)
        for (int j = i + 1; j < N_WORDS; j++)
            if (M[i][j] > thr) {
                bs_set(&ctx.adj[i], j);
                bs_set(&ctx.adj[j], i);
            }
    tomita_dfs(&ctx, all, 0);
    if (clq_out && ctx.best_sz > 0) memcpy(clq_out, ctx.best_clq, sizeof(int)*ctx.best_sz);
    return ctx.best_sz;
}

/* Exact binary search for Phi_k(A, G) = max_{|S|=k} min_{u<v in S} M[u][v] */
static double exact_phi_k(const double M[N_WORDS][N_WORDS], int k, int clq_out[N_WORDS]) {
    double lo = 0.0, hi = 0.0;
    for (int i = 0; i < N_WORDS; i++)
        for (int j = i + 1; j < N_WORDS; j++)
            if (M[i][j] > hi) hi = M[i][j];
    int tmp[N_WORDS];
    if (exact_max_clique(M, 1e-9, tmp, k, 200000) < k) {
        if (clq_out) memset(clq_out, 0, sizeof(int)*k);
        return 0.0;
    }
    if (clq_out) memcpy(clq_out, tmp, sizeof(int)*k);
    for (int it = 0; it < 28; it++) {
        double mid = 0.5 * (lo + hi);
        if (exact_max_clique(M, mid, tmp, k, 200000) >= k) {
            lo = mid;
            if (clq_out) memcpy(clq_out, tmp, sizeof(int)*k);
        } else {
            hi = mid;
        }
        if (hi - lo < 1e-8) break;
    }
    return lo;
}

/* Compute full 243x243 pair-margin matrix (using mu_lb for strict lower bound & mu_ub for exact) */
static void compute_full_pair_matrix(const cfg_eval_t *ce, int max_iter,
                                     double M_ub[N_WORDS][N_WORDS],
                                     double M_lb[N_WORDS][N_WORDS]) {
    for (int i = 0; i < N_WORDS; i++) {
        M_ub[i][i] = 0.0;
        if (M_lb) M_lb[i][i] = 0.0;
        for (int j = i + 1; j < N_WORDS; j++) {
            pair_proj_t pp;
            solve_pair_margin(ce, i, j, max_iter, &pp);
            M_ub[i][j] = M_ub[j][i] = pp.mu_ub;
            if (M_lb) M_lb[i][j] = M_lb[j][i] = pp.mu_lb;
        }
    }
}

/* Compute max/sum word viability across all 243 words */
static void eval_viability_all(const cfg_eval_t *ce, int max_iter,
                               double *nu_max_ub, double *nu_max_lb, double *nu_sq_sum) {
    double m_ub = 0.0, m_lb = 0.0, s2 = 0.0;
    for (int w = 0; w < N_WORDS; w++) {
        word_proj_t wp;
        solve_word_viab(ce, w, max_iter, &wp);
        if (wp.nu_ub > m_ub) m_ub = wp.nu_ub;
        if (wp.nu_lb > m_lb) m_lb = wp.nu_lb;
        s2 += wp.nu_ub * wp.nu_ub;
    }
    if (nu_max_ub) *nu_max_ub = m_ub;
    if (nu_max_lb) *nu_max_lb = m_lb;
    if (nu_sq_sum) *nu_sq_sum = s2;
}

/* Check Cabello-5 unitary equivalence via sorted 105-entry overlap spectrum:
 * Exact Cabello-5 spectrum: {0:15, 1/9:18, 1/3:36, 4/9:36}. */
static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static double cabello_overlap_dist(const cfg_eval_t *ce) {
    double ov[105];
    int idx = 0;
    for (int i = 0; i < 15; i++)
        for (int j = i + 1; j < 15; j++) {
            cpx d = c_mk(0,0);
            for (int r = 0; r < 3; r++) d = c_add(d, c_mul(c_conj(ce->rays[i][r]), ce->rays[j][r]));
            ov[idx++] = c_abs2(d);
        }
    qsort(ov, 105, sizeof(double), cmp_dbl);
    double ref[105];
    int k = 0;
    for (int i = 0; i < 15; i++) ref[k++] = 0.0;
    for (int i = 0; i < 18; i++) ref[k++] = 1.0 / 9.0;
    for (int i = 0; i < 36; i++) ref[k++] = 1.0 / 3.0;
    for (int i = 0; i < 36; i++) ref[k++] = 4.0 / 9.0;
    double max_err = 0.0;
    for (int i = 0; i < 105; i++) {
        double e = fabs(ov[i] - ref[i]);
        if (e > max_err) max_err = e;
    }
    return max_err;
}

/* ==================== Exact Control Loaders ==================== */
static void load_cabello5(const cfg_spec_t *sp, double *th) {
    memset(th, 0, sizeof(double)*sp->n_vars);
    double s3 = 1.0 / sqrt(3.0);
    cpx om = c_mk(-0.5, 0.5*sqrt(3.0)), om2 = c_mk(-0.5, -0.5*sqrt(3.0));
    cpx F[3][3] = {
        {c_mk(s3,0), c_mk(s3,0), c_mk(s3,0)},
        {c_mk(s3,0), c_sc(om,s3), c_sc(om2,s3)},
        {c_mk(s3,0), c_sc(om2,s3), c_sc(om,s3)}
    };
    const double sgn[4][3] = {{1,1,1},{-1,1,1},{1,-1,1},{1,1,-1}};
    cpx Z[3][3]; memset(Z, 0, sizeof(Z));
    Z[0][0] = Z[1][1] = Z[2][2] = c_mk(1,0);
    pack_c3x3(th, sp->off_A[0], sp->is_real, Z);
    for (int s = 0; s < 4; s++) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Z[i][j] = c_sc(F[i][j], sgn[s][i]);
        pack_c3x3(th, sp->off_A[1+s], sp->is_real, Z);
    }
    if (sp->free_G) {
        memset(Z, 0, sizeof(Z)); Z[0][0]=Z[1][1]=Z[2][2]=c_mk(s3,0);
        pack_c3x3(th, sp->off_G, sp->is_real, Z);
    }
}

static void load_real5(const cfg_spec_t *sp, double *th) {
    memset(th, 0, sizeof(double)*sp->n_vars);
    const double H0[3][3] = {
        {1.0/3.0, 2.0/3.0, 2.0/3.0},
        {2.0/3.0, 1.0/3.0, -2.0/3.0},
        {2.0/3.0, -2.0/3.0, 1.0/3.0}
    };
    const double sgn[4][3] = {{1,1,1},{-1,1,1},{1,-1,1},{1,1,-1}};
    cpx Z[3][3]; memset(Z, 0, sizeof(Z));
    Z[0][0] = Z[1][1] = Z[2][2] = c_mk(1,0);
    pack_c3x3(th, sp->off_A[0], sp->is_real, Z);
    for (int s = 0; s < 4; s++) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Z[i][j] = c_mk(H0[i][j] * sgn[s][i], 0.0);
        pack_c3x3(th, sp->off_A[1+s], sp->is_real, Z);
    }
    if (sp->free_G) {
        double s3 = 1.0 / sqrt(3.0);
        memset(Z, 0, sizeof(Z)); Z[0][0]=Z[1][1]=Z[2][2]=c_mk(s3,0);
        pack_c3x3(th, sp->off_G, sp->is_real, Z);
    }
}

/* E57 [0, 10, 11, 16, 21] (exact omega = 15 control from round10/nonmax_dev56):
 * B0 = I_3,
 * Four Fourier bases from E57: F_3 with diagonal phase shifts:
 * Recall E57 has 12 Fourier bases: B_F(s, b) = diag(1, s, z^b) F_3 where s in {1,-1}, b in {0..5}.
 * Let's build the exact E57 [0, 10, 11, 16, 21] = I_3 + 4 Fourier bases directly!
 * Specifically: diag(1, 1, 1)F, diag(1, 1, w)F, diag(1, 1, -1)F, diag(1, -1, -w^2)F?
 * Even simpler: build canonical E57 [0,10,11,16,21] from {0, +-1, +-w, +-w^2}! */
static void load_e57_omega15(const cfg_spec_t *sp, double *th) {
    memset(th, 0, sizeof(double)*sp->n_vars);
    double s3 = 1.0 / sqrt(3.0);
    cpx z6[6];
    for (int k = 0; k < 6; k++) {
        double ang = k * 3.14159265358979323846 / 3.0;
        z6[k] = c_mk(cos(ang), sin(ang));
    }
    /* Exact E57 [0, 10, 11, 16, 21]: I_3 + diag(1, zeta^a, zeta^b) F_3 for (a,b) in {(0,0),(0,1),(1,0),(1,5)} */
    const int ph[4][2] = {{0,0}, {0,1}, {1,0}, {1,5}};
    cpx Z[3][3]; memset(Z, 0, sizeof(Z));
    Z[0][0] = Z[1][1] = Z[2][2] = c_mk(1,0);
    pack_c3x3(th, sp->off_A[0], sp->is_real, Z);
    for (int b = 0; b < 4; b++) {
        for (int k = 0; k < 3; k++) {
            Z[0][k] = c_mk(s3, 0.0);
            Z[1][k] = c_sc(z6[(ph[b][0] + 2*k)%6], s3);
            Z[2][k] = c_sc(z6[(ph[b][1] + 4*k)%6], s3);
        }
        pack_c3x3(th, sp->off_A[1+b], sp->is_real, Z);
    }
    if (sp->free_G) {
        memset(Z, 0, sizeof(Z)); Z[0][0]=Z[1][1]=Z[2][2]=c_mk(s3,0);
        pack_c3x3(th, sp->off_G, sp->is_real, Z);
    }
}

/* ==================== Generic L-BFGS Driver ==================== */
typedef double (*fg_cb_t)(const double *x, double *g, void *ctx);

static double run_lbfgs_cb(int n, double *x, fg_cb_t cb, void *ctx,
                           const cfg_spec_t *sp, int max_iter, double gtol, int hist_m) {
    if (hist_m > 20) hist_m = 20;
    double g[128], g_new[128], x_new[128], dir[128];
    double s_hist[20][128], y_hist[20][128], rho[20], alpha[20];
    int h_cnt = 0, h_head = 0;

    double f = cb(x, g, ctx);
    for (int it = 0; it < max_iter; it++) {
        double gn = 0.0;
        for (int i = 0; i < n; i++) gn += g[i]*g[i];
        gn = sqrt(gn);
        if (gn < gtol || f < 1e-22) break;

        for (int i = 0; i < n; i++) dir[i] = g[i];
        for (int k = h_cnt - 1; k >= 0; k--) {
            int idx = (h_head - 1 - (h_cnt - 1 - k) + hist_m * 10) % hist_m;
            double d = 0.0; for (int i = 0; i < n; i++) d += s_hist[idx][i] * dir[i];
            alpha[k] = rho[idx] * d;
            for (int i = 0; i < n; i++) dir[i] -= alpha[k] * y_hist[idx][i];
        }
        double gamma = 1.0;
        if (h_cnt > 0) {
            int last = (h_head - 1 + hist_m) % hist_m;
            double sy = 0.0, yy = 0.0;
            for (int i = 0; i < n; i++) {
                sy += s_hist[last][i] * y_hist[last][i];
                yy += y_hist[last][i] * y_hist[last][i];
            }
            if (yy > 1e-28 && sy > 0.0) gamma = sy / yy;
        } else if (gn > 1.0) gamma = 1.0 / gn;
        for (int i = 0; i < n; i++) dir[i] *= gamma;
        for (int k = 0; k < h_cnt; k++) {
            int idx = (h_head - 1 - (h_cnt - 1 - k) + hist_m * 10) % hist_m;
            double d = 0.0; for (int i = 0; i < n; i++) d += y_hist[idx][i] * dir[i];
            double beta = rho[idx] * d;
            for (int i = 0; i < n; i++) dir[i] += s_hist[idx][i] * (alpha[k] - beta);
        }
        double dg = 0.0;
        for (int i = 0; i < n; i++) { dir[i] = -dir[i]; dg += dir[i] * g[i]; }
        if (dg >= 0.0) {
            h_cnt = 0;
            double sc = (gn > 1.0) ? (1.0 / gn) : 1.0;
            dg = 0.0;
            for (int i = 0; i < n; i++) { dir[i] = -sc * g[i]; dg += dir[i] * g[i]; }
        }
        double dn = 0.0; for (int i = 0; i < n; i++) dn += dir[i]*dir[i]; dn = sqrt(dn);
        double step = (dn > 1.0) ? (1.0 / dn) : 1.0;

        double f_new = f;
        int ok = 0;
        for (int ls = 0; ls < 20; ls++) {
            for (int i = 0; i < n; i++) x_new[i] = x[i] + step * dir[i];
            f_new = cb(x_new, g_new, ctx);
            if (isfinite(f_new) && f_new <= f + 1e-4 * step * dg) { ok = 1; break; }
            step *= 0.5;
        }
        if (!ok) {
            if (h_cnt > 0) { h_cnt = 0; continue; }
            break;
        }
        double sy = 0.0;
        for (int i = 0; i < n; i++) {
            double si = x_new[i] - x[i], yi = g_new[i] - g[i];
            s_hist[h_head][i] = si; y_hist[h_head][i] = yi;
            sy += si * yi;
        }
        if (sy > 1e-24) {
            rho[h_head] = 1.0 / sy;
            h_head = (h_head + 1) % hist_m;
            if (h_cnt < hist_m) h_cnt++;
        }
        memcpy(x, x_new, sizeof(double)*n);
        memcpy(g, g_new, sizeof(double)*n);
        double df = f - f_new;
        f = f_new;
        if ((it + 1) % 30 == 0 && sp) {
            rewhiten_cfg(sp, x);
            f = cb(x, g, ctx);
            h_cnt = 0;
        }
        if (df >= 0.0 && df < 1e-14 * (1.0 + fabs(f)) && it > 15 && h_cnt > 3) break;
    }
    if (sp) rewhiten_cfg(sp, x);
    return f;
}

/* ==================== Objective Callbacks ==================== */
/* 1. Pure Viability Projection Objective: V(A, G) = sum_{w=0}^{242} nu(w; A, G)^2 */
typedef struct {
    const cfg_spec_t *sp;
    int inner_iter;
} viab_ctx_t;

static double cb_viab(const double *th, double *grad, void *vctx) {
    const viab_ctx_t *vc = (const viab_ctx_t *)vctx;
    cfg_eval_t ce;
    eval_cfg(vc->sp, th, &ce);
    cpx G_U[M_SET][3][3]; double G_Gh9[9] = {0};
    if (grad) memset(G_U, 0, sizeof(G_U));
    double loss = 0.0;
    for (int w = 0; w < N_WORDS; w++) {
        word_proj_t wp;
        solve_word_viab(&ce, w, vc->inner_iter, &wp);
        if (wp.nu_ub > 1e-14) {
            loss += wp.nu_ub * wp.nu_ub;
            if (grad) acc_word_grad(&ce, w, &wp, 2.0 * wp.nu_ub, G_U, G_Gh9);
        }
    }
    if (grad) finish_cfg_grad(vc->sp, &ce, G_U, G_Gh9, grad);
    return loss;
}

/* 2. Active-Set Clique-Margin Objective:
 *    F_k(A, G) = LSE_beta({ smin_alpha({ mu(u,v) : u<v in S_c }) }_{c=1}^C)
 *                + lambda_viab * sum_w nu(w)^2 */
#define MAX_CLQ_POOL 96
#define MAX_CLQ_K 20

typedef struct {
    const cfg_spec_t *sp;
    int k;
    int n_clq;
    int clqs[MAX_CLQ_POOL][MAX_CLQ_K];
    /* Deduplicated active edge list across all cliques in pool */
    int n_edges;
    int e_u[4096], e_v[4096];
    int clq_eidx[MAX_CLQ_POOL][MAX_CLQ_K * (MAX_CLQ_K - 1) / 2];
    int n_ce; /* k*(k-1)/2 */
    double alpha;      /* inner softmin sharpness */
    double beta;       /* outer softmax sharpness */
    double lam_viab;   /* viability penalty weight */
    int pair_iter;
    int viab_iter;
} clq_obj_ctx_t;

static void build_clq_edge_index(clq_obj_ctx_t *cc) {
    cc->n_edges = 0;
    cc->n_ce = cc->k * (cc->k - 1) / 2;
    static int emap_init = 0;
    (void)emap_init;
    int emap[N_WORDS][N_WORDS];
    memset(emap, -1, sizeof(emap));
    for (int c = 0; c < cc->n_clq; c++) {
        int pos = 0;
        for (int i = 0; i < cc->k; i++) {
            for (int j = i + 1; j < cc->k; j++) {
                int u = cc->clqs[c][i], v = cc->clqs[c][j];
                if (u > v) { int t = u; u = v; v = t; }
                int eid = emap[u][v];
                if (eid < 0) {
                    eid = cc->n_edges++;
                    emap[u][v] = eid;
                    cc->e_u[eid] = u;
                    cc->e_v[eid] = v;
                }
                cc->clq_eidx[c][pos++] = eid;
            }
        }
    }
}

static double cb_clique_margin(const double *th, double *grad, void *vctx) {
    const clq_obj_ctx_t *cc = (const clq_obj_ctx_t *)vctx;
    cfg_eval_t ce;
    eval_cfg(cc->sp, th, &ce);
    cpx G_U[M_SET][3][3]; double G_Gh9[9] = {0};
    if (grad) memset(G_U, 0, sizeof(G_U));

    pair_proj_t *pps = (pair_proj_t *)malloc(sizeof(pair_proj_t) * (size_t)(cc->n_edges + 1));
    double *mu = (double *)malloc(sizeof(double) * (size_t)(cc->n_edges + 1));
    double *g_e = (double *)calloc((size_t)(cc->n_edges + 1), sizeof(double));

    for (int e = 0; e < cc->n_edges; e++) {
        solve_pair_margin(&ce, cc->e_u[e], cc->e_v[e], cc->pair_iter, &pps[e]);
        mu[e] = pps[e].mu_ub;
    }

    /* Forward: softmin over edges in each clique, softmax over cliques */
    double smin_c[MAX_CLQ_POOL];
    double smax_val = -1e300;
    for (int c = 0; c < cc->n_clq; c++) {
        double mmin = 1e300;
        for (int p = 0; p < cc->n_ce; p++) {
            double v = mu[cc->clq_eidx[c][p]];
            if (v < mmin) mmin = v;
        }
        double se = 0.0;
        for (int p = 0; p < cc->n_ce; p++) {
            double v = mu[cc->clq_eidx[c][p]];
            se += exp(-cc->alpha * (v - mmin));
        }
        smin_c[c] = mmin - log(se / (double)cc->n_ce) / cc->alpha;
        if (smin_c[c] > smax_val) smax_val = smin_c[c];
    }
    double tot_e = 0.0, wc[MAX_CLQ_POOL];
    for (int c = 0; c < cc->n_clq; c++) {
        wc[c] = exp(cc->beta * (smin_c[c] - smax_val));
        tot_e += wc[c];
    }
    double L_clq = smax_val + log(tot_e / (double)cc->n_clq) / cc->beta;

    if (grad) {
        for (int c = 0; c < cc->n_clq; c++) {
            double gc = wc[c] / tot_e;
            double mmin = 1e300;
            for (int p = 0; p < cc->n_ce; p++) {
                double v = mu[cc->clq_eidx[c][p]];
                if (v < mmin) mmin = v;
            }
            double se = 0.0, ep[200];
            for (int p = 0; p < cc->n_ce; p++) {
                ep[p] = exp(-cc->alpha * (mu[cc->clq_eidx[c][p]] - mmin));
                se += ep[p];
            }
            for (int p = 0; p < cc->n_ce; p++)
                g_e[cc->clq_eidx[c][p]] += gc * (ep[p] / se);
        }
        for (int e = 0; e < cc->n_edges; e++)
            if (g_e[e] > 1e-15) acc_pair_grad(&ce, &pps[e], g_e[e], G_U, G_Gh9);
    }

    /* Viability penalty: lam_viab * sum_w nu(w)^2 */
    double L_viab = 0.0;
    for (int w = 0; w < N_WORDS; w++) {
        word_proj_t wp;
        solve_word_viab(&ce, w, cc->viab_iter, &wp);
        if (wp.nu_ub > 1e-14) {
            L_viab += wp.nu_ub * wp.nu_ub;
            if (grad) acc_word_grad(&ce, w, &wp, 2.0 * cc->lam_viab * wp.nu_ub, G_U, G_Gh9);
        }
    }

    if (grad) finish_cfg_grad(cc->sp, &ce, G_U, G_Gh9, grad);
    free(pps); free(mu); free(g_e);
    return L_clq + cc->lam_viab * L_viab;
}

/* 3. Smooth Motzkin-Straus Objective (at fixed adversarial simplex weights q):
 *    L_MS(A, G; q) = sum_{u<v, q_u q_v > 1e-10} 2 q_u q_v tanh(mu(u,v) / sigma) + lam_viab * sum_w nu(w)^2 */
typedef struct {
    const cfg_spec_t *sp;
    int n_edges;
    int e_u[4096], e_v[4096];
    double e_w[4096]; /* 2 * q_u * q_v */
    double sigma;
    double lam_viab;
    int pair_iter, viab_iter;
} ms_obj_ctx_t;

static double cb_motzkin(const double *th, double *grad, void *vctx) {
    const ms_obj_ctx_t *mc = (const ms_obj_ctx_t *)vctx;
    cfg_eval_t ce;
    eval_cfg(mc->sp, th, &ce);
    cpx G_U[M_SET][3][3]; double G_Gh9[9] = {0};
    if (grad) memset(G_U, 0, sizeof(G_U));

    double L_ms = 0.0;
    for (int e = 0; e < mc->n_edges; e++) {
        pair_proj_t pp;
        solve_pair_margin(&ce, mc->e_u[e], mc->e_v[e], mc->pair_iter, &pp);
        double thv = tanh(pp.mu_ub / mc->sigma);
        L_ms += mc->e_w[e] * thv;
        if (grad) {
            double dth = (1.0 - thv * thv) / mc->sigma;
            acc_pair_grad(&ce, &pp, mc->e_w[e] * dth, G_U, G_Gh9);
        }
    }
    double L_viab = 0.0;
    for (int w = 0; w < N_WORDS; w++) {
        word_proj_t wp;
        solve_word_viab(&ce, w, mc->viab_iter, &wp);
        if (wp.nu_ub > 1e-14) {
            L_viab += wp.nu_ub * wp.nu_ub;
            if (grad) acc_word_grad(&ce, w, &wp, 2.0 * mc->lam_viab * wp.nu_ub, G_U, G_Gh9);
        }
    }
    if (grad) finish_cfg_grad(mc->sp, &ce, G_U, G_Gh9, grad);
    return L_ms + mc->lam_viab * L_viab;
}

/* Harvest a diverse pool of top k-cliques from M[243][243] for active-set cutting-plane descent */
static int harvest_top_cliques(const double M[N_WORDS][N_WORDS], int k,
                               int pool[MAX_CLQ_POOL][MAX_CLQ_K], int max_pool, rng_t *rng) {
    int n_found = 0;
    int clq[N_WORDS];
    double phi = exact_phi_k(M, k, clq);
    if (phi <= 1e-9) return 0;
    memcpy(pool[n_found++], clq, sizeof(int)*k);

    /* Perturb edge weights slightly / drop random bottleneck edge to harvest distinct competing k-cliques */
    double Mw[N_WORDS][N_WORDS];
    for (int tries = 0; tries < 80 && n_found < max_pool; tries++) {
        memcpy(Mw, M, sizeof(Mw));
        double thr = phi * (0.55 + 0.40 * rng_u01(rng));
        /* Penalize edges already heavily used in pool so we discover fresh competing k-cliques */
        if (tries > 0) {
            for (int c = 0; c < n_found; c++) {
                int i1 = (int)(rng_u64(rng) % (uint64_t)k);
                int i2 = (i1 + 1 + (int)(rng_u64(rng) % (uint64_t)(k - 1))) % k;
                int u = pool[c][i1], v = pool[c][i2];
                Mw[u][v] = Mw[v][u] = 0.0;
            }
        }
        int sz = exact_max_clique(Mw, thr, clq, k, 80000);
        if (sz >= k) {
            /* Sort first k vertices */
            for (int i = 0; i < k; i++)
                for (int j = i + 1; j < k; j++)
                    if (clq[i] > clq[j]) { int t = clq[i]; clq[i] = clq[j]; clq[j] = t; }
            int dup = 0;
            for (int c = 0; c < n_found; c++) {
                if (memcmp(pool[c], clq, sizeof(int)*k) == 0) { dup = 1; break; }
            }
            if (!dup) memcpy(pool[n_found++], clq, sizeof(int)*k);
        }
    }
    return n_found;
}

/* Compute adversarial Motzkin-Straus simplex distribution q = argmax_{q in Delta} q^T T q
 * where T[u][v] = tanh(M[u][v] / sigma), via Frank-Wolfe + replicator dynamics */
static void solve_motzkin_q(const double M[N_WORDS][N_WORDS], double sigma, double q[N_WORDS]) {
    double T[N_WORDS][N_WORDS];
    for (int i = 0; i < N_WORDS; i++) {
        T[i][i] = 0.0;
        for (int j = i + 1; j < N_WORDS; j++)
            T[i][j] = T[j][i] = tanh(M[i][j] / sigma);
    }
    for (int i = 0; i < N_WORDS; i++) q[i] = 1.0 / (double)N_WORDS;
    /* Replicator dynamics (multiplicative weights) converges super fast on symmetric nonnegative T */
    for (int it = 0; it < 120; it++) {
        double Tq[N_WORDS], qTq = 0.0;
        for (int i = 0; i < N_WORDS; i++) {
            double s = 0.0;
            for (int j = 0; j < N_WORDS; j++) s += T[i][j] * q[j];
            Tq[i] = s;
            qTq += q[i] * s;
        }
        if (qTq < 1e-15) break;
        double sum = 0.0;
        for (int i = 0; i < N_WORDS; i++) {
            q[i] = q[i] * (0.3 + 0.7 * (Tq[i] / qTq));
            sum += q[i];
        }
        for (int i = 0; i < N_WORDS; i++) q[i] /= sum;
    }
}

/* Full Clique-Margin Descent Driver for target k (k=10 for Cabello Gate, k=9 for 5x8)
 * mode = 0: Active-Set Phi_k Cutting-Plane Descent
 * mode = 1: Motzkin-Straus Smooth Clique Descent -> Active-Set Phi_k Polish */
typedef struct {
    double init_nu, init_phi, init_phi9, init_phi10;
    int init_omega;
    double end_nu, end_phi, end_phi9, end_phi10;
    int end_omega;
    double end_cab_dist;
    double end_dF_G;
} desc_res_t;

static void run_clique_descent(const cfg_spec_t *sp, double *th, int target_k,
                               int mode, int outer_rounds, rng_t *rng, desc_res_t *res) {
    cfg_eval_t ce;
    double M_ub[N_WORDS][N_WORDS], M_lb[N_WORDS][N_WORDS];
    eval_cfg(sp, th, &ce);
    eval_viability_all(&ce, 120, &res->init_nu, NULL, NULL);
    compute_full_pair_matrix(&ce, 160, M_ub, M_lb);
    res->init_omega = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
    res->init_phi10 = exact_phi_k(M_lb, 10, NULL);
    res->init_phi9  = exact_phi_k(M_lb, 9, NULL);
    res->init_phi   = (target_k == 10) ? res->init_phi10 : res->init_phi9;

    double best_th[128]; memcpy(best_th, th, sizeof(double)*sp->n_vars);
    double best_score = res->init_phi + 100.0 * res->init_nu;

    /* Phase A (if mode == 1): Motzkin-Straus smooth global clique-number descent */
    if (mode == 1) {
        double sigmas[4] = {0.06, 0.03, 0.015, 0.008};
        double lams[4]   = {200.0, 600.0, 2000.0, 5000.0};
        for (int s = 0; s < 4; s++) {
            eval_cfg(sp, th, &ce);
            compute_full_pair_matrix(&ce, 120, M_ub, NULL);
            double q[N_WORDS];
            solve_motzkin_q(M_ub, sigmas[s], q);
            /* Build edge list from top support of q (keep vertices with q_i > 1e-4) */
            ms_obj_ctx_t mc;
            mc.sp = sp; mc.sigma = sigmas[s]; mc.lam_viab = lams[s];
            mc.pair_iter = 100; mc.viab_iter = 80;
            mc.n_edges = 0;
            int sup[N_WORDS], ns = 0;
            for (int i = 0; i < N_WORDS; i++) if (q[i] > 5e-4) sup[ns++] = i;
            /* Cap support to top 40 vertices to keep n_edges <= 780 */
            while (ns > 40) {
                int mi = 0;
                for (int i = 1; i < ns; i++) if (q[sup[i]] < q[sup[mi]]) mi = i;
                sup[mi] = sup[--ns];
            }
            for (int a = 0; a < ns; a++)
                for (int b = a + 1; b < ns; b++) {
                    int u = sup[a], v = sup[b];
                    if (M_ub[u][v] > 1e-6 && mc.n_edges < 4096) {
                        mc.e_u[mc.n_edges] = u;
                        mc.e_v[mc.n_edges] = v;
                        mc.e_w[mc.n_edges] = 2.0 * q[u] * q[v];
                        mc.n_edges++;
                    }
                }
            if (mc.n_edges > 0)
                run_lbfgs_cb(sp->n_vars, th, cb_motzkin, &mc, sp, 45, 1e-9, 15);
            /* Re-project strictly onto viable manifold if drifted */
            viab_ctx_t vc = {sp, 100};
            run_lbfgs_cb(sp->n_vars, th, cb_viab, &vc, sp, 35, 1e-11, 12);
        }
    }

    /* Phase B: Active-Set Exact Phi_k Cutting-Plane Descent */
    clq_obj_ctx_t cc;
    memset(&cc, 0, sizeof(cc));
    cc.sp = sp; cc.k = target_k;
    cc.pair_iter = 120; cc.viab_iter = 90;

    for (int r = 0; r < outer_rounds; r++) {
        eval_cfg(sp, th, &ce);
        double nu_cur = 0.0, nu_cur_lb = 0.0;
        eval_viability_all(&ce, 160, &nu_cur, &nu_cur_lb, NULL);
        compute_full_pair_matrix(&ce, 160, M_ub, M_lb);
        double cur_phi = exact_phi_k(M_lb, target_k, NULL);
        double sc = cur_phi + 50.0 * (nu_cur_lb > 1e-6 ? nu_cur_lb : 0.0) + 2.0 * (nu_cur > 1e-3 ? nu_cur : 0.0);
        if (nu_cur_lb < 1e-5 && nu_cur < 1e-3 && sc < best_score) {
            best_score = sc;
            memcpy(best_th, th, sizeof(double)*sp->n_vars);
        }
        if (cur_phi < 1e-6 && nu_cur_lb < 1e-6 && nu_cur < 1e-3) break;

        int pool_new[MAX_CLQ_POOL][MAX_CLQ_K];
        int nf = harvest_top_cliques(M_lb, target_k, pool_new, 24, rng);
        if (nf == 0) break;

        /* Merge fresh cliques into persistent cutting-plane pool (cap MAX_CLQ_POOL) */
        if (r == 0) cc.n_clq = 0;
        for (int i = 0; i < nf; i++) {
            int dup = 0;
            for (int j = 0; j < cc.n_clq; j++)
                if (memcmp(cc.clqs[j], pool_new[i], sizeof(int)*target_k) == 0) { dup = 1; break; }
            if (!dup) {
                if (cc.n_clq < MAX_CLQ_POOL) memcpy(cc.clqs[cc.n_clq++], pool_new[i], sizeof(int)*target_k);
                else memcpy(cc.clqs[(r*7 + i) % MAX_CLQ_POOL], pool_new[i], sizeof(int)*target_k);
            }
        }
        build_clq_edge_index(&cc);

        double frac = (double)(r + 1) / (double)outer_rounds;
        cc.alpha = 80.0 + 320.0 * frac;
        cc.beta  = 60.0 + 240.0 * frac;
        cc.lam_viab = 400.0 * pow(10.0, 1.5 * frac); /* 400 -> ~12,600 */

        run_lbfgs_cb(sp->n_vars, th, cb_clique_margin, &cc, sp, 45, 1e-9, 15);

        /* Strict viability polish every 2 rounds */
        if (r % 2 == 1 || r == outer_rounds - 1) {
            viab_ctx_t vc = {sp, 120};
            run_lbfgs_cb(sp->n_vars, th, cb_viab, &vc, sp, 40, 1e-12, 12);
        }
    }

    /* Evaluate both final th and best_th, keep better viable one */
    eval_cfg(sp, th, &ce);
    double end_nu = 0.0, end_nu_lb = 0.0;
    eval_viability_all(&ce, 250, &end_nu, &end_nu_lb, NULL);
    compute_full_pair_matrix(&ce, 250, M_ub, M_lb);
    double end_phi = exact_phi_k(M_lb, target_k, NULL);
    if (best_score < end_phi + 50.0 * (end_nu_lb > 1e-6 ? end_nu_lb : 0.0) + 2.0 * (end_nu > 1e-3 ? end_nu : 0.0)) {
        memcpy(th, best_th, sizeof(double)*sp->n_vars);
        eval_cfg(sp, th, &ce);
        eval_viability_all(&ce, 250, &end_nu, &end_nu_lb, NULL);
        compute_full_pair_matrix(&ce, 250, M_ub, M_lb);
    }

    res->end_nu = end_nu_lb; /* certified dual infeasibility margin */
    res->end_omega = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
    res->end_phi10 = exact_phi_k(M_lb, 10, NULL);
    res->end_phi9  = exact_phi_k(M_lb, 9, NULL);
    res->end_phi   = (target_k == 10) ? res->end_phi10 : res->end_phi9;
    res->end_cab_dist = cabello_overlap_dist(&ce);

    double dF2 = 0.0;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx diff = ce.G_mat[i][j];
            if (i == j) diff.re -= 1.0/3.0;
            dF2 += c_abs2(diff);
        }
    res->end_dF_G = sqrt(dF2);
}

/* ==================== SELF-TEST ==================== */
static int run_selftest(void) {
    printf("=== cm_engine.c SELF-TEST ===\n");
    init_words();
    rng_t rng; rng_seed(&rng, 202611);

    /* 1. Finite-difference gradient check for nu(w; A, G) and mu(w1, w2; A, G) */
    double max_nu_err = 0.0, max_mu_err = 0.0;
    for (int is_real = 0; is_real <= 1; is_real++) {
        for (int free_G = 0; free_G <= 1; free_G++) {
            cfg_spec_t sp; spec_init(&sp, is_real, free_G, 1);
            double th[128];
            for (int i = 0; i < sp.n_vars; i++) th[i] = rng_norm(&rng);
            rewhiten_cfg(&sp, th);
            for (int i = 0; i < sp.n_vars; i++) th[i] += 0.2 * rng_norm(&rng);

            /* Check cb_viab gradient */
            viab_ctx_t vc = {&sp, 1500};
            double g[128];
            cb_viab(th, g, &vc);
            cfg_eval_t ce_dbg; eval_cfg(&sp, th, &ce_dbg);
            double max_gap = 0.0;
            for (int w = 0; w < N_WORDS; w++) {
                word_proj_t wp; solve_word_viab(&ce_dbg, w, 1500, &wp);
                if (wp.nu_ub - wp.nu_lb > max_gap) max_gap = wp.nu_ub - wp.nu_lb;
            }
            double h = 1e-6;
            double eA = 0.0, eG = 0.0;
            for (int i = 0; i < sp.n_vars; i++) {
                double orig = th[i];
                th[i] = orig + h; double fp = cb_viab(th, NULL, &vc);
                th[i] = orig - h; double fm = cb_viab(th, NULL, &vc);
                th[i] = orig;
                double fd = (fp - fm) / (2.0 * h);
                double err = fabs(g[i] - fd) / (1.0 + fabs(fd));
                if (i < sp.off_G) { if (err > eA) eA = err; }
                else { if (err > eG) eG = err; }
                if (err > max_nu_err) max_nu_err = err;
            }
            printf("  [FD viab] real=%d freeG=%d eA=%.3e eG=%.3e max_gap=%.3e\n", is_real, free_G, eA, eG, max_gap);

            /* Check single-pair mu(w1, w2) gradient (0 shared rays AND 1 shared ray!) */
            int pairs_test[2][2] = {{0, 121}, {0, 40}};
            for (int pt = 0; pt < 2; pt++) {
                cfg_eval_t ce; eval_cfg(&sp, th, &ce);
                pair_proj_t pp; solve_pair_margin(&ce, pairs_test[pt][0], pairs_test[pt][1], 1500, &pp);
                if (pp.mu_ub < 1e-4) continue;
                cpx G_U[M_SET][3][3]; double G_Gh9[9] = {0};
                memset(G_U, 0, sizeof(G_U));
                acc_pair_grad(&ce, &pp, 1.0, G_U, G_Gh9);
                finish_cfg_grad(&sp, &ce, G_U, G_Gh9, g);
                for (int i = 0; i < sp.n_vars; i++) {
                    double orig = th[i];
                    th[i] = orig + h; eval_cfg(&sp, th, &ce);
                    pair_proj_t pp1; solve_pair_margin(&ce, pairs_test[pt][0], pairs_test[pt][1], 1500, &pp1);
                    th[i] = orig - h; eval_cfg(&sp, th, &ce);
                    pair_proj_t pp2; solve_pair_margin(&ce, pairs_test[pt][0], pairs_test[pt][1], 1500, &pp2);
                    th[i] = orig;
                    double fd = (pp1.mu_ub - pp2.mu_ub) / (2.0 * h);
                    double err = fabs(g[i] - fd) / (1.0 + fabs(fd));
                    if (err > max_mu_err) max_mu_err = err;
                }
            }
        }
    }
    printf("[1] Analytical vs FD grad max rel err: viab=%.3e, pair_mu=%.3e\n", max_nu_err, max_mu_err);
    if (max_nu_err > 1e-5 || max_mu_err > 1e-5) { printf("FAIL grad\n"); return 1; }

    /* 2. Exact controls: Cabello-5 (omega=9), Real-5 (omega=10), E57 (omega=15) */
    cfg_spec_t sp; spec_init(&sp, 0, 0, 0);
    double th[128], M_ub[N_WORDS][N_WORDS], M_lb[N_WORDS][N_WORDS];
    cfg_eval_t ce;
    double nu_ub, nu_lb;

    load_cabello5(&sp, th); eval_cfg(&sp, th, &ce);
    eval_viability_all(&ce, 250, &nu_ub, &nu_lb, NULL);
    compute_full_pair_matrix(&ce, 400, M_ub, M_lb);
    int om_cab = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
    double p9_cab = exact_phi_k(M_lb, 9, NULL), p10_cab = exact_phi_k(M_lb, 10, NULL);
    double p10_cab_ub = exact_phi_k(M_ub, 10, NULL);
    printf("[2a] Cabello-5: nu=%.2e omega=%d Phi_9=%.6f Phi_10(lb)=%.2e Phi_10(ub)=%.2e cab_dist=%.2e\n",
           nu_ub, om_cab, p9_cab, p10_cab, p10_cab_ub, cabello_overlap_dist(&ce));
    if (om_cab != 9 || p9_cab < 1e-3 || p10_cab > 1e-7) return 1;

    load_real5(&sp, th); eval_cfg(&sp, th, &ce);
    eval_viability_all(&ce, 250, &nu_ub, &nu_lb, NULL);
    compute_full_pair_matrix(&ce, 400, M_ub, M_lb);
    int om_r5 = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
    double p10_r5 = exact_phi_k(M_lb, 10, NULL), p11_r5 = exact_phi_k(M_lb, 11, NULL);
    printf("[2b] Real-5:    nu=%.2e omega=%d Phi_10=%.6f Phi_11(lb)=%.2e Phi_11(ub)=%.2e\n",
           nu_ub, om_r5, p10_r5, p11_r5, exact_phi_k(M_ub, 11, NULL));
    if (om_r5 != 10 || p10_r5 < 1e-3 || p11_r5 > 1e-7) return 1;

    load_e57_omega15(&sp, th); eval_cfg(&sp, th, &ce);
    eval_viability_all(&ce, 250, &nu_ub, &nu_lb, NULL);
    compute_full_pair_matrix(&ce, 400, M_ub, M_lb);
    int om_e57 = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
    double p15_e57 = exact_phi_k(M_lb, om_e57, NULL), p16_e57 = exact_phi_k(M_lb, om_e57 + 1, NULL);
    printf("[2c] E57_ctrl:  nu_ub=%.2e nu_lb=%.2e omega=%d Phi_%d=%.6f Phi_%d(lb)=%.2e\n",
           nu_ub, nu_lb, om_e57, om_e57, p15_e57, om_e57+1, p16_e57);
    if (nu_lb > 1e-7 || om_e57 != 15) return 1;

    printf("=== ALL SELF-TESTS PASSED ===\n");
    return 0;
}

/* ==================== MULTI-THREADED PIPELINE (Stages 1, 2, 3) ==================== */
typedef struct {
    int id;
    int family;   /* 0=rand_U3_I3, 1=rand_SO3_I3, 2=rand_U3_freeG, 3=rand_SO3_freeG, 4=pert_Real5, 5=pert_E57 */
    int is_real, free_G;
    double th[128];
    double nu_ub;
    int omega;
    double phi10, phi9, cab_dist, dF_G;
} viable_rec_t;

#define MAX_POOL_VIAB 400

typedef struct {
    int n_starts_per_fam[6];
    int total_tasks;
    int task_fam[1000];
    int task_idx[1000];
    pthread_mutex_t mtx;
    int n_attempted[6];
    int n_viable[6];
    viable_rec_t pool[MAX_POOL_VIAB];
    int n_pool;
    int n_threads;
} stage1_ctx_t;

static void *stage1_worker(void *arg) {
    struct { stage1_ctx_t *ctx; int tid; } *wa = arg;
    stage1_ctx_t *c = wa->ctx;
    for (int t = wa->tid; t < c->total_tasks; t += c->n_threads) {
        int fam = c->task_fam[t];
        int idx = c->task_idx[t];
        int is_real = (fam == 1 || fam == 3);
        int free_G  = (fam == 2 || fam == 3);
        cfg_spec_t sp; spec_init(&sp, is_real, free_G, 1);
        rng_t rng; rng_seed(&rng, 1100000ULL + (uint64_t)fam * 100003ULL + (uint64_t)idx * 997ULL);

        double th[128];
        if (fam <= 3) {
            for (int i = 0; i < sp.n_vars; i++) th[i] = rng_norm(&rng);
            if (free_G) {
                /* Start G near I_3/3 + random skew so rank=3 */
                cpx W[3][3];
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++) {
                        double r = (i==j ? 1.0 : 0.0) + 0.35 * rng_norm(&rng);
                        double im = is_real ? 0.0 : 0.35 * rng_norm(&rng);
                        W[i][j] = c_mk(r, im);
                    }
                pack_c3x3(th, sp.off_G, is_real, W);
            }
            rewhiten_cfg(&sp, th);
        } else if (fam == 4) {
            load_real5(&sp, th);
            for (int x = 1; x < M_SET; x++)
                for (int i = 0; i < 18; i++) th[sp.off_A[x] + i] += 0.35 * rng_norm(&rng);
            rewhiten_cfg(&sp, th);
        } else {
            load_e57_omega15(&sp, th);
            for (int x = 1; x < M_SET; x++)
                for (int i = 0; i < 18; i++) th[sp.off_A[x] + i] += 0.35 * rng_norm(&rng);
            rewhiten_cfg(&sp, th);
        }

        /* Project onto viable set W_C(A) != empty via L-BFGS on sum_w nu(w)^2 */
        viab_ctx_t vc = {&sp, 90};
        run_lbfgs_cb(sp.n_vars, th, cb_viab, &vc, &sp, 100, 1e-13, 18);
        vc.inner_iter = 160;
        run_lbfgs_cb(sp.n_vars, th, cb_viab, &vc, &sp, 60, 1e-14, 15);

        cfg_eval_t ce; eval_cfg(&sp, th, &ce);
        double nu_ub = 0.0, nu_lb = 0.0;
        eval_viability_all(&ce, 250, &nu_ub, &nu_lb, NULL);

        pthread_mutex_lock(&c->mtx);
        c->n_attempted[fam]++;
        pthread_mutex_unlock(&c->mtx);

        if (nu_lb < 1e-6 && nu_ub < 1e-3) {
            double M_ub[N_WORDS][N_WORDS], M_lb[N_WORDS][N_WORDS];
            compute_full_pair_matrix(&ce, 180, M_ub, M_lb);
            int om = exact_max_clique(M_lb, 1e-6, NULL, 0, 500000);
            double p10 = exact_phi_k(M_lb, 10, NULL);
            double p9  = exact_phi_k(M_lb, 9, NULL);
            double cd  = cabello_overlap_dist(&ce);
            double dF2 = 0.0;
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    cpx d = ce.G_mat[i][j]; if (i==j) d.re -= 1.0/3.0;
                    dF2 += c_abs2(d);
                }
            pthread_mutex_lock(&c->mtx);
            c->n_viable[fam]++;
            if (c->n_pool < MAX_POOL_VIAB) {
                viable_rec_t *vr = &c->pool[c->n_pool];
                vr->id = c->n_pool;
                vr->family = fam; vr->is_real = is_real; vr->free_G = free_G;
                memcpy(vr->th, th, sizeof(double)*sp.n_vars);
                vr->nu_ub = nu_ub; vr->omega = om;
                vr->phi10 = p10; vr->phi9 = p9;
                vr->cab_dist = cd; vr->dF_G = sqrt(dF2);
                c->n_pool++;
            }
            pthread_mutex_unlock(&c->mtx);
        }
    }
    return NULL;
}

typedef struct {
    int seed_id;
    int family;
    int is_real, free_G;
    int target_k;
    int mode;
    int is_pert_cabello;
    double pert_eps;
    double th_init[128];
    double th_end[128];
    desc_res_t res;
    double wall_s;
} desc_job_t;

typedef struct {
    desc_job_t *jobs;
    int n_jobs;
    int n_threads;
} desc_batch_t;

static void *desc_worker(void *arg) {
    struct { desc_batch_t *b; int tid; } *wa = arg;
    desc_batch_t *b = wa->b;
    for (int i = wa->tid; i < b->n_jobs; i += b->n_threads) {
        desc_job_t *j = &b->jobs[i];
        struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        cfg_spec_t sp; spec_init(&sp, j->is_real, j->free_G, 1);
        memcpy(j->th_end, j->th_init, sizeof(double)*sp.n_vars);
        rng_t rng; rng_seed(&rng, 2200000ULL + (uint64_t)j->target_k*50000 + (uint64_t)i*1009ULL);
        run_clique_descent(&sp, j->th_end, j->target_k, j->mode, 10, &rng, &j->res);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        j->wall_s = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    }
    return NULL;
}

static void run_desc_batch(desc_job_t *jobs, int n_jobs, int n_threads) {
    desc_batch_t b = {jobs, n_jobs, n_threads};
    pthread_t ths[4];
    pthread_attr_t attr; pthread_attr_init(&attr); pthread_attr_setstacksize(&attr, 8*1024*1024);
    struct { desc_batch_t *b; int tid; } wa[4];
    for (int t = 0; t < n_threads; t++) {
        wa[t].b = &b; wa[t].tid = t;
        pthread_create(&ths[t], &attr, desc_worker, &wa[t]);
    }
    pthread_attr_destroy(&attr);
    for (int t = 0; t < n_threads; t++) pthread_join(ths[t], NULL);
}

static void dump_best_hit_json(const char *path, const cfg_spec_t *sp, const double *th,
                               const desc_res_t *res, const char *tag) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    cfg_eval_t ce; eval_cfg(sp, th, &ce);
    fprintf(fp, "{\n  \"tag\": \"%s\", \"omega\": %d, \"nu\": %.12e, \"phi9\": %.12e, \"phi10\": %.12e, \"cab_dist\": %.12e, \"dF_G\": %.12e,\n",
            tag, res->end_omega, res->end_nu, res->end_phi9, res->end_phi10, res->end_cab_dist, res->end_dF_G);
    fprintf(fp, "  \"G\": [");
    for (int i = 0; i < 3; i++) {
        fprintf(fp, "[");
        for (int j = 0; j < 3; j++) fprintf(fp, "[%.15e,%.15e]%s", ce.G_mat[i][j].re, ce.G_mat[i][j].im, j<2?",":"");
        fprintf(fp, "]%s", i<2?",":"");
    }
    fprintf(fp, "],\n  \"alice\": [\n");
    for (int x = 0; x < M_SET; x++) {
        fprintf(fp, "    [");
        for (int a = 0; a < 3; a++) {
            fprintf(fp, "[");
            for (int i = 0; i < 3; i++) fprintf(fp, "[%.15e,%.15e]%s", ce.pc[x].U[i][a].re, ce.pc[x].U[i][a].im, i<2?",":"");
            fprintf(fp, "]%s", a<2?",":"");
        }
        fprintf(fp, "]%s\n", x<4?",":"");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

/* Full 3-Stage Experiment Pipeline */
static void run_full_pipeline(const char *res_dir) {
    init_words();
    struct timespec ts_all0, ts_all1;
    clock_gettime(CLOCK_MONOTONIC, &ts_all0);

    /* ========== STAGE 1: Diverse Viable m=5 Sampling ========== */
    printf("\n================ STAGE 1: DIVERSE VIABLE m=5 SAMPLING ================\n");
    stage1_ctx_t s1;
    memset(&s1, 0, sizeof(s1));
    pthread_mutex_init(&s1.mtx, NULL);
    /* 0: rand_U3_I3 (80), 1: rand_SO3_I3 (60), 2: rand_U3_freeG (80), 3: rand_SO3_freeG (60),
     * 4: pert_Real5 (32), 5: pert_E57 (32) -> 344 total projection starts */
    const int counts[6] = {80, 60, 80, 60, 32, 32};
    const char *fnames[6] = {"rand_U3_I3", "rand_SO3_I3", "rand_U3_freeG", "rand_SO3_freeG", "pert_Real5_I3", "pert_E57_I3"};
    for (int f = 0; f < 6; f++) {
        s1.n_starts_per_fam[f] = counts[f];
        for (int i = 0; i < counts[f]; i++) {
            s1.task_fam[s1.total_tasks] = f;
            s1.task_idx[s1.total_tasks] = i;
            s1.total_tasks++;
        }
    }
    s1.n_threads = 4;
    pthread_t ths[4];
    pthread_attr_t attr; pthread_attr_init(&attr); pthread_attr_setstacksize(&attr, 8*1024*1024);
    struct { stage1_ctx_t *ctx; int tid; } wa1[4];
    for (int t = 0; t < 4; t++) {
        wa1[t].ctx = &s1; wa1[t].tid = t;
        pthread_create(&ths[t], &attr, stage1_worker, &wa1[t]);
    }
    pthread_attr_destroy(&attr);
    for (int t = 0; t < 4; t++) pthread_join(ths[t], NULL);
    pthread_mutex_destroy(&s1.mtx);

    /* Summarize & save Stage 1 */
    char path[512];
    snprintf(path, sizeof(path), "%s/stage1_viable_pool_r11.json", res_dir);
    FILE *fp1 = fopen(path, "w");
    fprintf(fp1, "{\n  \"kind\": \"stage1_viable_m5_pool_r11\",\n  \"families\": [\n");
    for (int f = 0; f < 6; f++) {
        int min_om = 999, max_om = 0, cnt = 0;
        double min_p10 = 1e300, min_p9 = 1e300, max_dF = 0.0;
        for (int i = 0; i < s1.n_pool; i++) {
            if (s1.pool[i].family != f) continue;
            cnt++;
            if (s1.pool[i].omega < min_om) min_om = s1.pool[i].omega;
            if (s1.pool[i].omega > max_om) max_om = s1.pool[i].omega;
            if (s1.pool[i].phi10 < min_p10) min_p10 = s1.pool[i].phi10;
            if (s1.pool[i].phi9  < min_p9)  min_p9  = s1.pool[i].phi9;
            if (s1.pool[i].dF_G  > max_dF)  max_dF  = s1.pool[i].dF_G;
        }
        if (cnt == 0) { min_om = 0; min_p10 = 0.0; min_p9 = 0.0; }
        printf("  %-15s: viable=%3d/%3d  omega=[%2d,%2d]  min_Phi10=%.5f  min_Phi9=%.5f  max_dF=%.4f\n",
               fnames[f], s1.n_viable[f], s1.n_attempted[f], min_om, max_om, min_p10, min_p9, max_dF);
        fprintf(fp1, "    {\"family\": \"%s\", \"attempted\": %d, \"viable\": %d, \"min_omega\": %d, \"max_omega\": %d, \"min_phi10\": %.8e, \"min_phi9\": %.8e, \"max_dF_G\": %.8e}%s\n",
                fnames[f], s1.n_attempted[f], s1.n_viable[f], min_om, max_om, min_p10, min_p9, max_dF, f<5?",":"");
    }
    fprintf(fp1, "  ],\n  \"total_viable_saved\": %d,\n  \"samples\": [\n", s1.n_pool);
    for (int i = 0; i < s1.n_pool; i++) {
        viable_rec_t *v = &s1.pool[i];
        fprintf(fp1, "    {\"id\": %d, \"family\": \"%s\", \"is_real\": %d, \"free_G\": %d, \"nu\": %.6e, \"omega\": %d, \"phi10\": %.8e, \"phi9\": %.8e, \"cab_dist\": %.6e, \"dF_G\": %.6e}%s\n",
                v->id, fnames[v->family], v->is_real, v->free_G, v->nu_ub, v->omega, v->phi10, v->phi9, v->cab_dist, v->dF_G, i<s1.n_pool-1?",":"");
    }
    fprintf(fp1, "  ]\n}\n");
    fclose(fp1);

    /* ========== STAGE 2: Mandatory k=10 Gate (Unaided Cabello Rediscovery) ========== */
    printf("\n================ STAGE 2: k=10 GATE (UNAIDED CABELLO REDISCOVERY) ================\n");
    /* Select diverse viable seeds across families (NO Cabello seed!):
     * up to 24 from rand_U3_I3, 12 rand_SO3_I3, 20 rand_U3_freeG, 12 pert_Real5, 12 pert_E57
     * Run BOTH mode 0 (Active-Set Phi_10) AND mode 1 (Motzkin-Straus + Phi_10 polish)! */
    desc_job_t *s2_jobs = (desc_job_t *)calloc(200, sizeof(desc_job_t));
    int n_s2 = 0;
    const int pick_cap[6] = {20, 8, 16, 6, 10, 10}; /* up to 70 seeds x 2 modes = up to 140 runs */
    int picked[6] = {0};
    for (int i = 0; i < s1.n_pool; i++) {
        viable_rec_t *v = &s1.pool[i];
        if (picked[v->family] >= pick_cap[v->family]) continue;
        picked[v->family]++;
        for (int mode = 0; mode <= 1; mode++) {
            desc_job_t *j = &s2_jobs[n_s2++];
            j->seed_id = v->id; j->family = v->family;
            j->is_real = v->is_real; j->free_G = v->free_G;
            j->target_k = 10; j->mode = mode;
            memcpy(j->th_init, v->th, sizeof(j->th_init));
        }
    }
    printf("Launching %d Stage-2 k=10 descent runs across 4 cores...\n", n_s2);
    fflush(stdout);
    run_desc_batch(s2_jobs, n_s2, 4);

    int s2_hits_om9 = 0, s2_hits_cab = 0, s2_hits_new = 0, s2_min_om = 999;
    double s2_best_phi10 = 1e300;
    snprintf(path, sizeof(path), "%s/stage2_k10_gate_r11.json", res_dir);
    FILE *fp2 = fopen(path, "w");
    fprintf(fp2, "{\n  \"kind\": \"stage2_k10_rediscovery_gate_r11\",\n  \"runs\": [\n");
    for (int i = 0; i < n_s2; i++) {
        desc_job_t *j = &s2_jobs[i];
        int is_hit = (j->res.end_nu < 1e-5 && (j->res.end_omega <= 9 || j->res.end_phi10 < 1e-5));
        if (is_hit) {
            s2_hits_om9++;
            if (j->res.end_cab_dist < 1e-3) s2_hits_cab++;
            else s2_hits_new++;
            char hpath[512];
            snprintf(hpath, sizeof(hpath), "%s/stage2_hit_%03d.json", res_dir, i);
            cfg_spec_t sp; spec_init(&sp, j->is_real, j->free_G, 1);
            dump_best_hit_json(hpath, &sp, j->th_end, &j->res, "stage2_k10_hit");
        }
        if (j->res.end_nu < 1e-5 && j->res.end_omega < s2_min_om) s2_min_om = j->res.end_omega;
        if (j->res.end_nu < 1e-5 && j->res.end_phi10 < s2_best_phi10) s2_best_phi10 = j->res.end_phi10;
        fprintf(fp2, "    {\"run\": %d, \"seed_id\": %d, \"family\": \"%s\", \"is_real\": %d, \"free_G\": %d, \"mode\": %d, \"init_omega\": %d, \"end_omega\": %d, \"init_phi10\": %.8e, \"end_phi10\": %.8e, \"end_phi9\": %.8e, \"end_nu\": %.6e, \"end_cab_dist\": %.6e, \"end_dF_G\": %.6e, \"hit_om9\": %d, \"wall_s\": %.3f}%s\n",
                i, j->seed_id, fnames[j->family], j->is_real, j->free_G, j->mode,
                j->res.init_omega, j->res.end_omega, j->res.init_phi10, j->res.end_phi10,
                j->res.end_phi9, j->res.end_nu, j->res.end_cab_dist, j->res.end_dF_G,
                is_hit, j->wall_s, i<n_s2-1?",":"");
    }
    fprintf(fp2, "  ]\n}\n");
    fclose(fp2);
    printf("Stage 2 Summary: runs=%d  hits(omega<=9)=%d (Cabello=%d, non-Cabello=%d)  min_omega=%d  best_Phi10=%.6e\n",
           n_s2, s2_hits_om9, s2_hits_cab, s2_hits_new, s2_min_om, s2_best_phi10);

    /* ========== STAGE 3: k=9 (5x8 Target) Clique-Margin Descent ========== */
    printf("\n================ STAGE 3: k=9 (5x8 TARGET) CLIQUE-MARGIN DESCENT ================\n");
    /* Combine:
     *   (a) Top 24 lowest-omega/Phi9 Stage-2 endpoints (at I_3/3 and free G)
     *   (b) 24 fresh diverse Stage-1 viable starts (I_3/3 and free G)
     *   (c) 24 perturbed Cabello-5 starts (eps = 0.02, 0.08, 0.20 at I_3/3 and free G)
     *   (d) 12 perturbed Real-5 starts (free G and I_3/3)
     * Run mode 1 (Motzkin-Straus + Phi_9 cutting-plane) and mode 0 (direct Phi_9)! */
    desc_job_t *s3_jobs = (desc_job_t *)calloc(160, sizeof(desc_job_t));
    int n_s3 = 0;
    rng_t rng3; rng_seed(&rng3, 3300001ULL);

    /* (a) Best 24 Stage-2 endpoints */
    int used_s2[200] = {0};
    for (int pick = 0; pick < 24 && pick < n_s2; pick++) {
        int bi = -1; double bval = 1e300;
        for (int i = 0; i < n_s2; i++) {
            if (used_s2[i] || s2_jobs[i].res.end_nu > 1e-4) continue;
            double v = s2_jobs[i].res.end_phi9 + 0.01 * s2_jobs[i].res.end_omega;
            if (v < bval) { bval = v; bi = i; }
        }
        if (bi < 0) break;
        used_s2[bi] = 1;
        desc_job_t *j = &s3_jobs[n_s3++];
        j->seed_id = s2_jobs[bi].seed_id; j->family = 6; /* from_stage2 */
        j->is_real = s2_jobs[bi].is_real; j->free_G = s2_jobs[bi].free_G;
        j->target_k = 9; j->mode = (pick % 2);
        memcpy(j->th_init, s2_jobs[bi].th_end, sizeof(j->th_init));
    }

    /* (b) 24 diverse Stage-1 starts (mix of I_3/3 and free G) */
    int s3_s1_cnt = 0;
    for (int i = 0; i < s1.n_pool && s3_s1_cnt < 24; i += 2) {
        viable_rec_t *v = &s1.pool[i];
        desc_job_t *j = &s3_jobs[n_s3++];
        j->seed_id = v->id; j->family = v->family;
        j->is_real = v->is_real; j->free_G = v->free_G;
        j->target_k = 9; j->mode = (s3_s1_cnt % 2);
        memcpy(j->th_init, v->th, sizeof(j->th_init));
        s3_s1_cnt++;
    }

    /* (c) 24 perturbed Cabello-5 starts (eps in {0.02, 0.08, 0.20}, both I_3/3 and free G) */
    const double ceps[3] = {0.02, 0.08, 0.20};
    for (int fg = 0; fg <= 1; fg++) {
        for (int ei = 0; ei < 3; ei++) {
            for (int rep = 0; rep < 4; rep++) {
                cfg_spec_t sp; spec_init(&sp, 0, fg, 1);
                desc_job_t *j = &s3_jobs[n_s3++];
                j->seed_id = -100 - (fg*12 + ei*4 + rep);
                j->family = fg ? 8 : 7; /* 7=pert_Cab_I3, 8=pert_Cab_freeG */
                j->is_real = 0; j->free_G = fg;
                j->target_k = 9; j->mode = (rep % 2);
                j->is_pert_cabello = 1; j->pert_eps = ceps[ei];
                load_cabello5(&sp, j->th_init);
                for (int x = 1; x < M_SET; x++)
                    for (int t = 0; t < 18; t++) j->th_init[sp.off_A[x] + t] += ceps[ei] * rng_norm(&rng3);
                if (fg) {
                    for (int t = 0; t < 18; t++) j->th_init[sp.off_G + t] += 0.05 * rng_norm(&rng3);
                }
                rewhiten_cfg(&sp, j->th_init);
                viab_ctx_t vc = {&sp, 100};
                run_lbfgs_cb(sp.n_vars, j->th_init, cb_viab, &vc, &sp, 60, 1e-12, 12);
            }
        }
    }

    printf("Launching %d Stage-3 k=9 (5x8 target) descent runs across 4 cores...\n", n_s3);
    fflush(stdout);
    run_desc_batch(s3_jobs, n_s3, 4);

    const char *fnames3[9] = {"rand_U3_I3","rand_SO3_I3","rand_U3_freeG","rand_SO3_freeG",
                              "pert_Real5_I3","pert_E57_I3","from_stage2","pert_Cabello_I3","pert_Cabello_freeG"};
    int s3_hits_om8 = 0, s3_min_om = 999;
    double s3_best_phi9 = 1e300;
    snprintf(path, sizeof(path), "%s/stage3_k9_5x8_r11.json", res_dir);
    FILE *fp3 = fopen(path, "w");
    fprintf(fp3, "{\n  \"kind\": \"stage3_k9_5x8_descent_r11\",\n  \"runs\": [\n");
    for (int i = 0; i < n_s3; i++) {
        desc_job_t *j = &s3_jobs[i];
        int is_hit = (j->res.end_nu < 1e-5 && (j->res.end_omega <= 8 || j->res.end_phi9 < 1e-5));
        if (is_hit) {
            s3_hits_om8++;
            char hpath[512];
            snprintf(hpath, sizeof(hpath), "%s/ALARM_5x8_hit_%03d.json", res_dir, i);
            cfg_spec_t sp; spec_init(&sp, j->is_real, j->free_G, 1);
            dump_best_hit_json(hpath, &sp, j->th_end, &j->res, "ALARM_stage3_k9_hit");
        }
        if (j->res.end_nu < 1e-5 && j->res.end_omega < s3_min_om) s3_min_om = j->res.end_omega;
        if (j->res.end_nu < 1e-5 && j->res.end_phi9 < s3_best_phi9) s3_best_phi9 = j->res.end_phi9;
        fprintf(fp3, "    {\"run\": %d, \"seed_id\": %d, \"family\": \"%s\", \"is_real\": %d, \"free_G\": %d, \"mode\": %d, \"pert_eps\": %.3f, \"init_omega\": %d, \"end_omega\": %d, \"init_phi9\": %.8e, \"end_phi9\": %.8e, \"end_phi10\": %.8e, \"end_nu\": %.6e, \"end_cab_dist\": %.6e, \"end_dF_G\": %.6e, \"hit_om8\": %d, \"wall_s\": %.3f}%s\n",
                i, j->seed_id, fnames3[j->family], j->is_real, j->free_G, j->mode, j->pert_eps,
                j->res.init_omega, j->res.end_omega, j->res.init_phi9, j->res.end_phi9,
                j->res.end_phi10, j->res.end_nu, j->res.end_cab_dist, j->res.end_dF_G,
                is_hit, j->wall_s, i<n_s3-1?",":"");
    }
    fprintf(fp3, "  ]\n}\n");
    fclose(fp3);

    clock_gettime(CLOCK_MONOTONIC, &ts_all1);
    double tot_s = (ts_all1.tv_sec - ts_all0.tv_sec) + 1e-9*(ts_all1.tv_nsec - ts_all0.tv_nsec);
    printf("Stage 3 Summary: runs=%d  hits(omega<=8)=%d  min_omega=%d  best_Phi9=%.6e  total_wall=%.1fs\n",
           n_s3, s3_hits_om8, s3_min_om, s3_best_phi9, tot_s);

    free(s2_jobs);
    free(s3_jobs);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        printf("Usage: %s selftest | run <results_dir>\n", argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "selftest") == 0) return run_selftest();
    if (strcmp(argv[1], "run") == 0 && argc >= 3) { run_full_pipeline(argv[2]); return 0; }
    printf("Unknown command: %s\n", argv[1]);
    return 1;
}
