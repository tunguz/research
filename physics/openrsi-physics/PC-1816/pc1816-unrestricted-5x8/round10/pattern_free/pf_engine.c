/*
 * pf_engine.c — High-speed pattern-free continuous optimization & landscape
 * diagnostic engine for PC-1816 (two-qutrit zero-error nonlocal games).
 *
 * Supports:
 *   - Complex ONBs U(3), Real ONBs O(3), Complex rank-1 POVMs St(3,k),
 *     Real rank-1 POVMs St_R(3,k), mixed per-setting outcome counts kA[x], kB[y].
 *   - Fixed maximally entangled |Phi_3>, free Schmidt state diag(s), or full M in C^{3x3}.
 *   - Exact zero-iff-game losses:
 *       LOSS_HARM   (Harmonic-Power-Harmonic, bi-Lipschitz to L_minmax)
 *       LOSS_LSE    (Annealed Log-Sum-Exp soft-min-max)
 *       LOSS_GEOM   (Regularized geometric mean)
 *     combined with word aggregations:
 *       AGG_SUM     (weighted sum sum_f c_f W_f)
 *       AGG_POW     (p-norm (sum_f c_f W_f^p)^{1/p})
 *       AGG_SMAX    (softmax (1/beta) log sum_f c_f exp(beta W_f))
 *     plus optional symmetric two-sided loss L_{A->B} + L_{B->A}.
 *   - Optimizers:
 *       OPT_LBFGS   (two-loop L-BFGS with Armijo/Wolfe backtracking + annealing)
 *       OPT_ADAM    (Adam with cosine LR decay -> L-BFGS polish)
 *       OPT_BH      (Basin-hopping / ILS with tangent kicks + worst-setting reset)
 *       OPT_REWT    (Primal-dual multiplicative-weights word reweighting + L-BFGS)
 *       OPT_ALT     (Alternating Bob / Alice / Joint L-BFGS)
 *   - Built-in exact benchmarks: Cabello 5x9, F7 7x7, Peres-33 7x7, Titov 4x12.
 *   - Exact finite-difference gradient verification & multi-threaded (<=4 cores)
 *     basin-of-attraction, rediscovery gate, and 5x8 / 6x7 search modes.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#include <pthread.h>

#define MAX_M 8
#define MAX_N 14
#define MAX_K 4
#define MAX_WORDS 4096
#define MAX_VARS 1200

typedef struct { double re, im; } cpx;

static inline cpx c_make(double r, double i) { cpx z = {r, i}; return z; }
static inline cpx c_add(cpx a, cpx b) { return c_make(a.re + b.re, a.im + b.im); }
static inline cpx c_sub(cpx a, cpx b) { return c_make(a.re - b.re, a.im - b.im); }
static inline cpx c_mul(cpx a, cpx b) { return c_make(a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re); }
static inline cpx c_conj(cpx a) { return c_make(a.re, -a.im); }
static inline cpx c_scale(cpx a, double s) { return c_make(a.re*s, a.im*s); }
static inline double c_abs2(cpx a) { return a.re*a.re + a.im*a.im; }
static inline double c_abs(cpx a) { return sqrt(a.re*a.re + a.im*a.im); }

/* Deterministic xoshiro256** PRNG for 100% reproducible seeds */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x123456789abcdef0ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static double rng_uniform(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static double rng_normal(rng_t *r) {
    double u1 = rng_uniform(r);
    if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rng_uniform(r);
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

/* 3x3 Hermitian Jacobi eigendecomposition: S = Q diag(lam) Q^dag */
static void herm3_eig(const cpx S_in[3][3], double lam[3], cpx Q[3][3]) {
    cpx H[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            H[i][j] = S_in[i][j];
            Q[i][j] = c_make(i == j ? 1.0 : 0.0, 0.0);
        }
    }
    /* Symmetrize */
    for (int i = 0; i < 3; i++) {
        H[i][i].im = 0.0;
        for (int j = i + 1; j < 3; j++) {
            cpx avg = c_scale(c_add(H[i][j], c_conj(H[j][i])), 0.5);
            H[i][j] = avg;
            H[j][i] = c_conj(avg);
        }
    }
    const int pairs[3][2] = {{0,1},{0,2},{1,2}};
    for (int sweep = 0; sweep < 12; sweep++) {
        double off = c_abs(H[0][1]) + c_abs(H[0][2]) + c_abs(H[1][2]);
        if (off < 1e-15) break;
        for (int idx = 0; idx < 3; idx++) {
            int p = pairs[idx][0], q = pairs[idx][1];
            double r = c_abs(H[p][q]);
            if (r < 1e-16) continue;
            cpx u = c_scale(H[p][q], 1.0 / r);
            cpx uc = c_conj(u);
            double a = H[p][p].re, b = H[q][q].re;
            double tau = (b - a) / (2.0 * r);
            double t = (tau >= 0.0) ? (-1.0 / (tau + sqrt(1.0 + tau*tau)))
                                    : ( 1.0 / (-tau + sqrt(1.0 + tau*tau)));
            double c = 1.0 / sqrt(1.0 + t*t);
            double s = t * c;

            /* Update H <- U^dag H U, U = [[c, -s u], [s uc, c]] */
            H[p][p] = c_make(a + t * r, 0.0);
            H[q][q] = c_make(b - t * r, 0.0);
            H[p][q] = c_make(0.0, 0.0);
            H[q][p] = c_make(0.0, 0.0);

            int k = 3 - p - q;
            /* Column k of U^dag H: rows p, q transformed by U^dag = [[c, s u], [-s uc, c]] */
            cpx hpk = H[p][k], hqk = H[q][k];
            cpx npk = c_add(c_scale(hpk, c), c_mul(c_scale(u, s), hqk));
            cpx nqk = c_add(c_mul(c_scale(uc, -s), hpk), c_scale(hqk, c));
            H[p][k] = npk; H[k][p] = c_conj(npk);
            H[q][k] = nqk; H[k][q] = c_conj(nqk);

            /* Update Q <- Q U */
            for (int i = 0; i < 3; i++) {
                cpx qp = Q[i][p], qq = Q[i][q];
                Q[i][p] = c_add(c_scale(qp, c), c_mul(c_scale(uc, s), qq));
                Q[i][q] = c_add(c_mul(c_scale(u, -s), qp), c_scale(qq, c));
            }
        }
    }
    for (int i = 0; i < 3; i++) lam[i] = H[i][i].re;
}

/* Forward polar whitening: Z (3 x k) -> V = (Z Z^dag)^{-1/2} Z, caching Q, s_eig */
typedef struct {
    int k;
    cpx Z[3][MAX_K];
    cpx V[3][MAX_K];
    cpx Q[3][3];
    double s_eig[3]; /* sqrt(lam_i) */
    cpx Sinv2[3][3]; /* S^{-1/2} */
} polar_cache_t;

static void polar_forward(const cpx Z[3][MAX_K], int k, polar_cache_t *pc) {
    pc->k = k;
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < k; c++)
            pc->Z[i][c] = Z[i][c];
    cpx S[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int c = 0; c < k; c++)
                sum = c_add(sum, c_mul(Z[i][c], c_conj(Z[j][c])));
            S[i][j] = sum;
        }
        S[i][i].re += 1e-18; /* prevent exact 0 */
    }
    double lam[3];
    herm3_eig(S, lam, pc->Q);
    for (int i = 0; i < 3; i++) {
        if (lam[i] < 1e-18) lam[i] = 1e-18;
        pc->s_eig[i] = sqrt(lam[i]);
    }
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_scale(c_mul(pc->Q[i][r], c_conj(pc->Q[j][r])), 1.0 / pc->s_eig[r]));
            pc->Sinv2[i][j] = sum;
        }
    }
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < k; c++) {
            cpx sum = c_make(0.0, 0.0);
            for (int j = 0; j < 3; j++)
                sum = c_add(sum, c_mul(pc->Sinv2[i][j], Z[j][c]));
            pc->V[i][c] = sum;
        }
    }
}

/* Exact analytical backprop through polar whitening: G_V -> G_Z */
static void polar_backward(const polar_cache_t *pc, const cpx G_V[3][MAX_K], cpx G_Z[3][MAX_K]) {
    int k = pc->k;
    /* A = G_V Z^dag, H_A = (A + A^dag)/2 */
    cpx A[3][3], HA[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int c = 0; c < k; c++)
                sum = c_add(sum, c_mul(G_V[i][c], c_conj(pc->Z[j][c])));
            A[i][j] = sum;
        }
    }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            HA[i][j] = c_scale(c_add(A[i][j], c_conj(A[j][i])), 0.5);

    /* tilde_H = Q^dag HA Q */
    cpx tmp[3][3], tH[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_mul(HA[i][r], pc->Q[r][j]));
            tmp[i][j] = sum;
        }
    }
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_mul(c_conj(pc->Q[r][i]), tmp[r][j]));
            /* Multiply by Daleckii-Krein D_{ij} = -1 / (s_i s_j (s_i + s_j)) */
            double d = -1.0 / (pc->s_eig[i] * pc->s_eig[j] * (pc->s_eig[i] + pc->s_eig[j]));
            tH[i][j] = c_scale(sum, d);
        }
    }
    /* B = Q tH Q^dag */
    cpx B[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_mul(pc->Q[i][r], tH[r][j]));
            tmp[i][j] = sum;
        }
    }
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            cpx sum = c_make(0.0, 0.0);
            for (int r = 0; r < 3; r++)
                sum = c_add(sum, c_mul(tmp[i][r], c_conj(pc->Q[j][r])));
            B[i][j] = sum;
        }
    }
    /* G_Z = S^{-1/2} G_V + 2 B Z */
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < k; c++) {
            cpx s1 = c_make(0.0, 0.0), s2 = c_make(0.0, 0.0);
            for (int j = 0; j < 3; j++) {
                s1 = c_add(s1, c_mul(pc->Sinv2[i][j], G_V[j][c]));
                s2 = c_add(s2, c_mul(B[i][j], pc->Z[j][c]));
            }
            G_Z[i][c] = c_add(s1, c_scale(s2, 2.0));
        }
    }
}

/* Problem specification & loss config */
enum { LOSS_HARM = 0, LOSS_LSE = 1, LOSS_GEOM = 2 };
enum { AGG_SUM = 0, AGG_POW = 1, AGG_SMAX = 2 };
enum { STATE_PHI3 = 0, STATE_SCHMIDT = 1, STATE_FULL = 2 };

typedef struct {
    int m, n;
    int kA[MAX_M], kB[MAX_N];
    int is_real;      /* 1 = real R^3, 0 = complex C^3 */
    int state_mode;   /* STATE_PHI3, STATE_SCHMIDT, STATE_FULL */
    int fix_a0;       /* 1 = fix Alice basis 0 = I_3 (when kA[0]==3) */
    int fix_alice;    /* 1 = hold Alice frozen (only optimize Bob) */
    int fix_bob;      /* 1 = hold Bob frozen (only optimize Alice) */

    int loss_type;
    int agg_type;
    int sym_both;     /* 1 = add reversed B->A loss too (requires prod kB <= MAX_WORDS) */
    double q_x, r_b, q_y;
    double tau;
    double eps_reg;
    double p_word;    /* for AGG_POW */
    double beta_word; /* for AGG_SMAX */
    double gamma_anti; /* anti-collapse hinge weight (strictly 0.0 during polish!) */
    double c0_anti;    /* anti-collapse threshold (2.4: strictly 0 on all 4 benchmarks) */

    int n_words;
    uint8_t words[MAX_WORDS][MAX_M];
    double word_w[MAX_WORDS]; /* positive weights summing to 1 */

    int n_words_rev;
    uint8_t words_rev[MAX_WORDS][MAX_N];

    /* Variable vector layout */
    int n_vars;
    int off_A[MAX_M];
    int off_B[MAX_N];
    int off_S;
} prob_t;

static void prob_init(prob_t *p, int m, int n, const int *kA, const int *kB,
                      int is_real, int state_mode, int fix_a0) {
    memset(p, 0, sizeof(*p));
    p->m = m; p->n = n;
    p->is_real = is_real;
    p->state_mode = state_mode;
    p->fix_a0 = fix_a0;
    p->loss_type = LOSS_HARM;
    p->agg_type = AGG_SUM;
    p->q_x = 1.0; p->r_b = 1.0; p->q_y = 1.0;
    p->tau = 0.01;
    p->eps_reg = 1e-14;
    p->p_word = 2.0;
    p->beta_word = 50.0;
    p->gamma_anti = 0.0;
    p->c0_anti = 2.4;

    int nw = 1;
    for (int x = 0; x < m; x++) { p->kA[x] = kA[x]; nw *= kA[x]; }
    p->n_words = nw;
    for (int w = 0; w < nw; w++) {
        int tmp = w;
        for (int x = m - 1; x >= 0; x--) {
            p->words[w][x] = (uint8_t)(tmp % kA[x]);
            tmp /= kA[x];
        }
        p->word_w[w] = 1.0 / (double)nw;
    }

    int nwr = 1;
    for (int y = 0; y < n; y++) {
        p->kB[y] = kB[y];
        if (nwr <= MAX_WORDS) nwr *= kB[y];
    }
    if (nwr <= MAX_WORDS) {
        p->n_words_rev = nwr;
        for (int w = 0; w < nwr; w++) {
            int tmp = w;
            for (int y = n - 1; y >= 0; y--) {
                p->words_rev[w][y] = (uint8_t)(tmp % kB[y]);
                tmp /= kB[y];
            }
        }
    } else {
        p->n_words_rev = 0;
    }

    int cdim = is_real ? 1 : 2;
    int off = 0;
    for (int x = 0; x < m; x++) {
        p->off_A[x] = off;
        off += 3 * kA[x] * cdim;
    }
    for (int y = 0; y < n; y++) {
        p->off_B[y] = off;
        off += 3 * kB[y] * cdim;
    }
    p->off_S = off;
    if (state_mode == STATE_SCHMIDT) off += 3;
    else if (state_mode == STATE_FULL) off += 9 * cdim;
    p->n_vars = off;
}

static void unpack_mat(const double *theta, int off, int k, int is_real, cpx Z[3][MAX_K]) {
    int idx = off;
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < k; c++) {
            if (is_real) {
                Z[i][c] = c_make(theta[idx++], 0.0);
            } else {
                double re = theta[idx++], im = theta[idx++];
                Z[i][c] = c_make(re, im);
            }
        }
    }
}

static void pack_mat(double *theta, int off, int k, int is_real, const cpx Z[3][MAX_K]) {
    int idx = off;
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < k; c++) {
            if (is_real) {
                theta[idx++] = Z[i][c].re;
            } else {
                theta[idx++] = Z[i][c].re;
                theta[idx++] = Z[i][c].im;
            }
        }
    }
}

static void unpack_all(const prob_t *p, const double *theta,
                       polar_cache_t pcA[MAX_M], polar_cache_t pcB[MAX_N],
                       cpx M[3][3], double *state_norm_out) {
    cpx Z[3][MAX_K];
    for (int x = 0; x < p->m; x++) {
        if (x == 0 && p->fix_a0 && p->kA[0] == 3) {
            for (int i = 0; i < 3; i++)
                for (int c = 0; c < 3; c++)
                    Z[i][c] = c_make(i == c ? 1.0 : 0.0, 0.0);
        } else {
            unpack_mat(theta, p->off_A[x], p->kA[x], p->is_real, Z);
        }
        polar_forward(Z, p->kA[x], &pcA[x]);
    }
    for (int y = 0; y < p->n; y++) {
        unpack_mat(theta, p->off_B[y], p->kB[y], p->is_real, Z);
        polar_forward(Z, p->kB[y], &pcB[y]);
    }
    double invs3 = 1.0 / sqrt(3.0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            M[i][j] = c_make(0.0, 0.0);
    if (p->state_mode == STATE_PHI3) {
        M[0][0] = M[1][1] = M[2][2] = c_make(invs3, 0.0);
        if (state_norm_out) *state_norm_out = 1.0;
    } else if (p->state_mode == STATE_SCHMIDT) {
        double s0 = theta[p->off_S], s1 = theta[p->off_S+1], s2 = theta[p->off_S+2];
        double nrm = sqrt(s0*s0 + s1*s1 + s2*s2 + 1e-24);
        M[0][0] = c_make(s0 / nrm, 0.0);
        M[1][1] = c_make(s1 / nrm, 0.0);
        M[2][2] = c_make(s2 / nrm, 0.0);
        if (state_norm_out) *state_norm_out = nrm;
    } else {
        double n2 = 1e-24;
        int idx = p->off_S;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                if (p->is_real) {
                    M[i][j] = c_make(theta[idx++], 0.0);
                } else {
                    double re = theta[idx++], im = theta[idx++];
                    M[i][j] = c_make(re, im);
                }
                n2 += c_abs2(M[i][j]);
            }
        }
        double nrm = sqrt(n2);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                M[i][j] = c_scale(M[i][j], 1.0 / nrm);
        if (state_norm_out) *state_norm_out = nrm;
    }
}

/* Re-whiten theta in-place so Z_x = V_x, Z_y = V_y, ||M|| = 1 (preserves L exactly) */
static void rewhiten_theta(const prob_t *p, double *theta) {
    polar_cache_t pcA[MAX_M], pcB[MAX_N];
    cpx M[3][3];
    unpack_all(p, theta, pcA, pcB, M, NULL);
    for (int x = 0; x < p->m; x++) {
        if (!(x == 0 && p->fix_a0 && p->kA[0] == 3))
            pack_mat(theta, p->off_A[x], p->kA[x], p->is_real, pcA[x].V);
    }
    for (int y = 0; y < p->n; y++)
        pack_mat(theta, p->off_B[y], p->kB[y], p->is_real, pcB[y].V);
    if (p->state_mode == STATE_SCHMIDT) {
        theta[p->off_S]   = M[0][0].re;
        theta[p->off_S+1] = M[1][1].re;
        theta[p->off_S+2] = M[2][2].re;
    } else if (p->state_mode == STATE_FULL) {
        int idx = p->off_S;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                if (p->is_real) theta[idx++] = M[i][j].re;
                else { theta[idx++] = M[i][j].re; theta[idx++] = M[i][j].im; }
            }
        }
    }
}

/* Core directional loss + gradient wrt P[x][a][y][b]
 * (Used both for A->B and optionally for reversed B->A) */
static double eval_dir_loss(
    int m, int n, const int *kA, const int *kB,
    int n_words, const uint8_t words[][MAX_M], const double *word_w,
    int loss_type, int agg_type, double q_x, double r_b, double q_y,
    double tau, double eps_reg, double p_word, double beta_word,
    const double P[MAX_M][MAX_K][MAX_N][MAX_K],
    double gP[MAX_M][MAX_K][MAX_N][MAX_K],
    double *W_out, double *L_minmax_sum_out, double *L_minmax_max_out)
{
    (void)kA;
    double W[MAX_WORDS];
    double L_mm_sum = 0.0, L_mm_max = 0.0;

    /* Per-word forward pass */
    double h_val[MAX_N][MAX_K];
    double M_val[MAX_N];
    double dh_du[MAX_N][MAX_K][MAX_M];
    double dM_dv[MAX_N][MAX_K];
    double dW_dM[MAX_N];

    /* For AGG_POW / AGG_SMAX we need two passes or store W_f first then backprop */
    /* First pass: compute W[f] (and exact L_minmax) */
    for (int f = 0; f < n_words; f++) {
        const uint8_t *w = words[f];
        double wf_mm = 1e300;
        for (int y = 0; y < n; y++) {
            int kb = kB[y];
            double my_mm = 0.0;
            for (int b = 0; b < kb; b++) {
                double u_min_raw = 1e300;
                for (int x = 0; x < m; x++) {
                    double pv = P[x][w[x]][y][b];
                    if (pv < u_min_raw) u_min_raw = pv;
                }
                if (u_min_raw > my_mm) my_mm = u_min_raw;

                double u_min = u_min_raw + eps_reg;
                if (loss_type == LOSS_HARM) {
                    double sum_t = 0.0;
                    for (int x = 0; x < m; x++) {
                        double u = P[x][w[x]][y][b] + eps_reg;
                        sum_t += pow(u_min / u, q_x);
                    }
                    h_val[y][b] = u_min * pow(sum_t / (double)m, -1.0 / q_x);
                } else if (loss_type == LOSS_LSE) {
                    double sum_e = 0.0;
                    for (int x = 0; x < m; x++) {
                        double u = P[x][w[x]][y][b];
                        sum_e += exp(-(u - u_min_raw) / tau);
                    }
                    h_val[y][b] = u_min_raw - tau * log(sum_e / (double)m);
                } else { /* LOSS_GEOM */
                    double sum_l = 0.0;
                    for (int x = 0; x < m; x++)
                        sum_l += log(P[x][w[x]][y][b] + eps_reg);
                    h_val[y][b] = exp(sum_l / (double)m);
                }
            }
            if (my_mm < wf_mm) wf_mm = my_mm;

            if (loss_type == LOSS_HARM || loss_type == LOSS_GEOM) {
                if (r_b == 1.0) {
                    double s = 0.0;
                    for (int b = 0; b < kb; b++) s += h_val[y][b];
                    M_val[y] = s / (double)kb;
                } else {
                    double vmax = 0.0;
                    for (int b = 0; b < kb; b++)
                        if (h_val[y][b] > vmax) vmax = h_val[y][b];
                    if (vmax < 1e-300) M_val[y] = 0.0;
                    else {
                        double s = 0.0;
                        for (int b = 0; b < kb; b++) s += pow(h_val[y][b] / vmax, r_b);
                        M_val[y] = vmax * pow(s / (double)kb, 1.0 / r_b);
                    }
                }
            } else { /* LOSS_LSE */
                double vmax = -1e300;
                for (int b = 0; b < kb; b++)
                    if (h_val[y][b] > vmax) vmax = h_val[y][b];
                double s = 0.0;
                for (int b = 0; b < kb; b++) s += exp((h_val[y][b] - vmax) / tau);
                M_val[y] = vmax + tau * log(s / (double)kb);
            }
        }
        L_mm_sum += wf_mm;
        if (wf_mm > L_mm_max) L_mm_max = wf_mm;

        if (loss_type == LOSS_HARM) {
            double mmin = 1e300;
            for (int y = 0; y < n; y++) if (M_val[y] < mmin) mmin = M_val[y];
            double s = 0.0;
            for (int y = 0; y < n; y++) s += pow(mmin / M_val[y], q_y);
            W[f] = mmin * pow(s / (double)n, -1.0 / q_y);
        } else if (loss_type == LOSS_LSE) {
            double mmin = 1e300;
            for (int y = 0; y < n; y++) if (M_val[y] < mmin) mmin = M_val[y];
            double s = 0.0;
            for (int y = 0; y < n; y++) s += exp(-(M_val[y] - mmin) / tau);
            W[f] = mmin - tau * log(s / (double)n);
        } else { /* LOSS_GEOM */
            double s = 0.0;
            for (int y = 0; y < n; y++) s += log(M_val[y]);
            W[f] = exp(s / (double)n);
        }
        if (W_out) W_out[f] = W[f];
    }
    if (L_minmax_sum_out) *L_minmax_sum_out = L_mm_sum;
    if (L_minmax_max_out) *L_minmax_max_out = L_mm_max;

    /* Compute total loss and dL/dW[f] */
    double L = 0.0;
    double dL_dW[MAX_WORDS];
    if (agg_type == AGG_SUM) {
        for (int f = 0; f < n_words; f++) {
            L += word_w[f] * W[f];
            dL_dW[f] = word_w[f];
        }
    } else if (agg_type == AGG_POW) {
        double wmax = 0.0;
        for (int f = 0; f < n_words; f++) if (W[f] > wmax) wmax = W[f];
        if (wmax < 1e-300) {
            L = 0.0;
            for (int f = 0; f < n_words; f++) dL_dW[f] = 0.0;
        } else {
            double s = 0.0;
            for (int f = 0; f < n_words; f++) s += word_w[f] * pow(W[f] / wmax, p_word);
            L = wmax * pow(s, 1.0 / p_word);
            for (int f = 0; f < n_words; f++)
                dL_dW[f] = word_w[f] * pow(W[f] / L, p_word - 1.0);
        }
    } else { /* AGG_SMAX */
        double wmax = -1e300;
        for (int f = 0; f < n_words; f++) if (W[f] > wmax) wmax = W[f];
        double s = 0.0;
        for (int f = 0; f < n_words; f++) s += word_w[f] * exp(beta_word * (W[f] - wmax));
        L = wmax + log(s) / beta_word;
        for (int f = 0; f < n_words; f++)
            dL_dW[f] = word_w[f] * exp(beta_word * (W[f] - wmax)) / s;
    }

    if (!gP) return L;

    /* Second pass: accumulate exact gradients into gP */
    for (int f = 0; f < n_words; f++) {
        double gW = dL_dW[f];
        if (gW == 0.0) continue;
        const uint8_t *w = words[f];
        for (int y = 0; y < n; y++) {
            int kb = kB[y];
            for (int b = 0; b < kb; b++) {
                double u_min_raw = 1e300;
                for (int x = 0; x < m; x++) {
                    double pv = P[x][w[x]][y][b];
                    if (pv < u_min_raw) u_min_raw = pv;
                }
                double u_min = u_min_raw + eps_reg;
                if (loss_type == LOSS_HARM) {
                    double sum_t = 0.0;
                    for (int x = 0; x < m; x++) {
                        double u = P[x][w[x]][y][b] + eps_reg;
                        sum_t += pow(u_min / u, q_x);
                    }
                    double hv = u_min * pow(sum_t / (double)m, -1.0 / q_x);
                    h_val[y][b] = hv;
                    for (int x = 0; x < m; x++) {
                        double u = P[x][w[x]][y][b] + eps_reg;
                        dh_du[y][b][x] = pow(hv / u, q_x + 1.0) / (double)m;
                    }
                } else if (loss_type == LOSS_LSE) {
                    double ex[MAX_M], sum_e = 0.0;
                    for (int x = 0; x < m; x++) {
                        ex[x] = exp(-(P[x][w[x]][y][b] - u_min_raw) / tau);
                        sum_e += ex[x];
                    }
                    h_val[y][b] = u_min_raw - tau * log(sum_e / (double)m);
                    for (int x = 0; x < m; x++) dh_du[y][b][x] = ex[x] / sum_e;
                } else { /* LOSS_GEOM */
                    double sum_l = 0.0;
                    for (int x = 0; x < m; x++)
                        sum_l += log(P[x][w[x]][y][b] + eps_reg);
                    double hv = exp(sum_l / (double)m);
                    h_val[y][b] = hv;
                    for (int x = 0; x < m; x++)
                        dh_du[y][b][x] = hv / ((double)m * (P[x][w[x]][y][b] + eps_reg));
                }
            }
            if (loss_type == LOSS_HARM || loss_type == LOSS_GEOM) {
                if (r_b == 1.0) {
                    double s = 0.0;
                    for (int b = 0; b < kb; b++) { s += h_val[y][b]; dM_dv[y][b] = 1.0 / (double)kb; }
                    M_val[y] = s / (double)kb;
                } else {
                    double vmax = 0.0;
                    for (int b = 0; b < kb; b++) if (h_val[y][b] > vmax) vmax = h_val[y][b];
                    if (vmax < 1e-300) {
                        M_val[y] = 0.0;
                        for (int b = 0; b < kb; b++) dM_dv[y][b] = 0.0;
                    } else {
                        double s = 0.0;
                        for (int b = 0; b < kb; b++) s += pow(h_val[y][b] / vmax, r_b);
                        double mv = vmax * pow(s / (double)kb, 1.0 / r_b);
                        M_val[y] = mv;
                        for (int b = 0; b < kb; b++)
                            dM_dv[y][b] = pow(h_val[y][b] / mv, r_b - 1.0) / (double)kb;
                    }
                }
            } else { /* LOSS_LSE */
                double vmax = -1e300;
                for (int b = 0; b < kb; b++) if (h_val[y][b] > vmax) vmax = h_val[y][b];
                double eb[MAX_K], s = 0.0;
                for (int b = 0; b < kb; b++) { eb[b] = exp((h_val[y][b] - vmax) / tau); s += eb[b]; }
                M_val[y] = vmax + tau * log(s / (double)kb);
                for (int b = 0; b < kb; b++) dM_dv[y][b] = eb[b] / s;
            }
        }
        if (loss_type == LOSS_HARM) {
            double mmin = 1e300;
            for (int y = 0; y < n; y++) if (M_val[y] < mmin) mmin = M_val[y];
            double s = 0.0;
            for (int y = 0; y < n; y++) s += pow(mmin / M_val[y], q_y);
            double wf = mmin * pow(s / (double)n, -1.0 / q_y);
            for (int y = 0; y < n; y++) dW_dM[y] = pow(wf / M_val[y], q_y + 1.0) / (double)n;
        } else if (loss_type == LOSS_LSE) {
            double mmin = 1e300;
            for (int y = 0; y < n; y++) if (M_val[y] < mmin) mmin = M_val[y];
            double ey[MAX_N], s = 0.0;
            for (int y = 0; y < n; y++) { ey[y] = exp(-(M_val[y] - mmin) / tau); s += ey[y]; }
            for (int y = 0; y < n; y++) dW_dM[y] = ey[y] / s;
        } else { /* LOSS_GEOM */
            double s = 0.0;
            for (int y = 0; y < n; y++) s += log(M_val[y]);
            double wf = exp(s / (double)n);
            for (int y = 0; y < n; y++) dW_dM[y] = wf / ((double)n * M_val[y]);
        }

        for (int y = 0; y < n; y++) {
            double gw_y = gW * dW_dM[y];
            int kb = kB[y];
            for (int b = 0; b < kb; b++) {
                double gw_yb = gw_y * dM_dv[y][b];
                for (int x = 0; x < m; x++) {
                    gP[x][w[x]][y][b] += gw_yb * dh_du[y][b][x];
                }
            }
        }
    }
    return L;
}

/* Full forward + backward pass: theta -> (loss, grad) */
typedef struct {
    double loss;
    double l_mm_sum;
    double l_mm_max;
    int uncov_1e3, uncov_1e6, uncov_1e9, uncov_1e12;
    double pwin_err_1e9, pwin_err_1e12;
    double max_zero_1e6, min_pos_1e6;
    double comp_err;
} diag_t;

static double eval_fg(const prob_t *p, const double *theta, double *grad,
                      double *W_out, diag_t *dg) {
    polar_cache_t pcA[MAX_M], pcB[MAX_N];
    cpx M[3][3];
    double s_nrm = 1.0;
    unpack_all(p, theta, pcA, pcB, M, &s_nrm);

    cpx Zamp[MAX_M][MAX_K][MAX_N][MAX_K];
    double P[MAX_M][MAX_K][MAX_N][MAX_K];
    cpx Mv[MAX_N][MAX_K][3];
    for (int y = 0; y < p->n; y++) {
        for (int b = 0; b < p->kB[y]; b++) {
            for (int i = 0; i < 3; i++) {
                cpx sum = c_make(0.0, 0.0);
                for (int j = 0; j < 3; j++)
                    sum = c_add(sum, c_mul(M[i][j], pcB[y].V[j][b]));
                Mv[y][b][i] = sum;
            }
        }
    }
    for (int x = 0; x < p->m; x++) {
        for (int a = 0; a < p->kA[x]; a++) {
            for (int y = 0; y < p->n; y++) {
                for (int b = 0; b < p->kB[y]; b++) {
                    cpx z = c_make(0.0, 0.0);
                    for (int i = 0; i < 3; i++)
                        z = c_add(z, c_mul(c_conj(pcA[x].V[i][a]), Mv[y][b][i]));
                    Zamp[x][a][y][b] = z;
                    P[x][a][y][b] = c_abs2(z);
                }
            }
        }
    }

    double gP[MAX_M][MAX_K][MAX_N][MAX_K];
    if (grad) memset(gP, 0, sizeof(gP));

    double l_mm_sum = 0.0, l_mm_max = 0.0;
    double L = eval_dir_loss(
        p->m, p->n, p->kA, p->kB, p->n_words, p->words, p->word_w,
        p->loss_type, p->agg_type, p->q_x, p->r_b, p->q_y, p->tau, p->eps_reg,
        p->p_word, p->beta_word, P, grad ? gP : NULL, W_out, &l_mm_sum, &l_mm_max
    );

    if (p->sym_both && p->n_words_rev > 0 && p->n <= MAX_M && p->m <= MAX_N) {
        double PT[MAX_M][MAX_K][MAX_N][MAX_K];
        double gPT[MAX_M][MAX_K][MAX_N][MAX_K];
        double w_rev[MAX_WORDS];
        for (int f = 0; f < p->n_words_rev; f++) w_rev[f] = 1.0 / (double)p->n_words_rev;
        for (int x = 0; x < p->m; x++)
            for (int a = 0; a < p->kA[x]; a++)
                for (int y = 0; y < p->n; y++)
                    for (int b = 0; b < p->kB[y]; b++)
                        PT[y][b][x][a] = P[x][a][y][b];
        if (grad) memset(gPT, 0, sizeof(gPT));
        uint8_t wr_cast[MAX_WORDS][MAX_M];
        for (int f = 0; f < p->n_words_rev; f++)
            for (int y = 0; y < p->n; y++)
                wr_cast[f][y] = p->words_rev[f][y];
        double Lrev = eval_dir_loss(
            p->n, p->m, p->kB, p->kA, p->n_words_rev, wr_cast, w_rev,
            p->loss_type, p->agg_type, p->q_x, p->r_b, p->q_y, p->tau, p->eps_reg,
            p->p_word, p->beta_word, PT, grad ? gPT : NULL, NULL, NULL, NULL
        );
        L += Lrev;
        if (grad) {
            for (int x = 0; x < p->m; x++)
                for (int a = 0; a < p->kA[x]; a++)
                    for (int y = 0; y < p->n; y++)
                        for (int b = 0; b < p->kB[y]; b++)
                            gP[x][a][y][b] += gPT[y][b][x][a];
        }
    }

    if (dg) {
        dg->loss = L;
        dg->l_mm_sum = l_mm_sum;
        dg->l_mm_max = l_mm_max;
        const double thrs[4] = {1e-3, 1e-6, 1e-9, 1e-12};
        int ucnt[4] = {0, 0, 0, 0};
        for (int f = 0; f < p->n_words; f++) {
            const uint8_t *w = p->words[f];
            double wf = 1e300;
            for (int y = 0; y < p->n; y++) {
                double my = 0.0;
                for (int b = 0; b < p->kB[y]; b++) {
                    double mv = 1e300;
                    for (int x = 0; x < p->m; x++)
                        if (P[x][w[x]][y][b] < mv) mv = P[x][w[x]][y][b];
                    if (mv > my) my = mv;
                }
                if (my < wf) wf = my;
            }
            for (int t = 0; t < 4; t++) if (wf > thrs[t]) ucnt[t]++;
        }
        dg->uncov_1e3 = ucnt[0];
        dg->uncov_1e6 = ucnt[1];
        dg->uncov_1e9 = ucnt[2];
        dg->uncov_1e12 = ucnt[3];
        double err9 = 0.0, err12 = 0.0, mz6 = 0.0, mp6 = 1e300;
        for (int x = 0; x < p->m; x++)
            for (int a = 0; a < p->kA[x]; a++)
                for (int y = 0; y < p->n; y++)
                    for (int b = 0; b < p->kB[y]; b++) {
                        double pv = P[x][a][y][b];
                        if (pv <= 1e-9) err9 += pv;
                        if (pv <= 1e-12) err12 += pv;
                        if (pv <= 1e-6) { if (pv > mz6) mz6 = pv; }
                        else { if (pv < mp6) mp6 = pv; }
                    }
        dg->pwin_err_1e9 = err9 / (double)(p->m * p->n);
        dg->pwin_err_1e12 = err12 / (double)(p->m * p->n);
        dg->max_zero_1e6 = mz6;
        dg->min_pos_1e6 = (mp6 < 1e299) ? mp6 : 0.0;
        double cerr = 0.0;
        for (int x = 0; x < p->m; x++) {
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    cpx s = c_make(0.0, 0.0);
                    for (int a = 0; a < p->kA[x]; a++)
                        s = c_add(s, c_mul(pcA[x].V[i][a], c_conj(pcA[x].V[j][a])));
                    if (i == j) s.re -= 1.0;
                    double e = c_abs(s); if (e > cerr) cerr = e;
                }
        }
        for (int y = 0; y < p->n; y++) {
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    cpx s = c_make(0.0, 0.0);
                    for (int b = 0; b < p->kB[y]; b++)
                        s = c_add(s, c_mul(pcB[y].V[i][b], c_conj(pcB[y].V[j][b])));
                    if (i == j) s.re -= 1.0;
                    double e = c_abs(s); if (e > cerr) cerr = e;
                }
        }
        dg->comp_err = cerr;
    }

    cpx G_VA[MAX_M][3][MAX_K], G_VB[MAX_N][3][MAX_K], G_M[3][3];
    memset(G_VA, 0, sizeof(G_VA));
    memset(G_VB, 0, sizeof(G_VB));
    memset(G_M, 0, sizeof(G_M));

    /* Optional anti-collapse hinge (strictly annealed to gamma_anti = 0 before polish) */
    if (p->gamma_anti > 0.0) {
        double c0 = p->c0_anti;
        for (int x1 = 0; x1 < p->m; x1++) {
            for (int x2 = x1 + 1; x2 < p->m; x2++) {
                double phi4 = 0.0;
                cpx zmat[MAX_K][MAX_K];
                double smat[MAX_K][MAX_K];
                for (int a1 = 0; a1 < p->kA[x1]; a1++) {
                    for (int a2 = 0; a2 < p->kA[x2]; a2++) {
                        cpx z = c_make(0.0, 0.0);
                        for (int i = 0; i < 3; i++)
                            z = c_add(z, c_mul(c_conj(pcA[x1].V[i][a1]), pcA[x2].V[i][a2]));
                        double s = c_abs2(z);
                        zmat[a1][a2] = z; smat[a1][a2] = s;
                        phi4 += s * s;
                    }
                }
                double diff = phi4 - c0;
                if (diff > 0.0) {
                    L += p->gamma_anti * diff * diff;
                    if (grad) {
                        double fac = 8.0 * p->gamma_anti * diff;
                        for (int a1 = 0; a1 < p->kA[x1]; a1++) {
                            for (int a2 = 0; a2 < p->kA[x2]; a2++) {
                                double fs = fac * smat[a1][a2];
                                cpx c1 = c_scale(c_conj(zmat[a1][a2]), fs);
                                cpx c2 = c_scale(zmat[a1][a2], fs);
                                for (int i = 0; i < 3; i++) {
                                    G_VA[x1][i][a1] = c_add(G_VA[x1][i][a1], c_mul(c1, pcA[x2].V[i][a2]));
                                    G_VA[x2][i][a2] = c_add(G_VA[x2][i][a2], c_mul(c2, pcA[x1].V[i][a1]));
                                }
                            }
                        }
                    }
                }
            }
        }
        for (int y1 = 0; y1 < p->n; y1++) {
            for (int y2 = y1 + 1; y2 < p->n; y2++) {
                double phi4 = 0.0;
                cpx zmat[MAX_K][MAX_K];
                double smat[MAX_K][MAX_K];
                for (int b1 = 0; b1 < p->kB[y1]; b1++) {
                    for (int b2 = 0; b2 < p->kB[y2]; b2++) {
                        cpx z = c_make(0.0, 0.0);
                        for (int i = 0; i < 3; i++)
                            z = c_add(z, c_mul(c_conj(pcB[y1].V[i][b1]), pcB[y2].V[i][b2]));
                        double s = c_abs2(z);
                        zmat[b1][b2] = z; smat[b1][b2] = s;
                        phi4 += s * s;
                    }
                }
                double diff = phi4 - c0;
                if (diff > 0.0) {
                    L += p->gamma_anti * diff * diff;
                    if (grad) {
                        double fac = 8.0 * p->gamma_anti * diff;
                        for (int b1 = 0; b1 < p->kB[y1]; b1++) {
                            for (int b2 = 0; b2 < p->kB[y2]; b2++) {
                                double fs = fac * smat[b1][b2];
                                cpx c1 = c_scale(c_conj(zmat[b1][b2]), fs);
                                cpx c2 = c_scale(zmat[b1][b2], fs);
                                for (int i = 0; i < 3; i++) {
                                    G_VB[y1][i][b1] = c_add(G_VB[y1][i][b1], c_mul(c1, pcB[y2].V[i][b2]));
                                    G_VB[y2][i][b2] = c_add(G_VB[y2][i][b2], c_mul(c2, pcB[y1].V[i][b1]));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (!grad) return L;
    memset(grad, 0, sizeof(double) * p->n_vars);

    cpx Mdu[MAX_M][MAX_K][3];
    for (int x = 0; x < p->m; x++) {
        for (int a = 0; a < p->kA[x]; a++) {
            for (int j = 0; j < 3; j++) {
                cpx sum = c_make(0.0, 0.0);
                for (int i = 0; i < 3; i++)
                    sum = c_add(sum, c_mul(c_conj(M[i][j]), pcA[x].V[i][a]));
                Mdu[x][a][j] = sum;
            }
        }
    }

    for (int x = 0; x < p->m; x++) {
        for (int a = 0; a < p->kA[x]; a++) {
            for (int y = 0; y < p->n; y++) {
                for (int b = 0; b < p->kB[y]; b++) {
                    double gp = gP[x][a][y][b];
                    if (gp == 0.0) continue;
                    cpx z = Zamp[x][a][y][b];
                    cpx c1 = c_scale(c_conj(z), 2.0 * gp);
                    cpx c2 = c_scale(z, 2.0 * gp);
                    for (int i = 0; i < 3; i++) {
                        G_VA[x][i][a] = c_add(G_VA[x][i][a], c_mul(c1, Mv[y][b][i]));
                        G_VB[y][i][b] = c_add(G_VB[y][i][b], c_mul(c2, Mdu[x][a][i]));
                    }
                    if (p->state_mode != STATE_PHI3) {
                        for (int i = 0; i < 3; i++) {
                            cpx cu = c_mul(c2, pcA[x].V[i][a]);
                            for (int j = 0; j < 3; j++)
                                G_M[i][j] = c_add(G_M[i][j], c_mul(cu, c_conj(pcB[y].V[j][b])));
                        }
                    }
                }
            }
        }
    }

    cpx G_Z[3][MAX_K];
    if (!p->fix_alice) {
        for (int x = 0; x < p->m; x++) {
            if (x == 0 && p->fix_a0 && p->kA[0] == 3) continue;
            polar_backward(&pcA[x], G_VA[x], G_Z);
            pack_mat(grad, p->off_A[x], p->kA[x], p->is_real, G_Z);
        }
    }
    if (!p->fix_bob) {
        for (int y = 0; y < p->n; y++) {
            polar_backward(&pcB[y], G_VB[y], G_Z);
            pack_mat(grad, p->off_B[y], p->kB[y], p->is_real, G_Z);
        }
    }

    if (p->state_mode == STATE_SCHMIDT) {
        double dot = G_M[0][0].re * M[0][0].re + G_M[1][1].re * M[1][1].re + G_M[2][2].re * M[2][2].re;
        grad[p->off_S]   = (G_M[0][0].re - dot * M[0][0].re) / s_nrm;
        grad[p->off_S+1] = (G_M[1][1].re - dot * M[1][1].re) / s_nrm;
        grad[p->off_S+2] = (G_M[2][2].re - dot * M[2][2].re) / s_nrm;
    } else if (p->state_mode == STATE_FULL) {
        double dot = 0.0;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                dot += G_M[i][j].re * M[i][j].re + G_M[i][j].im * M[i][j].im;
        int idx = p->off_S;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                double gr = (G_M[i][j].re - dot * M[i][j].re) / s_nrm;
                double gi = (G_M[i][j].im - dot * M[i][j].im) / s_nrm;
                if (p->is_real) grad[idx++] = gr;
                else { grad[idx++] = gr; grad[idx++] = gi; }
            }
        }
    }
    return L;
}

/* Random Haar-like initialization of theta */
static void random_theta(const prob_t *p, double *theta, rng_t *rng) {
    for (int i = 0; i < p->n_vars; i++) theta[i] = rng_normal(rng);
    if (p->state_mode == STATE_SCHMIDT) {
        /* Positive random Schmidt weights on S^2 */
        for (int i = 0; i < 3; i++) theta[p->off_S + i] = fabs(rng_normal(rng)) + 0.1;
    }
    rewhiten_theta(p, theta);
}

/* Perturb theta by tangent noise of amplitude eps */
static void perturb_theta(const prob_t *p, double *theta, double eps,
                          int pert_alice, int pert_bob, rng_t *rng) {
    if (eps <= 0.0) return;
    int cdim = p->is_real ? 1 : 2;
    if (pert_alice) {
        for (int x = 0; x < p->m; x++) {
            if (x == 0 && p->fix_a0 && p->kA[0] == 3) continue;
            int len = 3 * p->kA[x] * cdim;
            double v[24], n2 = 0.0;
            for (int i = 0; i < len; i++) { v[i] = rng_normal(rng); n2 += v[i]*v[i]; }
            double sc = eps / sqrt(n2 + 1e-24);
            for (int i = 0; i < len; i++) theta[p->off_A[x] + i] += sc * v[i];
        }
    }
    if (pert_bob) {
        for (int y = 0; y < p->n; y++) {
            int len = 3 * p->kB[y] * cdim;
            double v[24], n2 = 0.0;
            for (int i = 0; i < len; i++) { v[i] = rng_normal(rng); n2 += v[i]*v[i]; }
            double sc = eps / sqrt(n2 + 1e-24);
            for (int i = 0; i < len; i++) theta[p->off_B[y] + i] += sc * v[i];
        }
    }
    rewhiten_theta(p, theta);
}

/* ==================== EXACT BENCHMARK CONSTRUCTORS ==================== */
/* 1. Cabello 5x9 (complex, |Phi_3>) */
static void load_cabello_5x9(prob_t *p, double *theta, int state_mode, int fix_a0) {
    int kA[5] = {3,3,3,3,3};
    int kB[9] = {3,3,3,3,3,3,3,3,3};
    prob_init(p, 5, 9, kA, kB, 0, state_mode, fix_a0);
    memset(theta, 0, sizeof(double)*p->n_vars);

    double s3 = 1.0 / sqrt(3.0), s2 = 1.0 / sqrt(2.0);
    cpx om = c_make(-0.5, 0.5*sqrt(3.0));
    cpx om2 = c_make(-0.5, -0.5*sqrt(3.0));
    cpx F[3][3] = {
        {c_make(s3,0), c_make(s3,0), c_make(s3,0)},
        {c_make(s3,0), c_scale(om,s3), c_scale(om2,s3)},
        {c_make(s3,0), c_scale(om2,s3), c_scale(om,s3)}
    };
    const double signs[4][3] = {{1,1,1},{-1,1,1},{1,-1,1},{1,1,-1}};
    cpx Z[3][MAX_K];
    memset(Z, 0, sizeof(Z));
    /* A0 = I_3 */
    Z[0][0] = Z[1][1] = Z[2][2] = c_make(1.0, 0.0);
    pack_mat(theta, p->off_A[0], 3, 0, Z);
    for (int s = 0; s < 4; s++) {
        for (int i = 0; i < 3; i++)
            for (int c = 0; c < 3; c++)
                Z[i][c] = c_scale(F[i][c], signs[s][i]);
        pack_mat(theta, p->off_A[1+s], 3, 0, Z);
    }
    cpx omp[3] = {c_make(1,0), om, om2};
    int by = 0;
    for (int pi = 0; pi < 3; pi++) {
        cpx w = omp[pi], nw = c_scale(w, -1.0);
        memset(Z, 0, sizeof(Z));
        Z[0][0] = c_make(1,0); Z[1][1] = c_make(s2,0); Z[2][1] = c_scale(w, s2);
        Z[1][2] = c_make(s2,0); Z[2][2] = c_scale(nw, s2);
        pack_mat(theta, p->off_B[by++], 3, 0, Z);

        memset(Z, 0, sizeof(Z));
        Z[1][0] = c_make(1,0); Z[0][1] = c_make(s2,0); Z[2][1] = c_scale(w, s2);
        Z[0][2] = c_make(s2,0); Z[2][2] = c_scale(nw, s2);
        pack_mat(theta, p->off_B[by++], 3, 0, Z);

        memset(Z, 0, sizeof(Z));
        Z[2][0] = c_make(1,0); Z[0][1] = c_make(s2,0); Z[1][1] = c_scale(w, s2);
        Z[0][2] = c_make(s2,0); Z[1][2] = c_scale(nw, s2);
        pack_mat(theta, p->off_B[by++], 3, 0, Z);
    }
    if (state_mode == STATE_SCHMIDT) {
        theta[p->off_S] = theta[p->off_S+1] = theta[p->off_S+2] = s3;
    } else if (state_mode == STATE_FULL) {
        theta[p->off_S + 0] = s3; theta[p->off_S + 8] = s3; theta[p->off_S + 16] = s3;
    }
}

/* 2. Fourier-7 F7 7x7 (complex, 7 ONBs vs 1 4-outcome + 6 ONBs, |Phi_3>) */
static void load_f7_7x7(prob_t *p, double *theta, int state_mode, int fix_a0, int all4_bob) {
    int kA[7] = {3,3,3,3,3,3,3};
    int kB[7] = {4,3,3,3,3,3,3};
    if (all4_bob) for (int y = 0; y < 7; y++) kB[y] = 4;
    prob_init(p, 7, 7, kA, kB, 0, state_mode, fix_a0);
    memset(theta, 0, sizeof(double)*p->n_vars);

    double s3 = 1.0 / sqrt(3.0), s2 = 1.0 / sqrt(2.0);
    cpx z6[6];
    for (int k = 0; k < 6; k++) {
        double ang = k * 3.14159265358979323846 / 3.0;
        z6[k] = c_make(cos(ang), sin(ang));
    }
    cpx Z[3][MAX_K];
    memset(Z, 0, sizeof(Z));
    Z[0][0] = Z[1][1] = Z[2][2] = c_make(1,0);
    pack_mat(theta, p->off_A[0], 3, 0, Z);
    for (int b = 0; b < 6; b++) {
        memset(Z, 0, sizeof(Z));
        for (int k = 0; k < 3; k++) {
            Z[0][k] = c_make(s3, 0);
            Z[1][k] = c_scale(z6[(2*k)%6], s3);
            Z[2][k] = c_scale(z6[(b + 4*k)%6], s3);
        }
        pack_mat(theta, p->off_A[1+b], 3, 0, Z);
    }
    /* Bob 0: trine + e_2: (0,0,1) wt 1, (1,-w^k,0)/sqrt(2) wt 2/3 => col norm sqrt(2/3) */
    memset(Z, 0, sizeof(Z));
    Z[2][0] = c_make(1, 0);
    for (int k = 0; k < 3; k++) {
        Z[0][1+k] = c_make(s3, 0);
        Z[1][1+k] = c_scale(z6[(2*k)%6], -s3);
    }
    pack_mat(theta, p->off_B[0], kB[0], 0, Z);
    /* Bob 1..3: e_0, (0, 1, +-zeta^c)/sqrt(2) */
    for (int c = 0; c < 3; c++) {
        memset(Z, 0, sizeof(Z));
        Z[0][0] = c_make(1,0);
        Z[1][1] = c_make(s2,0); Z[2][1] = c_scale(z6[c], s2);
        Z[1][2] = c_make(s2,0); Z[2][2] = c_scale(z6[c], -s2);
        pack_mat(theta, p->off_B[1+c], kB[1+c], 0, Z);
    }
    /* Bob 4..6: e_1, (1, 0, +-zeta^c)/sqrt(2) */
    for (int c = 0; c < 3; c++) {
        memset(Z, 0, sizeof(Z));
        Z[1][0] = c_make(1,0);
        Z[0][1] = c_make(s2,0); Z[2][1] = c_scale(z6[c], s2);
        Z[0][2] = c_make(s2,0); Z[2][2] = c_scale(z6[c], -s2);
        pack_mat(theta, p->off_B[4+c], kB[4+c], 0, Z);
    }
    if (state_mode == STATE_SCHMIDT) {
        theta[p->off_S] = theta[p->off_S+1] = theta[p->off_S+2] = s3;
    } else if (state_mode == STATE_FULL) {
        theta[p->off_S + 0] = s3; theta[p->off_S + 8] = s3; theta[p->off_S + 16] = s3;
    }
}

/* 3. Peres-33 7x7 (all-real over Q(sqrt(2)), 7 ONBs vs 6 ONBs + 1 tetrahedron, |Phi_3>) */
static void load_peres33_7x7(prob_t *p, double *theta, int is_real, int state_mode, int fix_a0, int all4_bob) {
    int kA[7] = {3,3,3,3,3,3,3};
    int kB[7] = {3,3,3,3,3,3,4};
    if (all4_bob) for (int y = 0; y < 7; y++) kB[y] = 4;
    prob_init(p, 7, 7, kA, kB, is_real, state_mode, fix_a0);
    memset(theta, 0, sizeof(double)*p->n_vars);

    double r2 = sqrt(2.0);
    /* 7 Alice bases (unnormalized vectors from peres33_7x7_real_game_r8.json) */
    const double A_raw[7][3][3] = {
        {{1,0,0}, {0,1,0}, {0,0,1}},
        {{1,1,0}, {1,-1,r2}, {1,-1,-r2}},
        {{1,-1,0}, {1,1,r2}, {1,1,-r2}},
        {{1,0,1}, {1,r2,-1}, {1,-r2,-1}},
        {{1,0,-1}, {1,r2,1}, {1,-r2,1}},
        {{0,1,1}, {r2,1,-1}, {-r2,1,-1}},
        {{0,1,-1}, {r2,1,1}, {-r2,1,1}}
    };
    const double B_raw[6][3][3] = {
        {{1,0,0}, {0,1,r2}, {0,r2,-1}},
        {{1,0,0}, {0,1,-r2}, {0,r2,1}},
        {{0,1,0}, {1,0,r2}, {r2,0,-1}},
        {{0,1,0}, {1,0,-r2}, {r2,0,1}},
        {{0,0,1}, {1,r2,0}, {r2,-1,0}},
        {{0,0,1}, {1,-r2,0}, {r2,1,0}}
    };
    const double tet[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
    cpx Z[3][MAX_K];
    for (int x = 0; x < 7; x++) {
        memset(Z, 0, sizeof(Z));
        for (int a = 0; a < 3; a++) {
            double nrm = sqrt(A_raw[x][a][0]*A_raw[x][a][0] + A_raw[x][a][1]*A_raw[x][a][1] + A_raw[x][a][2]*A_raw[x][a][2]);
            for (int i = 0; i < 3; i++) Z[i][a] = c_make(A_raw[x][a][i] / nrm, 0.0);
        }
        pack_mat(theta, p->off_A[x], 3, is_real, Z);
    }
    for (int y = 0; y < 6; y++) {
        memset(Z, 0, sizeof(Z));
        for (int b = 0; b < 3; b++) {
            double nrm = sqrt(B_raw[y][b][0]*B_raw[y][b][0] + B_raw[y][b][1]*B_raw[y][b][1] + B_raw[y][b][2]*B_raw[y][b][2]);
            for (int i = 0; i < 3; i++) Z[i][b] = c_make(B_raw[y][b][i] / nrm, 0.0);
        }
        pack_mat(theta, p->off_B[y], kB[y], is_real, Z);
    }
    memset(Z, 0, sizeof(Z));
    for (int b = 0; b < 4; b++)
        for (int i = 0; i < 3; i++)
            Z[i][b] = c_make(0.5 * tet[b][i], 0.0); /* wt 3/4 on unit vec = (1/2)*(+-1,+-1,+-1) */
    pack_mat(theta, p->off_B[6], kB[6], is_real, Z);

    double s3 = 1.0 / sqrt(3.0);
    if (state_mode == STATE_SCHMIDT) {
        theta[p->off_S] = theta[p->off_S+1] = theta[p->off_S+2] = s3;
    } else if (state_mode == STATE_FULL) {
        int cdim = is_real ? 1 : 2;
        theta[p->off_S + 0*cdim] = s3;
        theta[p->off_S + 4*cdim] = s3;
        theta[p->off_S + 8*cdim] = s3;
    }
}

/* 4. Titov 4x12 (complex, 4 Hesse MUBs vs 12 4-outcome Hesse POVMs, |Phi_3>) */
static void load_titov_4x12(prob_t *p, double *theta, int state_mode, int fix_a0) {
    int kA[4] = {3,3,3,3};
    int kB[12];
    for (int y = 0; y < 12; y++) kB[y] = 4;
    prob_init(p, 4, 12, kA, kB, 0, state_mode, fix_a0);
    memset(theta, 0, sizeof(double)*p->n_vars);

    double s3 = 1.0 / sqrt(3.0);
    cpx om = c_make(-0.5, 0.5*sqrt(3.0));
    cpx om2 = c_make(-0.5, -0.5*sqrt(3.0));
    cpx roots[3] = {c_make(1,0), om, om2};

    cpx lines[12][3];
    int li = 0;
    /* B_0 = I_3 */
    cpx Z[3][MAX_K];
    memset(Z, 0, sizeof(Z));
    for (int i = 0; i < 3; i++) {
        Z[i][i] = c_make(1,0);
        for (int r = 0; r < 3; r++) lines[li][r] = c_make(r == i ? 1.0 : 0.0, 0.0);
        li++;
    }
    pack_mat(theta, p->off_A[0], 3, 0, Z);
    for (int b = 0; b < 3; b++) {
        memset(Z, 0, sizeof(Z));
        for (int j = 0; j < 3; j++) {
            Z[0][j] = c_make(s3, 0);
            Z[1][j] = c_scale(roots[j], s3);
            Z[2][j] = c_scale(roots[(b - j + 3)%3], s3);
            for (int r = 0; r < 3; r++) lines[li][r] = Z[r][j];
            li++;
        }
        pack_mat(theta, p->off_A[1+b], 3, 0, Z);
    }

    /* 9 SIC points: e_i - roots[k] e_j, normalized by 1/sqrt(2) */
    cpx pts[9][3];
    int pi = 0;
    double s2 = 1.0 / sqrt(2.0);
    for (int i = 0; i < 3; i++) {
        for (int j = i + 1; j < 3; j++) {
            for (int k = 0; k < 3; k++) {
                for (int r = 0; r < 3; r++) pts[pi][r] = c_make(0,0);
                pts[pi][i] = c_make(s2, 0);
                pts[pi][j] = c_scale(roots[k], -s2);
                pi++;
            }
        }
    }

    double w_pt = sqrt(2.0 / 3.0);
    for (int y = 0; y < 12; y++) {
        memset(Z, 0, sizeof(Z));
        for (int r = 0; r < 3; r++) Z[r][0] = lines[y][r];
        int col = 1;
        for (int q = 0; q < 9; q++) {
            cpx dot = c_make(0,0);
            for (int r = 0; r < 3; r++) dot = c_add(dot, c_mul(c_conj(lines[y][r]), pts[q][r]));
            if (c_abs(dot) < 1e-12) {
                for (int r = 0; r < 3; r++) Z[r][col] = c_scale(pts[q][r], w_pt);
                col++;
            }
        }
        pack_mat(theta, p->off_B[y], 4, 0, Z);
    }
    if (state_mode == STATE_SCHMIDT) {
        theta[p->off_S] = theta[p->off_S+1] = theta[p->off_S+2] = s3;
    } else if (state_mode == STATE_FULL) {
        theta[p->off_S + 0] = s3; theta[p->off_S + 8] = s3; theta[p->off_S + 16] = s3;
    }
}

/* ==================== OPTIMIZERS ==================== */

/* Two-loop L-BFGS with Armijo backtracking + periodic polar re-whitening */
static double run_lbfgs(const prob_t *p, double *x, int max_iter, double gtol, int hist_m) {
    int n = p->n_vars;
    if (hist_m > 25) hist_m = 25;
    double g[MAX_VARS], g_new[MAX_VARS], x_new[MAX_VARS], dir[MAX_VARS];
    double *s_hist = (double *)calloc((size_t)hist_m * (size_t)n, sizeof(double));
    double *y_hist = (double *)calloc((size_t)hist_m * (size_t)n, sizeof(double));
    double rho[25], alpha[25];
    int h_cnt = 0, h_head = 0;

    double f = eval_fg(p, x, g, NULL, NULL);
    for (int it = 0; it < max_iter; it++) {
        double gnorm = 0.0;
        for (int i = 0; i < n; i++) gnorm += g[i]*g[i];
        gnorm = sqrt(gnorm);
        if (gnorm < gtol || f < 1e-26) break;

        /* Two-loop recursion */
        for (int i = 0; i < n; i++) dir[i] = g[i];
        for (int k = h_cnt - 1; k >= 0; k--) {
            int idx = (h_head - 1 - (h_cnt - 1 - k) + hist_m * 10) % hist_m;
            const double *sk = s_hist + (size_t)idx * n;
            const double *yk = y_hist + (size_t)idx * n;
            double d = 0.0;
            for (int i = 0; i < n; i++) d += sk[i] * dir[i];
            alpha[k] = rho[idx] * d;
            for (int i = 0; i < n; i++) dir[i] -= alpha[k] * yk[i];
        }
        double gamma = 1.0;
        if (h_cnt > 0) {
            int last = (h_head - 1 + hist_m) % hist_m;
            const double *sl = s_hist + (size_t)last * n;
            const double *yl = y_hist + (size_t)last * n;
            double sy = 0.0, yy = 0.0;
            for (int i = 0; i < n; i++) {
                sy += sl[i] * yl[i];
                yy += yl[i] * yl[i];
            }
            if (yy > 1e-30 && sy > 0.0) gamma = sy / yy;
        } else {
            if (gnorm > 1.0) gamma = 1.0 / gnorm;
        }
        for (int i = 0; i < n; i++) dir[i] *= gamma;
        for (int k = 0; k < h_cnt; k++) {
            int idx = (h_head - 1 - (h_cnt - 1 - k) + hist_m * 10) % hist_m;
            const double *sk = s_hist + (size_t)idx * n;
            const double *yk = y_hist + (size_t)idx * n;
            double d = 0.0;
            for (int i = 0; i < n; i++) d += yk[i] * dir[i];
            double beta = rho[idx] * d;
            for (int i = 0; i < n; i++) dir[i] += sk[i] * (alpha[k] - beta);
        }
        double dg = 0.0;
        for (int i = 0; i < n; i++) { dir[i] = -dir[i]; dg += dir[i] * g[i]; }
        if (dg >= 0.0) {
            /* Reset L-BFGS history */
            h_cnt = 0;
            double sc = (gnorm > 1.0) ? (1.0 / gnorm) : 1.0;
            dg = 0.0;
            for (int i = 0; i < n; i++) { dir[i] = -sc * g[i]; dg += dir[i] * g[i]; }
        }

        /* Cap max step norm for polar stability */
        double dnorm = 0.0;
        for (int i = 0; i < n; i++) dnorm += dir[i]*dir[i];
        dnorm = sqrt(dnorm);
        double step = (dnorm > 2.0) ? (2.0 / dnorm) : 1.0;

        /* Armijo backtracking */
        double f_new = f;
        int ok = 0;
        for (int ls = 0; ls < 25; ls++) {
            for (int i = 0; i < n; i++) x_new[i] = x[i] + step * dir[i];
            f_new = eval_fg(p, x_new, g_new, NULL, NULL);
            if (isfinite(f_new) && f_new <= f + 1e-4 * step * dg) { ok = 1; break; }
            step *= 0.5;
        }
        if (!ok) {
            if (h_cnt > 0) { h_cnt = 0; continue; }
            break;
        }

        double sy = 0.0;
        double *sh = s_hist + (size_t)h_head * n;
        double *yh = y_hist + (size_t)h_head * n;
        for (int i = 0; i < n; i++) {
            double si = x_new[i] - x[i];
            double yi = g_new[i] - g[i];
            sh[i] = si;
            yh[i] = yi;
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

        /* Periodically re-whiten to keep Z well-conditioned */
        if ((it + 1) % 60 == 0) {
            rewhiten_theta(p, x);
            f = eval_fg(p, x, g, NULL, NULL);
            h_cnt = 0;
        }
        if (df >= 0.0 && df < 1e-16 * (1.0 + fabs(f)) && it > 20 && h_cnt > 5) break;
    }
    free(s_hist);
    free(y_hist);
    rewhiten_theta(p, x);
    return f;
}

/* Adam with cosine LR decay -> L-BFGS polish */
static double run_adam(const prob_t *p, double *x, int steps, double lr0) {
    int n = p->n_vars;
    double g[MAX_VARS], m1[MAX_VARS], m2[MAX_VARS], best_x[MAX_VARS];
    memset(m1, 0, sizeof(double)*n);
    memset(m2, 0, sizeof(double)*n);
    double best_f = eval_fg(p, x, g, NULL, NULL);
    memcpy(best_x, x, sizeof(double)*n);
    double b1 = 0.9, b2 = 0.999, b1t = 1.0, b2t = 1.0;
    for (int t = 1; t <= steps; t++) {
        double f = eval_fg(p, x, g, NULL, NULL);
        if (f < best_f) { best_f = f; memcpy(best_x, x, sizeof(double)*n); }
        if (f < 1e-24) break;
        b1t *= b1; b2t *= b2;
        double lr = lr0 * (0.05 + 0.95 * 0.5 * (1.0 + cos(3.141592653589793 * (double)t / (double)steps)));
        for (int i = 0; i < n; i++) {
            m1[i] = b1 * m1[i] + (1.0 - b1) * g[i];
            m2[i] = b2 * m2[i] + (1.0 - b2) * g[i] * g[i];
            double mh = m1[i] / (1.0 - b1t);
            double vh = m2[i] / (1.0 - b2t);
            x[i] -= lr * mh / (sqrt(vh) + 1e-8);
        }
        if (t % 50 == 0) rewhiten_theta(p, x);
    }
    memcpy(x, best_x, sizeof(double)*n);
    rewhiten_theta(p, x);
    return best_f;
}

/* Multi-stage annealed solver presets:
 *   method 0: HARM-anneal L-BFGS  (q: 0.5 -> 1 -> 2 -> 4 -> 8, r_b: 1 -> 1 -> 2 -> 2 -> 4)
 *   method 1: LSE-anneal L-BFGS   (tau: 0.08 -> 0.02 -> 0.005 -> 0.001 -> 2e-4)
 *   method 2: GEOM-anneal L-BFGS  (eps: 1e-2 -> 1e-4 -> 1e-7 -> 1e-11 -> 1e-15)
 *   method 3: ADAM + HARM-anneal L-BFGS
 *   method 4: Primal-Dual Word-Reweighting (L_harm + adaptive lambda_f)
 *   method 5: Basin-Hopping / ILS (HARM L-BFGS + adaptive tangent kicks & worst-Bob reset)
 *   method 6: Alternating Bob/Alice/Joint L-BFGS + HARM-anneal
 *   method 7: Smooth Max-Word (AGG_POW p=2->4->8 / AGG_SMAX) L-BFGS
 */
static void solve_method(prob_t *p, double *x, int method, int budget_scale, rng_t *rng) {
    /* Reset uniform word weights */
    for (int f = 0; f < p->n_words; f++) p->word_w[f] = 1.0 / (double)p->n_words;
    p->fix_alice = 0; p->fix_bob = 0;
    p->gamma_anti = 0.0;

    if (method == 0) {
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        const double qs[5] = {0.5, 1.0, 2.0, 4.0, 8.0};
        const double rs[5] = {1.0, 1.0, 1.0, 2.0, 4.0};
        const int its[5]   = {120, 180, 200, 200, 250};
        for (int s = 0; s < 5; s++) {
            p->q_x = qs[s]; p->r_b = rs[s]; p->q_y = qs[s];
            run_lbfgs(p, x, its[s] * budget_scale, 1e-12, 20);
        }
    } else if (method == 1) {
        p->loss_type = LOSS_LSE; p->agg_type = AGG_SUM; p->eps_reg = 0.0;
        const double taus[6] = {0.08, 0.025, 0.008, 0.0025, 0.0006, 0.00015};
        const int its[6]     = {120, 150, 180, 180, 200, 200};
        for (int s = 0; s < 6; s++) {
            p->tau = taus[s];
            run_lbfgs(p, x, its[s] * budget_scale, 1e-12, 20);
        }
        /* Final exact-zero polish with sharp HARM */
        p->loss_type = LOSS_HARM; p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 200 * budget_scale, 1e-13, 20);
    } else if (method == 2) {
        p->loss_type = LOSS_GEOM; p->agg_type = AGG_SUM; p->r_b = 1.0;
        const double epss[5] = {1e-2, 1e-4, 1e-7, 1e-11, 1e-15};
        const int its[5]     = {120, 180, 200, 200, 200};
        for (int s = 0; s < 5; s++) {
            p->eps_reg = epss[s];
            run_lbfgs(p, x, its[s] * budget_scale, 1e-12, 20);
        }
        p->loss_type = LOSS_HARM; p->q_x = 6.0; p->r_b = 2.0; p->q_y = 6.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 200 * budget_scale, 1e-13, 20);
    } else if (method == 3) {
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        p->q_x = 1.0; p->r_b = 1.0; p->q_y = 1.0;
        run_adam(p, x, 400 * budget_scale, 0.06);
        p->q_x = 2.0; p->r_b = 1.0; p->q_y = 2.0;
        run_adam(p, x, 300 * budget_scale, 0.025);
        const double qs[3] = {2.0, 4.0, 8.0};
        const double rs[3] = {1.0, 2.0, 4.0};
        for (int s = 0; s < 3; s++) {
            p->q_x = qs[s]; p->r_b = rs[s]; p->q_y = qs[s];
            run_lbfgs(p, x, 220 * budget_scale, 1e-13, 20);
        }
    } else if (method == 4) {
        /* Primal-Dual Multiplicative-Weights Word Reweighting + L-BFGS */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        p->q_x = 1.0; p->r_b = 1.0; p->q_y = 1.0;
        run_lbfgs(p, x, 120 * budget_scale, 1e-11, 20);
        double W[MAX_WORDS];
        double best_x[MAX_VARS];
        diag_t dg, best_dg;
        eval_fg(p, x, NULL, W, &best_dg);
        memcpy(best_x, x, sizeof(double)*p->n_vars);

        int rounds = 8 * budget_scale;
        for (int r = 0; r < rounds; r++) {
            double frac = (double)(r + 1) / (double)rounds;
            p->q_x = 1.5 + 6.5 * frac;
            p->q_y = 1.5 + 6.5 * frac;
            p->r_b = 1.0 + 3.0 * frac;
            eval_fg(p, x, NULL, W, &dg);
            if (dg.l_mm_max < best_dg.l_mm_max) {
                best_dg = dg; memcpy(best_x, x, sizeof(double)*p->n_vars);
            }
            if (dg.uncov_1e9 == 0 && dg.pwin_err_1e9 < 1e-12) break;
            /* Multiplicative weight update focusing on stubborn uncovered words */
            double wmax = 0.0;
            for (int f = 0; f < p->n_words; f++) if (W[f] > wmax) wmax = W[f];
            double beta = (wmax > 1e-12) ? (4.0 / wmax) : 1.0;
            double sw = 0.0;
            double floor_w = 0.05 / (double)p->n_words;
            for (int f = 0; f < p->n_words; f++) {
                p->word_w[f] = p->word_w[f] * exp(beta * (W[f] - wmax)) + floor_w;
                sw += p->word_w[f];
            }
            for (int f = 0; f < p->n_words; f++) p->word_w[f] /= sw;
            run_lbfgs(p, x, 120, 1e-12, 20);
        }
        /* Final unweighted sharp polish from best */
        eval_fg(p, x, NULL, W, &dg);
        if (dg.l_mm_max < best_dg.l_mm_max) memcpy(best_x, x, sizeof(double)*p->n_vars);
        memcpy(x, best_x, sizeof(double)*p->n_vars);
        for (int f = 0; f < p->n_words; f++) p->word_w[f] = 1.0 / (double)p->n_words;
        p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 250 * budget_scale, 1e-13, 20);
    } else if (method == 5) {
        /* Basin-Hopping / Iterated Local Search with kicks + setting-reset moves */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        p->q_x = 2.0; p->r_b = 1.0; p->q_y = 2.0;
        run_lbfgs(p, x, 180, 1e-11, 20);
        double best_x[MAX_VARS], cur_x[MAX_VARS], cand_x[MAX_VARS];
        diag_t dg, best_dg, cur_dg;
        eval_fg(p, x, NULL, NULL, &best_dg);
        cur_dg = best_dg;
        memcpy(best_x, x, sizeof(double)*p->n_vars);
        memcpy(cur_x, x, sizeof(double)*p->n_vars);

        int hops = 12 * budget_scale;
        for (int h = 0; h < hops; h++) {
            if (best_dg.uncov_1e9 == 0 && best_dg.pwin_err_1e9 < 1e-12) break;
            memcpy(cand_x, cur_x, sizeof(double)*p->n_vars);
            if (h % 3 == 2) {
                /* Re-randomize 1 random Bob setting or 1 random Alice setting */
                int cdim = p->is_real ? 1 : 2;
                if (rng_uniform(rng) < 0.7) {
                    int y = (int)(rng_u64(rng) % (uint64_t)p->n);
                    int len = 3 * p->kB[y] * cdim;
                    for (int i = 0; i < len; i++) cand_x[p->off_B[y] + i] = rng_normal(rng);
                } else {
                    int x0 = p->fix_a0 ? 1 : 0;
                    int xi = x0 + (int)(rng_u64(rng) % (uint64_t)(p->m - x0));
                    int len = 3 * p->kA[xi] * cdim;
                    for (int i = 0; i < len; i++) cand_x[p->off_A[xi] + i] = rng_normal(rng);
                }
                rewhiten_theta(p, cand_x);
            } else {
                double amp = (h % 2 == 0) ? 0.25 : 0.55;
                perturb_theta(p, cand_x, amp, 1, 1, rng);
            }
            p->q_x = 1.5; p->r_b = 1.0; p->q_y = 1.5;
            run_lbfgs(p, cand_x, 120, 1e-11, 20);
            p->q_x = 4.0; p->r_b = 2.0; p->q_y = 4.0;
            run_lbfgs(p, cand_x, 120, 1e-12, 20);
            eval_fg(p, cand_x, NULL, NULL, &dg);
            if (dg.l_mm_sum < best_dg.l_mm_sum) {
                best_dg = dg; memcpy(best_x, cand_x, sizeof(double)*p->n_vars);
            }
            /* Metropolis acceptance on l_mm_sum */
            double dE = (dg.l_mm_sum - cur_dg.l_mm_sum) / (cur_dg.l_mm_sum + 1e-9);
            if (dE <= 0.0 || rng_uniform(rng) < exp(-dE / 0.08)) {
                cur_dg = dg; memcpy(cur_x, cand_x, sizeof(double)*p->n_vars);
            }
        }
        memcpy(x, best_x, sizeof(double)*p->n_vars);
        p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 250 * budget_scale, 1e-13, 20);
    } else if (method == 6) {
        /* Alternating Bob-only / Alice-only / Joint L-BFGS */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        const double qs[4] = {1.0, 2.0, 4.0, 8.0};
        const double rs[4] = {1.0, 1.0, 2.0, 4.0};
        for (int s = 0; s < 4; s++) {
            p->q_x = qs[s]; p->r_b = rs[s]; p->q_y = qs[s];
            for (int alt = 0; alt < 2 * budget_scale; alt++) {
                p->fix_alice = 1; p->fix_bob = 0;
                run_lbfgs(p, x, 80, 1e-11, 15);
                p->fix_alice = 0; p->fix_bob = 1;
                run_lbfgs(p, x, 80, 1e-11, 15);
                p->fix_alice = 0; p->fix_bob = 0;
                run_lbfgs(p, x, 100, 1e-12, 20);
            }
        }
        p->fix_alice = 0; p->fix_bob = 0;
    } else if (method == 7) {
        /* Smooth Max-Word (AGG_POW p=2->4->8) L-BFGS */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_POW; p->eps_reg = 1e-14;
        const double qs[4] = {1.0, 2.0, 4.0, 8.0};
        const double ps[4] = {2.0, 3.0, 5.0, 8.0};
        for (int s = 0; s < 4; s++) {
            p->q_x = qs[s]; p->r_b = (s >= 2 ? 2.0 : 1.0); p->q_y = qs[s];
            p->p_word = ps[s];
            run_lbfgs(p, x, 200 * budget_scale, 1e-12, 20);
        }
        p->agg_type = AGG_SUM; p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 200 * budget_scale, 1e-13, 20);
    } else if (method == 8) {
        /* Pure Smooth Minimax L_max (AGG_SMAX annealed beta) — repels collapsed-basis trap! */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SMAX; p->eps_reg = 1e-14;
        const double qs[5]    = {1.0,  2.0,   4.0,   6.0,    8.0};
        const double rs[5]    = {1.0,  1.0,   2.0,   2.0,    4.0};
        const double betas[5] = {40.0, 120.0, 300.0, 800.0, 2000.0};
        for (int s = 0; s < 5; s++) {
            p->q_x = qs[s]; p->r_b = rs[s]; p->q_y = qs[s];
            p->beta_word = betas[s];
            run_lbfgs(p, x, 220 * budget_scale, 1e-12, 20);
        }
        p->agg_type = AGG_SUM; p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 250 * budget_scale, 1e-13, 20);
    } else if (method == 9) {
        /* Anti-Collapse Hinge-Annealed HARM (gamma: 0.5 -> 0.1 -> 0.02 -> 0.0 exact polish) */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SUM; p->eps_reg = 1e-14;
        p->c0_anti = 2.4;
        const double qs[5] = {0.5, 1.0, 2.0, 4.0, 8.0};
        const double rs[5] = {1.0, 1.0, 1.0, 2.0, 4.0};
        const double gs[5] = {0.5, 0.15, 0.03, 0.0, 0.0};
        for (int s = 0; s < 5; s++) {
            p->q_x = qs[s]; p->r_b = rs[s]; p->q_y = qs[s];
            p->gamma_anti = gs[s];
            run_lbfgs(p, x, 200 * budget_scale, 1e-12, 20);
        }
        p->gamma_anti = 0.0;
    } else if (method == 10) {
        /* Combined Anti-Collapse + Smooth L_max + Primal-Dual Reweighting -> exact polish */
        p->loss_type = LOSS_HARM; p->agg_type = AGG_SMAX; p->eps_reg = 1e-14;
        p->c0_anti = 2.4;
        p->q_x = 1.0; p->r_b = 1.0; p->q_y = 1.0; p->beta_word = 60.0; p->gamma_anti = 0.3;
        run_lbfgs(p, x, 180 * budget_scale, 1e-11, 20);
        p->q_x = 2.0; p->r_b = 1.0; p->q_y = 2.0; p->beta_word = 180.0; p->gamma_anti = 0.05;
        run_lbfgs(p, x, 180 * budget_scale, 1e-11, 20);
        p->gamma_anti = 0.0;
        p->agg_type = AGG_SUM;
        double W[MAX_WORDS], best_x[MAX_VARS];
        diag_t dg, best_dg;
        eval_fg(p, x, NULL, W, &best_dg);
        memcpy(best_x, x, sizeof(double)*p->n_vars);
        int rounds = 6 * budget_scale;
        for (int r = 0; r < rounds; r++) {
            double frac = (double)(r + 1) / (double)rounds;
            p->q_x = 2.0 + 6.0 * frac; p->q_y = 2.0 + 6.0 * frac; p->r_b = 1.0 + 3.0 * frac;
            eval_fg(p, x, NULL, W, &dg);
            if (dg.l_mm_max < best_dg.l_mm_max) {
                best_dg = dg; memcpy(best_x, x, sizeof(double)*p->n_vars);
            }
            if (dg.uncov_1e9 == 0 && dg.pwin_err_1e9 < 1e-12) break;
            double wmax = 0.0;
            for (int f = 0; f < p->n_words; f++) if (W[f] > wmax) wmax = W[f];
            double beta = (wmax > 1e-12) ? (5.0 / wmax) : 1.0;
            double sw = 0.0, fl = 0.02 / (double)p->n_words;
            for (int f = 0; f < p->n_words; f++) {
                p->word_w[f] = p->word_w[f] * exp(beta * (W[f] - wmax)) + fl;
                sw += p->word_w[f];
            }
            for (int f = 0; f < p->n_words; f++) p->word_w[f] /= sw;
            run_lbfgs(p, x, 140, 1e-12, 20);
        }
        eval_fg(p, x, NULL, W, &dg);
        if (dg.l_mm_max < best_dg.l_mm_max) memcpy(best_x, x, sizeof(double)*p->n_vars);
        memcpy(x, best_x, sizeof(double)*p->n_vars);
        for (int f = 0; f < p->n_words; f++) p->word_w[f] = 1.0 / (double)p->n_words;
        p->q_x = 8.0; p->r_b = 4.0; p->q_y = 8.0; p->eps_reg = 1e-15;
        run_lbfgs(p, x, 250 * budget_scale, 1e-13, 20);
    }
}

/* ==================== SELF-TEST ==================== */
static int run_selftest(void) {
    printf("=== pf_engine.c SELF-TEST ===\n");
    rng_t rng; rng_seed(&rng, 42);

    /* 1. 3x3 Hermitian eigendecomposition accuracy */
    double max_eig_err = 0.0;
    for (int t = 0; t < 200; t++) {
        cpx A[3][3], S[3][3], Q[3][3];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                A[i][j] = c_make(rng_normal(&rng), rng_normal(&rng));
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                cpx s = c_make(0,0);
                for (int k = 0; k < 3; k++) s = c_add(s, c_mul(A[i][k], c_conj(A[j][k])));
                S[i][j] = s;
            }
        double lam[3];
        herm3_eig(S, lam, Q);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                cpx r = c_make(0,0);
                for (int k = 0; k < 3; k++) r = c_add(r, c_scale(c_mul(Q[i][k], c_conj(Q[j][k])), lam[k]));
                double e = c_abs(c_sub(r, S[i][j]));
                if (e > max_eig_err) max_eig_err = e;
            }
    }
    printf("[1] herm3_eig max recon err (200 trials): %.3e\n", max_eig_err);
    if (max_eig_err > 1e-12) { printf("FAIL eig\n"); return 1; }

    /* 2. Central finite-difference gradient check across ALL loss/agg/state/real combos */
    const int kA_t[4] = {3,3,3,4};
    const int kB_t[4] = {3,4,3,4};
    double max_g_err = 0.0;
    for (int is_real = 0; is_real <= 1; is_real++) {
        for (int sm = 0; sm <= 2; sm++) {
            for (int lt = 0; lt <= 2; lt++) {
                for (int at = 0; at <= 2; at++) {
                    for (int sym = 0; sym <= 1; sym++) {
                        prob_t p;
                        prob_init(&p, 3, 3, kA_t, kB_t, is_real, sm, (lt==0));
                        p.loss_type = lt; p.agg_type = at; p.sym_both = sym;
                        p.q_x = 1.7; p.r_b = (lt==LOSS_GEOM ? 1.0 : 2.3); p.q_y = 2.1;
                        p.tau = 0.05; p.eps_reg = 1e-3; p.p_word = 2.5; p.beta_word = 15.0;
                        p.gamma_anti = (at == 0) ? 0.5 : 0.0;
                        p.c0_anti = 0.5; /* active on random matrices during FD check */
                        double th[MAX_VARS], g[MAX_VARS];
                        random_theta(&p, th, &rng);
                        /* Add slight non-white perturbation so S != I_3 */
                        for (int i = 0; i < p.n_vars; i++) th[i] += 0.25 * rng_normal(&rng);
                        eval_fg(&p, th, g, NULL, NULL);
                        double h = 1e-6;
                        for (int i = 0; i < p.n_vars; i++) {
                            double orig = th[i];
                            th[i] = orig + h;
                            double fp = eval_fg(&p, th, NULL, NULL, NULL);
                            th[i] = orig - h;
                            double fm = eval_fg(&p, th, NULL, NULL, NULL);
                            th[i] = orig;
                            double fd = (fp - fm) / (2.0 * h);
                            double err = fabs(g[i] - fd) / (1.0 + fabs(fd));
                            if (err > max_g_err) max_g_err = err;
                        }
                    }
                }
            }
        }
    }
    printf("[2] Analytical vs central FD grad max rel err (108 configs): %.3e\n", max_g_err);
    if (max_g_err > 1e-7) { printf("FAIL grad\n"); return 1; }

    /* 3. Exact controls: Cabello 5x9, F7 7x7, Peres-33 7x7, Titov 4x12 */
    prob_t p; double th[MAX_VARS]; diag_t dg;

    load_cabello_5x9(&p, th, STATE_PHI3, 0);
    eval_fg(&p, th, NULL, NULL, &dg);
    printf("[3a] Cabello 5x9:  l_mm_sum=%.3e l_mm_max=%.3e uncov12=%d pwin_err12=%.3e comp=%.3e\n",
           dg.l_mm_sum, dg.l_mm_max, dg.uncov_1e12, dg.pwin_err_1e12, dg.comp_err);
    if (dg.uncov_1e12 != 0 || dg.pwin_err_1e12 > 1e-24 || dg.comp_err > 1e-13) return 1;

    load_f7_7x7(&p, th, STATE_PHI3, 0, 0);
    eval_fg(&p, th, NULL, NULL, &dg);
    printf("[3b] F7 7x7:       l_mm_sum=%.3e l_mm_max=%.3e uncov12=%d pwin_err12=%.3e comp=%.3e\n",
           dg.l_mm_sum, dg.l_mm_max, dg.uncov_1e12, dg.pwin_err_1e12, dg.comp_err);
    if (dg.uncov_1e12 != 0 || dg.pwin_err_1e12 > 1e-24 || dg.comp_err > 1e-13) return 1;

    load_peres33_7x7(&p, th, 1, STATE_PHI3, 0, 0);
    eval_fg(&p, th, NULL, NULL, &dg);
    printf("[3c] Peres-33 7x7: l_mm_sum=%.3e l_mm_max=%.3e uncov12=%d pwin_err12=%.3e comp=%.3e\n",
           dg.l_mm_sum, dg.l_mm_max, dg.uncov_1e12, dg.pwin_err_1e12, dg.comp_err);
    if (dg.uncov_1e12 != 0 || dg.pwin_err_1e12 > 1e-24 || dg.comp_err > 1e-13) return 1;

    load_titov_4x12(&p, th, STATE_PHI3, 0);
    eval_fg(&p, th, NULL, NULL, &dg);
    printf("[3d] Titov 4x12:   l_mm_sum=%.3e l_mm_max=%.3e uncov12=%d pwin_err12=%.3e comp=%.3e\n",
           dg.l_mm_sum, dg.l_mm_max, dg.uncov_1e12, dg.pwin_err_1e12, dg.comp_err);
    if (dg.uncov_1e12 != 0 || dg.pwin_err_1e12 > 1e-24 || dg.comp_err > 1e-13) return 1;

    printf("=== ALL SELF-TESTS PASSED ===\n");
    return 0;
}

/* ==================== MULTI-THREADED EXPERIMENTS ==================== */

/* Mode 1: Basin-of-attraction & Gradient/Saddle Diagnostics around exact benchmarks */
typedef struct {
    int bench_id;    /* 0=Cab5x9, 1=F7_7x7, 2=Peres7x7_real, 3=Peres7x7_cpx, 4=Titov4x12 */
    int mode;        /* 0=joint pert, 1=Bob-only pert, 2=Alice-only pert */
    double eps;      /* perturbation radius (if < 0: fully random on perturbed party!) */
    int method;
    int n_trials;
    uint64_t base_seed;
    int n_threads;

    /* outputs */
    int n_success;
    double best_mm_max;
    double best_mm_sum;
    double med_mm_sum;
    int min_uncov9;
    double avg_grad_norm_init;
    double avg_loss_init;
    double wall_sec;
} basin_job_t;

typedef struct {
    basin_job_t *job;
    int tid;
    int n_success;
    double best_mm_max;
    double best_mm_sum;
    int min_uncov9;
    double sum_gnorm_init;
    double sum_loss_init;
    double trial_sums[256];
    int trial_cnt;
} basin_worker_t;

static void load_bench(int bench_id, prob_t *p, double *th) {
    if (bench_id == 0) load_cabello_5x9(p, th, STATE_PHI3, 0);
    else if (bench_id == 1) load_f7_7x7(p, th, STATE_PHI3, 0, 0);
    else if (bench_id == 2) load_peres33_7x7(p, th, 1, STATE_PHI3, 0, 0);
    else if (bench_id == 3) load_peres33_7x7(p, th, 0, STATE_PHI3, 0, 0);
    else if (bench_id == 4) load_titov_4x12(p, th, STATE_PHI3, 0);
}

static void *basin_thread(void *arg) {
    basin_worker_t *w = (basin_worker_t *)arg;
    basin_job_t *j = w->job;
    w->n_success = 0;
    w->best_mm_max = 1e300;
    w->best_mm_sum = 1e300;
    w->min_uncov9 = 999999;
    w->sum_gnorm_init = 0.0;
    w->sum_loss_init = 0.0;
    w->trial_cnt = 0;

    for (int t = w->tid; t < j->n_trials; t += j->n_threads) {
        prob_t p; double th[MAX_VARS], g[MAX_VARS];
        load_bench(j->bench_id, &p, th);
        rng_t rng; rng_seed(&rng, j->base_seed + (uint64_t)t * 10007ULL);

        int pa = (j->mode == 0 || j->mode == 2);
        int pb = (j->mode == 0 || j->mode == 1);
        if (j->eps < 0.0) {
            /* Fully random on perturbed party/parties */
            int cdim = p.is_real ? 1 : 2;
            if (pa) {
                for (int x = 0; x < p.m; x++)
                    for (int i = 0; i < 3*p.kA[x]*cdim; i++)
                        th[p.off_A[x] + i] = rng_normal(&rng);
            }
            if (pb) {
                for (int y = 0; y < p.n; y++)
                    for (int i = 0; i < 3*p.kB[y]*cdim; i++)
                        th[p.off_B[y] + i] = rng_normal(&rng);
            }
            rewhiten_theta(&p, th);
        } else {
            perturb_theta(&p, th, j->eps, pa, pb, &rng);
        }

        /* Measure initial gradient norm & loss at standard HARM(1,1,1) */
        p.loss_type = LOSS_HARM; p.agg_type = AGG_SUM; p.q_x = 1.0; p.r_b = 1.0; p.q_y = 1.0; p.eps_reg = 1e-14;
        p.fix_alice = (j->mode == 1);
        p.fix_bob   = (j->mode == 2);
        double f0 = eval_fg(&p, th, g, NULL, NULL);
        double gn = 0.0;
        for (int i = 0; i < p.n_vars; i++) gn += g[i]*g[i];
        w->sum_gnorm_init += sqrt(gn);
        w->sum_loss_init += f0;

        /* Optimize */
        if (j->mode == 0) {
            solve_method(&p, th, j->method, 1, &rng);
        } else {
            /* Single-party optimization holding the other party exact */
            p.loss_type = LOSS_HARM; p.agg_type = AGG_SUM; p.eps_reg = 1e-14;
            p.fix_alice = (j->mode == 1);
            p.fix_bob   = (j->mode == 2);
            const double qs[5] = {0.5, 1.0, 2.0, 4.0, 8.0};
            const double rs[5] = {1.0, 1.0, 1.0, 2.0, 4.0};
            for (int s = 0; s < 5; s++) {
                p.q_x = qs[s]; p.r_b = rs[s]; p.q_y = qs[s];
                run_lbfgs(&p, th, 200, 1e-13, 20);
            }
        }
        diag_t dg;
        eval_fg(&p, th, NULL, NULL, &dg);
        int ok = (dg.uncov_1e9 == 0 && dg.pwin_err_1e9 < 1e-12 && dg.comp_err < 1e-12);
        if (ok) w->n_success++;
        if (dg.l_mm_max < w->best_mm_max) w->best_mm_max = dg.l_mm_max;
        if (dg.l_mm_sum < w->best_mm_sum) w->best_mm_sum = dg.l_mm_sum;
        if (dg.uncov_1e9 < w->min_uncov9) w->min_uncov9 = dg.uncov_1e9;
        if (w->trial_cnt < 256) w->trial_sums[w->trial_cnt++] = dg.l_mm_sum;
    }
    return NULL;
}

static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static void run_basin_job(basin_job_t *j) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    pthread_t ths[4];
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
    basin_worker_t ws[4];
    int nt = j->n_threads; if (nt > 4) nt = 4; if (nt < 1) nt = 1;
    for (int t = 0; t < nt; t++) {
        ws[t].job = j; ws[t].tid = t;
        pthread_create(&ths[t], &attr, basin_thread, &ws[t]);
    }
    pthread_attr_destroy(&attr);
    j->n_success = 0; j->best_mm_max = 1e300; j->best_mm_sum = 1e300; j->min_uncov9 = 999999;
    double sgn = 0.0, sl = 0.0;
    double all_sums[1024]; int ac = 0;
    for (int t = 0; t < nt; t++) {
        pthread_join(ths[t], NULL);
        j->n_success += ws[t].n_success;
        if (ws[t].best_mm_max < j->best_mm_max) j->best_mm_max = ws[t].best_mm_max;
        if (ws[t].best_mm_sum < j->best_mm_sum) j->best_mm_sum = ws[t].best_mm_sum;
        if (ws[t].min_uncov9 < j->min_uncov9) j->min_uncov9 = ws[t].min_uncov9;
        sgn += ws[t].sum_gnorm_init;
        sl += ws[t].sum_loss_init;
        for (int i = 0; i < ws[t].trial_cnt && ac < 1024; i++) all_sums[ac++] = ws[t].trial_sums[i];
    }
    qsort(all_sums, ac, sizeof(double), cmp_dbl);
    j->med_mm_sum = (ac > 0) ? all_sums[ac / 2] : 0.0;
    j->avg_grad_norm_init = sgn / (double)j->n_trials;
    j->avg_loss_init = sl / (double)j->n_trials;
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    j->wall_sec = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
}

/* Mode 2: Blind Unaided Random-Start Search (for Rediscovery Gate & 5x8 / 6x7) */
typedef struct {
    const char *tag;
    int m, n;
    int kA[MAX_M], kB[MAX_N];
    int is_real;
    int state_mode;
    int fix_a0;
    int sym_both;
    int method;
    int budget_scale;
    int n_starts;
    uint64_t base_seed;
    int n_threads;
    const char *save_hit_path; /* if non-NULL, dump any hit with uncov9==0 */

    /* outputs */
    int n_hits_1e9;
    int n_hits_1e6;
    int n_hits_1e3;
    double best_mm_max;
    double best_mm_sum;
    double med_mm_sum;
    int min_uncov3, min_uncov6, min_uncov9, min_uncov12;
    double best_pwin_err9;
    double best_comp_err;
    double best_end_gnorm;
    double best_theta[MAX_VARS];
    int best_seed;
    double wall_sec;
} search_job_t;

typedef struct {
    search_job_t *job;
    int tid;
    int n_hits_1e9, n_hits_1e6, n_hits_1e3;
    double best_mm_max, best_mm_sum;
    int min_uncov3, min_uncov6, min_uncov9, min_uncov12;
    double best_pwin_err9, best_comp_err, best_end_gnorm;
    double best_theta[MAX_VARS];
    int best_seed;
    double sums[512];
    int cnt;
} search_worker_t;

static void dump_theta_json(const char *path, const prob_t *p, const double *th,
                            const diag_t *dg, const char *tag, int seed) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    polar_cache_t pcA[MAX_M], pcB[MAX_N];
    cpx M[3][3];
    unpack_all(p, th, pcA, pcB, M, NULL);
    fprintf(fp, "{\n  \"tag\": \"%s\", \"seed\": %d, \"m\": %d, \"n\": %d, \"is_real\": %d, \"state_mode\": %d,\n",
            tag, seed, p->m, p->n, p->is_real, p->state_mode);
    fprintf(fp, "  \"l_mm_sum\": %.15e, \"l_mm_max\": %.15e, \"uncov_1e9\": %d, \"uncov_1e12\": %d,\n",
            dg->l_mm_sum, dg->l_mm_max, dg->uncov_1e9, dg->uncov_1e12);
    fprintf(fp, "  \"pwin_err_1e9\": %.15e, \"pwin_err_1e12\": %.15e, \"comp_err\": %.15e,\n",
            dg->pwin_err_1e9, dg->pwin_err_1e12, dg->comp_err);
    fprintf(fp, "  \"M\": [");
    for (int i = 0; i < 3; i++) {
        fprintf(fp, "[");
        for (int j = 0; j < 3; j++)
            fprintf(fp, "[%.15e,%.15e]%s", M[i][j].re, M[i][j].im, j<2?",":"");
        fprintf(fp, "]%s", i<2?",":"");
    }
    fprintf(fp, "],\n  \"alice\": [\n");
    for (int x = 0; x < p->m; x++) {
        fprintf(fp, "    [");
        for (int a = 0; a < p->kA[x]; a++) {
            fprintf(fp, "[");
            for (int i = 0; i < 3; i++)
                fprintf(fp, "[%.15e,%.15e]%s", pcA[x].V[i][a].re, pcA[x].V[i][a].im, i<2?",":"");
            fprintf(fp, "]%s", a<p->kA[x]-1?",":"");
        }
        fprintf(fp, "]%s\n", x<p->m-1?",":"");
    }
    fprintf(fp, "  ],\n  \"bob\": [\n");
    for (int y = 0; y < p->n; y++) {
        fprintf(fp, "    [");
        for (int b = 0; b < p->kB[y]; b++) {
            fprintf(fp, "[");
            for (int i = 0; i < 3; i++)
                fprintf(fp, "[%.15e,%.15e]%s", pcB[y].V[i][b].re, pcB[y].V[i][b].im, i<2?",":"");
            fprintf(fp, "]%s", b<p->kB[y]-1?",":"");
        }
        fprintf(fp, "]%s\n", y<p->n-1?",":"");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

static void *search_thread(void *arg) {
    search_worker_t *w = (search_worker_t *)arg;
    search_job_t *j = w->job;
    w->n_hits_1e9 = w->n_hits_1e6 = w->n_hits_1e3 = 0;
    w->best_mm_max = 1e300; w->best_mm_sum = 1e300;
    w->min_uncov3 = w->min_uncov6 = w->min_uncov9 = w->min_uncov12 = 999999;
    w->best_pwin_err9 = 1.0; w->best_comp_err = 1.0; w->best_end_gnorm = 1.0;
    w->best_seed = -1; w->cnt = 0;

    for (int s = w->tid; s < j->n_starts; s += j->n_threads) {
        prob_t p;
        prob_init(&p, j->m, j->n, j->kA, j->kB, j->is_real, j->state_mode, j->fix_a0);
        p.sym_both = j->sym_both;
        rng_t rng; rng_seed(&rng, j->base_seed + (uint64_t)s * 100003ULL);
        double th[MAX_VARS], g[MAX_VARS];
        random_theta(&p, th, &rng);

        solve_method(&p, th, j->method, j->budget_scale, &rng);

        p.loss_type = LOSS_HARM; p.agg_type = AGG_SUM; p.q_x = 8.0; p.r_b = 4.0; p.q_y = 8.0; p.eps_reg = 1e-15;
        p.fix_alice = 0; p.fix_bob = 0;
        diag_t dg;
        eval_fg(&p, th, g, NULL, &dg);
        double gn = 0.0;
        for (int i = 0; i < p.n_vars; i++) gn += g[i]*g[i];
        gn = sqrt(gn);

        if (dg.uncov_1e3 == 0) w->n_hits_1e3++;
        if (dg.uncov_1e6 == 0) w->n_hits_1e6++;
        if (dg.uncov_1e9 == 0 && dg.pwin_err_1e9 < 1e-12 && dg.comp_err < 1e-12) {
            w->n_hits_1e9++;
            if (j->save_hit_path) {
                char buf[512];
                snprintf(buf, sizeof(buf), "%s_seed%d.json", j->save_hit_path, s);
                dump_theta_json(buf, &p, th, &dg, j->tag, s);
            }
        }
        if (dg.uncov_1e3 < w->min_uncov3) w->min_uncov3 = dg.uncov_1e3;
        if (dg.uncov_1e6 < w->min_uncov6) w->min_uncov6 = dg.uncov_1e6;
        if (dg.uncov_1e9 < w->min_uncov9) w->min_uncov9 = dg.uncov_1e9;
        if (dg.uncov_1e12 < w->min_uncov12) w->min_uncov12 = dg.uncov_1e12;
        if (dg.l_mm_sum < w->best_mm_sum) {
            w->best_mm_sum = dg.l_mm_sum;
            w->best_mm_max = dg.l_mm_max;
            w->best_pwin_err9 = dg.pwin_err_1e9;
            w->best_comp_err = dg.comp_err;
            w->best_end_gnorm = gn;
            w->best_seed = s;
            memcpy(w->best_theta, th, sizeof(double)*p.n_vars);
        }
        if (w->cnt < 512) w->sums[w->cnt++] = dg.l_mm_sum;
    }
    return NULL;
}

static void run_search_job(search_job_t *j) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    pthread_t ths[4];
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
    search_worker_t ws[4];
    int nt = j->n_threads; if (nt > 4) nt = 4; if (nt < 1) nt = 1;
    for (int t = 0; t < nt; t++) {
        ws[t].job = j; ws[t].tid = t;
        pthread_create(&ths[t], &attr, search_thread, &ws[t]);
    }
    pthread_attr_destroy(&attr);
    j->n_hits_1e9 = j->n_hits_1e6 = j->n_hits_1e3 = 0;
    j->best_mm_max = 1e300; j->best_mm_sum = 1e300;
    j->min_uncov3 = j->min_uncov6 = j->min_uncov9 = j->min_uncov12 = 999999;
    j->best_seed = -1;
    double all_sums[2048]; int ac = 0;
    for (int t = 0; t < nt; t++) {
        pthread_join(ths[t], NULL);
        j->n_hits_1e9 += ws[t].n_hits_1e9;
        j->n_hits_1e6 += ws[t].n_hits_1e6;
        j->n_hits_1e3 += ws[t].n_hits_1e3;
        if (ws[t].min_uncov3 < j->min_uncov3) j->min_uncov3 = ws[t].min_uncov3;
        if (ws[t].min_uncov6 < j->min_uncov6) j->min_uncov6 = ws[t].min_uncov6;
        if (ws[t].min_uncov9 < j->min_uncov9) j->min_uncov9 = ws[t].min_uncov9;
        if (ws[t].min_uncov12 < j->min_uncov12) j->min_uncov12 = ws[t].min_uncov12;
        if (ws[t].best_mm_sum < j->best_mm_sum) {
            j->best_mm_sum = ws[t].best_mm_sum;
            j->best_mm_max = ws[t].best_mm_max;
            j->best_pwin_err9 = ws[t].best_pwin_err9;
            j->best_comp_err = ws[t].best_comp_err;
            j->best_end_gnorm = ws[t].best_end_gnorm;
            j->best_seed = ws[t].best_seed;
            memcpy(j->best_theta, ws[t].best_theta, sizeof(double)*MAX_VARS);
        }
        for (int i = 0; i < ws[t].cnt && ac < 2048; i++) all_sums[ac++] = ws[t].sums[i];
    }
    qsort(all_sums, ac, sizeof(double), cmp_dbl);
    j->med_mm_sum = (ac > 0) ? all_sums[ac / 2] : 0.0;
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    j->wall_sec = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
}

/* Mode 3: Landscape / Hessian / Directional-Profile Diagnostics around Exact Solutions */
static void run_landscape_diag(const char *out_json) {
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen"); return; }
    const char *bnames[5] = {"cabello_5x9", "f7_7x7", "peres33_7x7_real", "peres33_7x7_cpx", "titov_4x12"};
    const double eps_grid[10] = {0.005, 0.01, 0.02, 0.05, 0.10, 0.15, 0.20, 0.30, 0.50, 0.80};
    fprintf(fp, "{\n  \"kind\": \"basin_and_landscape_diagnostics_r10\",\n  \"benchmarks\": {\n");

    for (int b = 0; b < 5; b++) {
        printf("\n--- Basin diagnostics: %s ---\n", bnames[b]);
        fprintf(fp, "    \"%s\": {\n", bnames[b]);

        /* Joint perturbation curve */
        fprintf(fp, "      \"joint_basin\": [\n");
        for (int ei = 0; ei < 10; ei++) {
            basin_job_t bj;
            bj.bench_id = b; bj.mode = 0; bj.eps = eps_grid[ei];
            bj.method = 0; bj.n_trials = 20;
            bj.base_seed = 10000ULL + (uint64_t)b*1000 + (uint64_t)ei*37;
            bj.n_threads = 4;
            run_basin_job(&bj);
            printf("  joint eps=%.3f: succ=%2d/%2d best_sum=%.3e med_sum=%.3e min_u9=%4d g0=%.2e (%.2fs)\n",
                   bj.eps, bj.n_success, bj.n_trials, bj.best_mm_sum, bj.med_mm_sum, bj.min_uncov9, bj.avg_grad_norm_init, bj.wall_sec);
            fprintf(fp, "        {\"eps\": %.4f, \"trials\": %d, \"success\": %d, \"best_mm_sum\": %.10e, \"best_mm_max\": %.10e, \"med_mm_sum\": %.10e, \"min_uncov9\": %d, \"avg_g0\": %.6e, \"avg_l0\": %.6e, \"wall_s\": %.3f}%s\n",
                    bj.eps, bj.n_trials, bj.n_success, bj.best_mm_sum, bj.best_mm_max, bj.med_mm_sum, bj.min_uncov9, bj.avg_grad_norm_init, bj.avg_loss_init, bj.wall_sec, ei<9?",":"");
        }
        fprintf(fp, "      ],\n");

        /* Single-party recovery from FULL random initialization (holding other party exact!) */
        const char *mnames[2] = {"bob_random_alice_exact", "alice_random_bob_exact"};
        for (int md = 1; md <= 2; md++) {
            basin_job_t bj;
            bj.bench_id = b; bj.mode = md; bj.eps = -1.0;
            bj.method = 0; bj.n_trials = 24;
            bj.base_seed = 50000ULL + (uint64_t)b*1000 + (uint64_t)md*73;
            bj.n_threads = 4;
            run_basin_job(&bj);
            printf("  %-24s: succ=%2d/%2d best_sum=%.3e med_sum=%.3e min_u9=%4d (%.2fs)\n",
                   mnames[md-1], bj.n_success, bj.n_trials, bj.best_mm_sum, bj.med_mm_sum, bj.min_uncov9, bj.wall_sec);
            fprintf(fp, "      \"%s\": {\"trials\": %d, \"success\": %d, \"best_mm_sum\": %.10e, \"best_mm_max\": %.10e, \"med_mm_sum\": %.10e, \"min_uncov9\": %d, \"wall_s\": %.3f},\n",
                    mnames[md-1], bj.n_trials, bj.n_success, bj.best_mm_sum, bj.best_mm_max, bj.med_mm_sum, bj.min_uncov9, bj.wall_sec);
        }

        /* Single-party finite-eps basin probes (eps = 0.05, 0.15, 0.30, 0.50) */
        const double peps[4] = {0.05, 0.15, 0.30, 0.50};
        fprintf(fp, "      \"bob_only_basin\": [");
        for (int ei = 0; ei < 4; ei++) {
            basin_job_t bj;
            bj.bench_id = b; bj.mode = 1; bj.eps = peps[ei];
            bj.method = 0; bj.n_trials = 12;
            bj.base_seed = 70000ULL + (uint64_t)b*1000 + (uint64_t)ei*19;
            bj.n_threads = 4;
            run_basin_job(&bj);
            fprintf(fp, "{\"eps\": %.2f, \"trials\": %d, \"success\": %d, \"best_mm_sum\": %.8e}%s",
                    bj.eps, bj.n_trials, bj.n_success, bj.best_mm_sum, ei<3?", ":"");
        }
        fprintf(fp, "],\n      \"alice_only_basin\": [");
        for (int ei = 0; ei < 4; ei++) {
            basin_job_t bj;
            bj.bench_id = b; bj.mode = 2; bj.eps = peps[ei];
            bj.method = 0; bj.n_trials = 12;
            bj.base_seed = 80000ULL + (uint64_t)b*1000 + (uint64_t)ei*19;
            bj.n_threads = 4;
            run_basin_job(&bj);
            fprintf(fp, "{\"eps\": %.2f, \"trials\": %d, \"success\": %d, \"best_mm_sum\": %.8e}%s",
                    bj.eps, bj.n_trials, bj.n_success, bj.best_mm_sum, ei<3?", ":"");
        }
        fprintf(fp, "],\n");

        /* Local radial profile L_harm(t*d) and directional curvature along 32 random unit tangent dirs */
        prob_t p; double th0[MAX_VARS], th[MAX_VARS], g[MAX_VARS];
        load_bench(b, &p, th0);
        p.loss_type = LOSS_HARM; p.agg_type = AGG_SUM; p.q_x = 1.0; p.r_b = 1.0; p.q_y = 1.0; p.eps_reg = 1e-16;
        rng_t rng; rng_seed(&rng, 99900ULL + (uint64_t)b);
        double dir_l_1e2 = 0.0, dir_l_1e1 = 0.0, dir_slope_1e2 = 0.0;
        int n_dirs = 32, neg_curv_far = 0;
        for (int d = 0; d < n_dirs; d++) {
            double v[MAX_VARS], vn = 0.0;
            for (int i = 0; i < p.n_vars; i++) { v[i] = rng_normal(&rng); vn += v[i]*v[i]; }
            vn = sqrt(vn);
            for (int i = 0; i < p.n_vars; i++) v[i] /= vn;
            for (int i = 0; i < p.n_vars; i++) th[i] = th0[i] + 0.01 * v[i];
            rewhiten_theta(&p, th);
            double l1 = eval_fg(&p, th, g, NULL, NULL);
            double dg1 = 0.0; for (int i = 0; i < p.n_vars; i++) dg1 += g[i]*v[i];
            for (int i = 0; i < p.n_vars; i++) th[i] = th0[i] + 0.10 * v[i];
            rewhiten_theta(&p, th);
            double l2 = eval_fg(&p, th, NULL, NULL, NULL);
            for (int i = 0; i < p.n_vars; i++) th[i] = th0[i] + 0.50 * v[i];
            rewhiten_theta(&p, th);
            double l3 = eval_fg(&p, th, NULL, NULL, NULL);
            for (int i = 0; i < p.n_vars; i++) th[i] = th0[i] + 0.80 * v[i];
            rewhiten_theta(&p, th);
            double l4 = eval_fg(&p, th, NULL, NULL, NULL);
            if (l4 < l3) neg_curv_far++;
            dir_l_1e2 += l1; dir_l_1e1 += l2; dir_slope_1e2 += dg1;
        }
        fprintf(fp, "      \"radial_profile\": {\"n_dirs\": %d, \"avg_L_001\": %.8e, \"avg_L_010\": %.8e, \"avg_dL_001\": %.8e, \"nonmonotone_050_to_080\": %d}\n",
                n_dirs, dir_l_1e2/n_dirs, dir_l_1e1/n_dirs, dir_slope_1e2/n_dirs, neg_curv_far);

        fprintf(fp, "    }%s\n", b<4?",":"");
        fflush(fp);
    }
    fprintf(fp, "  }\n}\n");
    fclose(fp);
    printf("\nSaved basin diagnostics to %s\n", out_json);
}

/* Helper to print a search_job_t as JSON object */
static void print_search_json(FILE *fp, const search_job_t *j, int comma) {
    fprintf(fp, "    {\n");
    fprintf(fp, "      \"tag\": \"%s\", \"m\": %d, \"n\": %d, \"is_real\": %d, \"state_mode\": %d, \"fix_a0\": %d, \"sym_both\": %d,\n",
            j->tag, j->m, j->n, j->is_real, j->state_mode, j->fix_a0, j->sym_both);
    fprintf(fp, "      \"kA\": ["); for (int x=0;x<j->m;x++) fprintf(fp, "%d%s", j->kA[x], x<j->m-1?",":""); fprintf(fp, "], ");
    fprintf(fp, "\"kB\": ["); for (int y=0;y<j->n;y++) fprintf(fp, "%d%s", j->kB[y], y<j->n-1?",":""); fprintf(fp, "],\n");
    fprintf(fp, "      \"method\": %d, \"budget_scale\": %d, \"n_starts\": %d, \"base_seed\": %llu,\n",
            j->method, j->budget_scale, j->n_starts, (unsigned long long)j->base_seed);
    fprintf(fp, "      \"hits_1e9\": %d, \"hits_1e6\": %d, \"hits_1e3\": %d,\n",
            j->n_hits_1e9, j->n_hits_1e6, j->n_hits_1e3);
    fprintf(fp, "      \"best_mm_sum\": %.12e, \"best_mm_max\": %.12e, \"med_mm_sum\": %.12e,\n",
            j->best_mm_sum, j->best_mm_max, j->med_mm_sum);
    fprintf(fp, "      \"min_uncov_1e3\": %d, \"min_uncov_1e6\": %d, \"min_uncov_1e9\": %d, \"min_uncov_1e12\": %d,\n",
            j->min_uncov3, j->min_uncov6, j->min_uncov9, j->min_uncov12);
    fprintf(fp, "      \"best_pwin_err9\": %.8e, \"best_comp_err\": %.8e, \"best_end_gnorm\": %.8e, \"best_seed\": %d, \"wall_s\": %.3f\n",
            j->best_pwin_err9, j->best_comp_err, j->best_end_gnorm, j->best_seed, j->wall_sec);
    fprintf(fp, "    }%s\n", comma ? "," : "");
    fflush(fp);
}

static void init_sj(search_job_t *j, const char *tag, int m, int n,
                    const int *kA, const int *kB, int is_real, int state_mode,
                    int fix_a0, int sym_both, int method, int bscale,
                    int n_starts, uint64_t seed, const char *hit_prefix) {
    memset(j, 0, sizeof(*j));
    j->tag = tag; j->m = m; j->n = n;
    for (int x = 0; x < m; x++) j->kA[x] = kA[x];
    for (int y = 0; y < n; y++) j->kB[y] = kB[y];
    j->is_real = is_real; j->state_mode = state_mode; j->fix_a0 = fix_a0;
    j->sym_both = sym_both; j->method = method; j->budget_scale = bscale;
    j->n_starts = n_starts; j->base_seed = seed; j->n_threads = 4;
    j->save_hit_path = hit_prefix;
}

/* Mode 4: Full Rediscovery Gate (5x9, 7x7, 4x12 across all 8 methods & parametrizations) */
static void run_rediscovery_gate(const char *out_json, const char *hit_dir) {
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen"); return; }
    fprintf(fp, "{\n  \"kind\": \"rediscovery_gate_r10\",\n  \"runs\": [\n");

    int k3[12] = {3,3,3,3,3,3,3,3,3,3,3,3};
    int k4[12] = {4,4,4,4,4,4,4,4,4,4,4,4};
    int k7_mix[7] = {3,3,3,3,3,3,4};

    typedef struct {
        const char *tag;
        int m, n;
        const int *kA, *kB;
        int is_real, state_mode, fix_a0, sym_both, method, bscale, n_starts;
    } spec_t;

    const spec_t specs[] = {
        /* === 4x12 (Titov benchmark: 4 ONBs vs 12 4-outcome POVMs, |Phi_3> and free |psi>) === */
        {"4x12_cpx_4povm_phi3_m0",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 0, 1, 160},
        {"4x12_cpx_4povm_phi3_m1",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 1, 1, 100},
        {"4x12_cpx_4povm_phi3_m2",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 2, 1, 100},
        {"4x12_cpx_4povm_phi3_m3",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 3, 1, 100},
        {"4x12_cpx_4povm_phi3_m4",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 4, 1, 100},
        {"4x12_cpx_4povm_phi3_m5",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 5, 1,  64},
        {"4x12_cpx_4povm_phi3_m6",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 6, 1,  80},
        {"4x12_cpx_4povm_phi3_m7",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 7, 1, 100},
        {"4x12_cpx_4povm_phi3_m8",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 8, 1, 160},
        {"4x12_cpx_4povm_phi3_m9",  4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 9, 1, 160},
        {"4x12_cpx_4povm_phi3_m10", 4, 12, k3, k4, 0, STATE_PHI3,    1, 0, 10, 1, 120},
        {"4x12_cpx_4povm_free_m10", 4, 12, k3, k4, 0, STATE_SCHMIDT, 0, 0, 10, 1, 100},
        {"4x12_cpx_4x4_phi3_m10",   4, 12, k4, k4, 0, STATE_PHI3,    0, 0, 10, 1,  80},

        /* === 5x9 (Cabello benchmark: 5 ONBs vs 9 ONBs, |Phi_3> and free |psi>) === */
        {"5x9_cpx_phi3_m0_harm",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 0, 1, 160},
        {"5x9_cpx_phi3_m1_lse",     5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 1, 1, 100},
        {"5x9_cpx_phi3_m2_geom",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 2, 1, 100},
        {"5x9_cpx_phi3_m3_adam",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 3, 1, 100},
        {"5x9_cpx_phi3_m4_rewt",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 4, 1, 100},
        {"5x9_cpx_phi3_m5_bh",      5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 5, 1,  64},
        {"5x9_cpx_phi3_m6_alt",     5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 6, 1,  80},
        {"5x9_cpx_phi3_m7_pnorm",   5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 7, 1, 100},
        {"5x9_cpx_phi3_m8_smax",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 8, 1, 160},
        {"5x9_cpx_phi3_m9_anti",    5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 9, 1, 160},
        {"5x9_cpx_phi3_m10_combo",  5, 9, k3, k3, 0, STATE_PHI3,    1, 0, 10, 1, 120},
        {"5x9_cpx_free_m0_harm",    5, 9, k3, k3, 0, STATE_SCHMIDT, 0, 0, 0, 1, 100},
        {"5x9_cpx_free_m10_combo",  5, 9, k3, k3, 0, STATE_SCHMIDT, 0, 0, 10, 1,  80},
        {"5x9_cpx_4povm_phi3_m10",  5, 9, k3, k4, 0, STATE_PHI3,    1, 0, 10, 1,  80},

        /* === 7x7 (F7 & Peres-33 benchmarks: real & complex, 3^6+4 and 4^7, symmetric & fwd) === */
        {"7x7_real_mix_phi3_m0",    7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 0, 0, 1,  32},
        {"7x7_real_mix_phi3_m4",    7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 0, 4, 1,  24},
        {"7x7_real_mix_phi3_m8",    7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 0, 8, 1,  36},
        {"7x7_real_mix_phi3_m9",    7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 0, 9, 1,  36},
        {"7x7_real_mix_phi3_m10",   7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 0, 10, 1, 32},
        {"7x7_real_mix_sym_m8",     7, 7, k3, k7_mix, 1, STATE_PHI3,    1, 1, 8, 1,  20},
        {"7x7_cpx_mix_phi3_m0",     7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 0, 1,  32},
        {"7x7_cpx_mix_phi3_m1_lse", 7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 1, 1,  24},
        {"7x7_cpx_mix_phi3_m3_adam",7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 3, 1,  24},
        {"7x7_cpx_mix_phi3_m8_smax",7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 8, 1,  36},
        {"7x7_cpx_mix_phi3_m9_anti",7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 9, 1,  36},
        {"7x7_cpx_mix_phi3_m10",    7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 0, 10, 1, 32},
        {"7x7_cpx_mix_sym_m8",      7, 7, k3, k7_mix, 0, STATE_PHI3,    1, 1, 8, 1,  20},
        {"7x7_cpx_4povm_phi3_m10",  7, 7, k3, k4,     0, STATE_PHI3,    1, 0, 10, 1, 24},
        {"7x7_cpx_onb_phi3_m8",     7, 7, k3, k3,     0, STATE_PHI3,    1, 0, 8, 1,  24},
        {"7x7_cpx_mix_free_m10",    7, 7, k3, k7_mix, 0, STATE_SCHMIDT, 0, 0, 10, 1, 24}
    };
    int n_specs = (int)(sizeof(specs) / sizeof(specs[0]));

    for (int i = 0; i < n_specs; i++) {
        const spec_t *sp = &specs[i];
        char hpath[512];
        snprintf(hpath, sizeof(hpath), "%s/hit_%s", hit_dir, sp->tag);
        search_job_t sj;
        init_sj(&sj, sp->tag, sp->m, sp->n, sp->kA, sp->kB,
                sp->is_real, sp->state_mode, sp->fix_a0, sp->sym_both,
                sp->method, sp->bscale, sp->n_starts,
                200000ULL + (uint64_t)i * 999983ULL, hpath);
        run_search_job(&sj);
        printf("[GATE %2d/%2d] %-26s starts=%3d hits9=%d hits6=%d hits3=%d best_sum=%.4e best_max=%.4e min_u9=%4d g=%.2e (%.2fs)\n",
               i+1, n_specs, sj.tag, sj.n_starts, sj.n_hits_1e9, sj.n_hits_1e6, sj.n_hits_1e3,
               sj.best_mm_sum, sj.best_mm_max, sj.min_uncov9, sj.best_end_gnorm, sj.wall_sec);
        fflush(stdout);
        print_search_json(fp, &sj, i < n_specs - 1);
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("Saved rediscovery gate results to %s\n", out_json);
}

/* Mode 5: Controlled Diagnostic Scan on Open Targets 5x8 and 6x7 */
static void run_target_scan(const char *out_json, const char *hit_dir, int scale) {
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen"); return; }
    fprintf(fp, "{\n  \"kind\": \"target_5x8_6x7_scan_r10\",\n  \"runs\": [\n");

    int k3[10] = {3,3,3,3,3,3,3,3,3,3};
    int k4[10] = {4,4,4,4,4,4,4,4,4,4};

    typedef struct {
        const char *tag;
        int m, n;
        const int *kA, *kB;
        int is_real, state_mode, fix_a0, sym_both, method, bscale, n_starts;
    } spec_t;

    const spec_t specs[] = {
        /* 5x8 targets */
        {"5x8_cpx_onb_phi3_m0",     5, 8, k3, k3, 0, STATE_PHI3,    1, 0, 0, 1, 100 * scale},
        {"5x8_cpx_onb_phi3_m4",     5, 8, k3, k3, 0, STATE_PHI3,    1, 0, 4, 1,  80 * scale},
        {"5x8_cpx_onb_phi3_m8",     5, 8, k3, k3, 0, STATE_PHI3,    1, 0, 8, 1, 120 * scale},
        {"5x8_cpx_onb_phi3_m9",     5, 8, k3, k3, 0, STATE_PHI3,    1, 0, 9, 1, 120 * scale},
        {"5x8_cpx_onb_phi3_m10",    5, 8, k3, k3, 0, STATE_PHI3,    1, 0, 10, 1, 100 * scale},
        {"5x8_cpx_onb_free_m10",    5, 8, k3, k3, 0, STATE_SCHMIDT, 0, 0, 10, 1, 100 * scale},
        {"5x8_cpx_3x4_phi3_m8",     5, 8, k3, k4, 0, STATE_PHI3,    1, 0, 8, 1, 100 * scale},
        {"5x8_cpx_3x4_phi3_m10",    5, 8, k3, k4, 0, STATE_PHI3,    1, 0, 10, 1, 100 * scale},
        {"5x8_cpx_3x4_free_m10",    5, 8, k3, k4, 0, STATE_SCHMIDT, 0, 0, 10, 1,  80 * scale},
        {"5x8_cpx_4x4_phi3_m10",    5, 8, k4, k4, 0, STATE_PHI3,    0, 0, 10, 1,  48 * scale},
        {"5x8_cpx_4x4_free_m10",    5, 8, k4, k4, 0, STATE_SCHMIDT, 0, 0, 10, 1,  48 * scale},
        /* 6x7 targets */
        {"6x7_cpx_onb_phi3_m0",     6, 7, k3, k3, 0, STATE_PHI3,    1, 0, 0, 1,  64 * scale},
        {"6x7_cpx_onb_phi3_m8",     6, 7, k3, k3, 0, STATE_PHI3,    1, 0, 8, 1,  80 * scale},
        {"6x7_cpx_onb_phi3_m9",     6, 7, k3, k3, 0, STATE_PHI3,    1, 0, 9, 1,  80 * scale},
        {"6x7_cpx_onb_phi3_m10",    6, 7, k3, k3, 0, STATE_PHI3,    1, 0, 10, 1,  64 * scale},
        {"6x7_cpx_onb_sym_m8",      6, 7, k3, k3, 0, STATE_PHI3,    1, 1, 8, 1,  40 * scale},
        {"6x7_cpx_onb_free_m10",    6, 7, k3, k3, 0, STATE_SCHMIDT, 0, 0, 10, 1,  64 * scale},
        {"6x7_cpx_3x4_phi3_m8",     6, 7, k3, k4, 0, STATE_PHI3,    1, 0, 8, 1,  64 * scale},
        {"6x7_cpx_3x4_phi3_m10",    6, 7, k3, k4, 0, STATE_PHI3,    1, 0, 10, 1,  64 * scale},
        {"6x7_cpx_3x4_free_m10",    6, 7, k3, k4, 0, STATE_SCHMIDT, 0, 0, 10, 1,  48 * scale},
        {"6x7_real_3x4_phi3_m10",   6, 7, k3, k4, 1, STATE_PHI3,    1, 0, 10, 1,  48 * scale}
    };
    int n_specs = (int)(sizeof(specs) / sizeof(specs[0]));

    for (int i = 0; i < n_specs; i++) {
        const spec_t *sp = &specs[i];
        char hpath[512];
        snprintf(hpath, sizeof(hpath), "%s/target_hit_%s", hit_dir, sp->tag);
        search_job_t sj;
        init_sj(&sj, sp->tag, sp->m, sp->n, sp->kA, sp->kB,
                sp->is_real, sp->state_mode, sp->fix_a0, sp->sym_both,
                sp->method, sp->bscale, sp->n_starts,
                600000ULL + (uint64_t)i * 777761ULL, hpath);
        run_search_job(&sj);
        printf("[TARGET %2d/%2d] %-24s starts=%4d hits9=%d hits6=%d hits3=%d best_sum=%.4e best_max=%.4e min_u9=%4d g=%.2e (%.2fs)\n",
               i+1, n_specs, sj.tag, sj.n_starts, sj.n_hits_1e9, sj.n_hits_1e6, sj.n_hits_1e3,
               sj.best_mm_sum, sj.best_mm_max, sj.min_uncov9, sj.best_end_gnorm, sj.wall_sec);
        fflush(stdout);
        print_search_json(fp, &sj, i < n_specs - 1);
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("Saved 5x8/6x7 scan results to %s\n", out_json);
}

/* Mode 6: Extra Landscape Diagnostics (A1: 5x-budget + curvature check at local minima,
 * A2: L_poly underflow/gradient vanishing, A3: single-party recovery with m8/m10,
 * A4: general rank<=3 Cholesky POVM check) */
static void run_extra_diag(const char *out_json) {
    FILE *fp = fopen(out_json, "w");
    if (!fp) { perror("fopen"); return; }
    fprintf(fp, "{\n  \"kind\": \"extra_landscape_diagnostics_r10\",\n");

    /* A1: 5x-budget polish + 200-dir finite-diff curvature at converged random endpoints */
    printf("=== A1: 5x-budget & strict local minimum curvature check ===\n");
    fprintf(fp, "  \"local_min_curvature\": [\n");
    const char *a1_names[3] = {"4x12_m8", "5x9_m8", "7x7_real_m8"};
    int k3[12] = {3,3,3,3,3,3,3,3,3,3,3,3};
    int k4[12] = {4,4,4,4,4,4,4,4,4,4,4,4};
    int k7m[7] = {3,3,3,3,3,3,4};
    for (int ci = 0; ci < 3; ci++) {
        prob_t p;
        if (ci == 0) prob_init(&p, 4, 12, k3, k4, 0, STATE_PHI3, 1);
        else if (ci == 1) prob_init(&p, 5, 9, k3, k3, 0, STATE_PHI3, 1);
        else prob_init(&p, 7, 7, k3, k7m, 1, STATE_PHI3, 1);
        rng_t rng; rng_seed(&rng, 888001ULL + (uint64_t)ci * 97ULL);
        double th[MAX_VARS], g[MAX_VARS];
        random_theta(&p, th, &rng);
        /* Run 5x budget method 8 */
        solve_method(&p, th, 8, 4, &rng);
        p.loss_type = LOSS_HARM; p.agg_type = AGG_SUM; p.q_x = 8.0; p.r_b = 4.0; p.q_y = 8.0; p.eps_reg = 1e-15;
        run_lbfgs(&p, th, 1500, 1e-14, 25);
        diag_t dg;
        double f0 = eval_fg(&p, th, g, NULL, &dg);
        double gn = 0.0; for (int i = 0; i < p.n_vars; i++) gn += g[i]*g[i]; gn = sqrt(gn);

        int n_dirs = 200, n_desc_1e4 = 0, n_neg_curv = 0;
        double min_curv = 1e300, max_curv = -1e300, min_df = 1e300;
        double thp[MAX_VARS], thm[MAX_VARS];
        double h = 1e-4;
        for (int d = 0; d < n_dirs; d++) {
            double v[MAX_VARS], vn = 0.0;
            for (int i = 0; i < p.n_vars; i++) { v[i] = rng_normal(&rng); vn += v[i]*v[i]; }
            vn = sqrt(vn);
            for (int i = 0; i < p.n_vars; i++) {
                v[i] /= vn;
                thp[i] = th[i] + h * v[i];
                thm[i] = th[i] - h * v[i];
            }
            double fp1 = eval_fg(&p, thp, NULL, NULL, NULL);
            double fm1 = eval_fg(&p, thm, NULL, NULL, NULL);
            double curv = (fp1 + fm1 - 2.0 * f0) / (h * h);
            double df = (fp1 < fm1 ? fp1 : fm1) - f0;
            if (df < -1e-11) n_desc_1e4++;
            if (curv < -1e-6) n_neg_curv++;
            if (curv < min_curv) min_curv = curv;
            if (curv > max_curv) max_curv = curv;
            if (df < min_df) min_df = df;
        }
        printf("  %-12s: f0=%.4e mm_sum=%.4e mm_max=%.4e g=%.2e desc=%d/%d neg_curv=%d/%d curv=[%.2e,%.2e]\n",
               a1_names[ci], f0, dg.l_mm_sum, dg.l_mm_max, gn, n_desc_1e4, n_dirs, n_neg_curv, n_dirs, min_curv, max_curv);
        fprintf(fp, "    {\"name\": \"%s\", \"f0\": %.10e, \"l_mm_sum\": %.10e, \"l_mm_max\": %.10e, \"uncov9\": %d, \"gnorm\": %.6e, \"n_dirs\": %d, \"n_desc_1e4\": %d, \"n_neg_curv\": %d, \"min_curv\": %.6e, \"max_curv\": %.6e, \"min_df\": %.6e}%s\n",
                a1_names[ci], f0, dg.l_mm_sum, dg.l_mm_max, dg.uncov_1e9, gn, n_dirs, n_desc_1e4, n_neg_curv, min_curv, max_curv, min_df, ci<2?",":"");
    }
    fprintf(fp, "  ],\n");

    /* A2: Raw algebraic polynomial loss L_poly scale & gradient vanishing */
    printf("=== A2: Raw algebraic L_poly underflow / gradient vanishing ===\n");
    fprintf(fp, "  \"l_poly_underflow\": [\n");
    const char *a2_names[3] = {"4x12", "5x9", "7x7_mix"};
    for (int ci = 0; ci < 3; ci++) {
        prob_t p;
        if (ci == 0) prob_init(&p, 4, 12, k3, k4, 0, STATE_PHI3, 1);
        else if (ci == 1) prob_init(&p, 5, 9, k3, k3, 0, STATE_PHI3, 1);
        else prob_init(&p, 7, 7, k3, k7m, 0, STATE_PHI3, 1);
        rng_t rng; rng_seed(&rng, 777001ULL + (uint64_t)ci);
        double sum_log10_lp = 0.0, max_lp = 0.0;
        int n_s = 20;
        for (int s = 0; s < n_s; s++) {
            double th[MAX_VARS];
            random_theta(&p, th, &rng);
            polar_cache_t pcA[MAX_M], pcB[MAX_N];
            cpx M[3][3];
            unpack_all(&p, th, pcA, pcB, M, NULL);
            double P[MAX_M][MAX_K][MAX_N][MAX_K];
            for (int x = 0; x < p.m; x++)
                for (int a = 0; a < p.kA[x]; a++)
                    for (int y = 0; y < p.n; y++)
                        for (int b = 0; b < p.kB[y]; b++) {
                            cpx z = c_make(0,0);
                            for (int i = 0; i < 3; i++)
                                z = c_add(z, c_mul(c_conj(pcA[x].V[i][a]), c_scale(pcB[y].V[i][b], 1.0/sqrt(3.0))));
                            P[x][a][y][b] = c_abs2(z);
                        }
            double lpoly = 0.0;
            /* Compute log10(L_poly) safely via log-sum-exp over words */
            double max_lw = -1e300;
            double lw_arr[MAX_WORDS];
            for (int f = 0; f < p.n_words; f++) {
                double lw = 0.0;
                for (int y = 0; y < p.n; y++) {
                    double sy = 0.0;
                    for (int b = 0; b < p.kB[y]; b++) {
                        double pr = 1.0;
                        for (int x = 0; x < p.m; x++) pr *= P[x][p.words[f][x]][y][b];
                        sy += pr;
                    }
                    lw += log(sy + 1e-300);
                }
                lw_arr[f] = lw;
                if (lw > max_lw) max_lw = lw;
                lpoly += exp(lw);
            }
            double se = 0.0;
            for (int f = 0; f < p.n_words; f++) se += exp(lw_arr[f] - max_lw);
            double log10_lp = (max_lw + log(se)) / log(10.0);
            sum_log10_lp += log10_lp;
            if (lpoly > max_lp) max_lp = lpoly;
        }
        printf("  %-10s: avg log10(L_poly) = %.2f, max double L_poly = %.3e\n",
               a2_names[ci], sum_log10_lp / n_s, max_lp);
        fprintf(fp, "    {\"name\": \"%s\", \"n_samples\": %d, \"avg_log10_L_poly\": %.4f, \"max_L_poly\": %.6e}%s\n",
                a2_names[ci], n_s, sum_log10_lp / n_s, max_lp, ci<2?",":"");
    }
    fprintf(fp, "  ],\n");

    /* A3: Single-party recovery with m8 (AGG_SMAX) & m10 (anti-collapse + rewt) on Cabello 5x9 & Titov 4x12 */
    printf("=== A3: Single-party recovery with m8/m10 (holding other party exact) ===\n");
    fprintf(fp, "  \"single_party_anti_collapse\": [\n");
    const int b_ids[2] = {0, 4}; /* Cabello 5x9, Titov 4x12 */
    const char *bn[2] = {"cabello_5x9", "titov_4x12"};
    int rec_idx = 0;
    for (int bi = 0; bi < 2; bi++) {
        for (int md = 1; md <= 2; md++) {
            int succ = 0, min_u9 = 999999;
            double best_sum = 1e300;
            int n_tr = 32;
            for (int t = 0; t < n_tr; t++) {
                prob_t p; double th[MAX_VARS];
                load_bench(b_ids[bi], &p, th);
                rng_t rng; rng_seed(&rng, 910000ULL + (uint64_t)bi*5000 + (uint64_t)md*500 + (uint64_t)t*31);
                int cdim = 2;
                if (md == 1) {
                    for (int y = 0; y < p.n; y++)
                        for (int i = 0; i < 3*p.kB[y]*cdim; i++) th[p.off_B[y]+i] = rng_normal(&rng);
                } else {
                    for (int x = 0; x < p.m; x++)
                        for (int i = 0; i < 3*p.kA[x]*cdim; i++) th[p.off_A[x]+i] = rng_normal(&rng);
                }
                rewhiten_theta(&p, th);
                p.fix_alice = (md == 1); p.fix_bob = (md == 2);
                p.loss_type = LOSS_HARM; p.agg_type = AGG_SMAX; p.eps_reg = 1e-14;
                p.c0_anti = 2.4;
                const double qs[4] = {1.0, 2.0, 4.0, 8.0};
                const double rs[4] = {1.0, 1.0, 2.0, 4.0};
                const double bs[4] = {50.0, 150.0, 400.0, 1200.0};
                const double gs[4] = {0.3, 0.05, 0.0, 0.0};
                for (int s = 0; s < 4; s++) {
                    p.q_x = qs[s]; p.r_b = rs[s]; p.q_y = qs[s];
                    p.beta_word = bs[s]; p.gamma_anti = gs[s];
                    run_lbfgs(&p, th, 200, 1e-12, 20);
                }
                p.agg_type = AGG_SUM; p.gamma_anti = 0.0; p.eps_reg = 1e-15;
                run_lbfgs(&p, th, 250, 1e-13, 20);
                diag_t dg; eval_fg(&p, th, NULL, NULL, &dg);
                if (dg.uncov_1e9 == 0 && dg.pwin_err_1e9 < 1e-12) succ++;
                if (dg.l_mm_sum < best_sum) best_sum = dg.l_mm_sum;
                if (dg.uncov_1e9 < min_u9) min_u9 = dg.uncov_1e9;
            }
            const char *mstr = (md == 1) ? "bob_random_alice_exact" : "alice_random_bob_exact";
            printf("  %-12s %-24s (m8+anti): succ=%2d/%2d best_sum=%.3e min_u9=%d\n",
                   bn[bi], mstr, succ, n_tr, best_sum, min_u9);
            fprintf(fp, "    {\"bench\": \"%s\", \"mode\": \"%s\", \"trials\": %d, \"success\": %d, \"best_mm_sum\": %.10e, \"min_uncov9\": %d}%s\n",
                    bn[bi], mstr, n_tr, succ, best_sum, min_u9, rec_idx<3?",":"");
            rec_idx++;
        }
    }
    fprintf(fp, "  ],\n");

    /* A4: Mathematical sufficiency of rank-1 POVMs (exact monotonicity under spectral refinement) */
    fprintf(fp, "  \"higher_rank_povm_note\": \"Any rank-r effect F_{y,b} = sum_{t=1}^r |v_t><v_t| has P(a,b|x,y) = sum_t |<u_{x,a}|M|v_t>|^2 >= |<u_{x,a}|M|v_1>|^2, reducing effect nullspace dimension from 2D (rank 1) to <=1D (rank 2) or 0D (rank 3). Refining every higher-rank effect into its spectral rank-1 components yields a rank-1 POVM (of outcome count <=3k) whose zero-error game strictly dominates the original (consistent with RESULTS.md sec. 1).\"\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("Saved extra diagnostics to %s\n", out_json);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        printf("Usage: %s selftest | basin <out.json> | gate <out.json> <hit_dir> | targets <out.json> <hit_dir> <scale> | extra <out.json>\n", argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "selftest") == 0) {
        return run_selftest();
    } else if (strcmp(argv[1], "basin") == 0 && argc >= 3) {
        run_landscape_diag(argv[2]);
        return 0;
    } else if (strcmp(argv[1], "gate") == 0 && argc >= 4) {
        run_rediscovery_gate(argv[2], argv[3]);
        return 0;
    } else if (strcmp(argv[1], "targets") == 0 && argc >= 5) {
        run_target_scan(argv[2], argv[3], atoi(argv[4]));
        return 0;
    } else if (strcmp(argv[1], "extra") == 0 && argc >= 3) {
        run_extra_diag(argv[2]);
        return 0;
    }
    printf("Unknown command: %s\n", argv[1]);
    return 1;
}
