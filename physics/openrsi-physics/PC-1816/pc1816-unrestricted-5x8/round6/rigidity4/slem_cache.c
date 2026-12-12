/* Generation-only fast 3x3 Hermitian Sylvester dual pool scanner (NOT used by any verifier!).
 * Compile: /usr/bin/clang -O3 -shared -fPIC slem_cache.c -o slem_cache.so
 */
#include <stddef.h>
#include <stdint.h>

static inline int is_hpd3(
    double a00, double a11, double a22,
    double r01, double i01, double r02, double i02, double r12, double i12,
    double tol)
{
    double b0 = a00 - tol;
    if (b0 <= 0.0) return 0;
    double b1 = a11 - tol;
    double n01 = r01 * r01 + i01 * i01;
    if (b0 * b1 - n01 <= 0.0) return 0;
    double b2 = a22 - tol;
    if (b2 <= 0.0) return 0;
    double n02 = r02 * r02 + i02 * i02;
    double n12 = r12 * r12 + i12 * i12;
    double rt = (r01 * r12 - i01 * i12) * r02 + (r01 * i12 + i01 * r12) * i02;
    return (b0 * b1 * b2 + 2.0 * rt - b0 * n12 - b1 * n02 - b2 * n01) > 0.0;
}

/* Scan n_certs certificates (newest first: n_certs-1 down to 0).
 * Each cert c occupies items [offsets[c], offsets[c+1]).
 * Each item has: k3[i] in {0,1,2}, data[10*i + 0..9] = (lam, h0, h1, h2, h3, h4, h5, h6, h7, h8).
 * S27 has 3 blocks of 9 doubles: (s00, s11, s22, r01, i01, r02, i02, r12, i12).
 * Returns index c >= 0 of first matching cert, or -1 if none.
 */
int scan_pool_hpd3(
    int n_certs,
    const int32_t *offsets,
    const int32_t *k3,
    const double *data,
    const double *S27,
    double tol)
{
    for (int c = n_certs - 1; c >= 0; --c) {
        int s = offsets[c];
        int e = offsets[c + 1];
        int ok = 1;
        for (int i = s; i < e; ++i) {
            const double *h = data + (size_t)i * 10;
            const double *S = S27 + (size_t)k3[i] * 9;
            double li = h[0];
            if (!is_hpd3(
                    h[1] + li * S[0], h[2] + li * S[1], h[3] + li * S[2],
                    h[4] + li * S[3], h[5] + li * S[4],
                    h[6] + li * S[5], h[7] + li * S[6],
                    h[8] + li * S[7], h[9] + li * S[8], tol)) {
                ok = 0;
                break;
            }
        }
        if (ok) return c;
    }
    return -1;
}
