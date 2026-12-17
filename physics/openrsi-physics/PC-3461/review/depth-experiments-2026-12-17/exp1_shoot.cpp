// exp1_shoot.cpp -- one regular shot from an axis, for Experiment 1 (depth threshold).
//
// Units Lambda = -1, c = 1, unit inward slope Q'(0) = 1 at the shooting axis, data (g, p, K).
// The shot is integrated in proper distance s (ds = dx / sqrt Q) in the polynomial variables
// of UNIFORM_SHOT.md eq. (6):
//     r = Q_x/q, G, A = q G_x, u = q^2 G_xx, v = -q^3 W,   q = sqrt Q, W = G_xxx/G,
//     r' = 6G - 2 - r^2/2,  G' = A,  A' = rA/2 + u,  u' = r u - G v,  v' = 10 u - 3 r v/2.
// K enters only through the axis jets a0 = p - 2g(1-g), d0 = K/(2gp) - 2(1-g)(p-g).
// The axis germ is a power series in the volume coordinate x (order 40), evaluated at x0 = 1e-4;
// the s-system is integrated by a Taylor method of order 28 in long double (64-bit mantissa).
//
// Outputs of shot():
//   * the side of the stable surface of E_+ = (r, G, A, u, v) = (2 gamma, m, 0, 0, 0), from the
//     finite witness of research/detached/general/halfline_order.md section 3:
//       G^2 P > A(K) = 2 m^3 (1-m)  -> escape side (Phi > 0),
//       U_s < 0 or r < -2           -> return side (Phi < 0);
//   * on the return side, the real phase I of UNIFORM_SHOT.md eq. (7): the lifted angle of
//     (u, v)/d0 at the cut r = -32, minus arctan(h_R/32), over pi. The regular right-end ratio h_R
//     is obtained from the end system UNIFORM_SHOT.md eq. (4) by a power series in t about the
//     right axis, matched to (G, rA, r^2 u) at t = 1/1024 by fixed-point iteration.
//     Order-n solutions are exactly I = n + 1 (away from the affine locus).
//   * optionally, two tangent vectors d/d(log g), d/d(log p) at fixed K (variational equations),
//     and the projections  e^{-gamma s} l . dX(s)  on the unstable left eigenvector l of E_+,
//     whose limit is the gradient of the normalized stable offset Phi~ (see exp1_depth.py).
//
// Build:  clang++ -O3 -std=c++20 -shared -fPIC exp1_shoot.cpp -o libexp1shoot.so
#include <cmath>
#include <cstring>
#include <algorithm>

typedef long double ld;
static const int NT = 28;      // Taylor order of the s-integrator
static const int NG = 40;      // order of the axis germ series
static const int NS = 30;      // order of the right-end t-series
static ld ETA = 1e-3L;         // exit section: unstable coordinate l.(X - E+) = -ETA

static ld upper_root(ld K) {
    ld lo = 1.0L/3, hi = 0.5L;
    for (int i = 0; i < 200; i++) {
        ld m = (lo + hi)/2;
        ld f = 8*m*m*m*(1 - m)*(1 - m)*(1 - 2*m);
        if (f > K) lo = m; else hi = m;
    }
    return (lo + hi)/2;
}

// ------------------------------------------------------------------------- axis germ in x
// Q'' = 6G - 2, G''' = G W, Q W' + 3 Q' W + 10 G'' = 0, Q(0)=0, Q'(0)=1, G(0)=g, G'(0)=a0, G''(0)=d0.
static void germ(ld g, ld p, ld K, ld x0, ld* X, ld* s0, ld* logq0) {
    ld Q[NG + 6], G[NG + 6], W[NG + 6];
    for (int i = 0; i < NG + 6; i++) Q[i] = G[i] = W[i] = 0;
    ld a0 = p - 2*g*(1 - g);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    Q[0] = 0; Q[1] = 1; G[0] = g; G[1] = a0; G[2] = d0/2;
    Q[2] = (6*G[0] - 2)/2;
    Q[3] = 6*G[1]/6;
    for (int k = 0; k < NG; k++) {
        ld s = 10*(ld)(k + 2)*(k + 1)*G[k + 2];
        for (int i = 2; i <= k; i++) s += Q[i]*(k - i + 1)*W[k - i + 1];
        for (int i = 1; i <= k; i++) s += 3*(ld)(i + 1)*Q[i + 1]*W[k - i];
        W[k] = -s/(k + 3);
        ld gw = 0;
        for (int i = 0; i <= k; i++) gw += G[i]*W[k - i];
        G[k + 3] = gw/((ld)(k + 1)*(k + 2)*(k + 3));
        Q[k + 4] = 6*G[k + 2]/((ld)(k + 4)*(k + 3));
    }
    // evaluate (Horner)
    ld q0 = 0, q1 = 0, g0 = 0, g1 = 0, g2 = 0, w0 = 0;
    for (int k = NG + 3; k >= 0; k--) q0 = q0*x0 + Q[k];
    for (int k = NG + 3; k >= 1; k--) q1 = q1*x0 + k*Q[k];
    for (int k = NG + 2; k >= 0; k--) g0 = g0*x0 + G[k];
    for (int k = NG + 2; k >= 1; k--) g1 = g1*x0 + k*G[k];
    for (int k = NG + 2; k >= 2; k--) g2 = g2*x0 + (ld)k*(k - 1)*G[k];
    for (int k = NG - 1; k >= 0; k--) w0 = w0*x0 + W[k];
    ld q = sqrtl(q0);
    *logq0 = logl(q);
    X[0] = q1/q; X[1] = g0; X[2] = q*g1; X[3] = q0*g2; X[4] = -q0*q*w0;
    // s0 = int_0^x0 dx / sqrt(Q),  Q = x (1 + y),  y = sum_{k>=1} Q[k+1] x^k
    ld y[24], z[24];
    for (int k = 0; k < 24; k++) y[k] = Q[k + 1];      // y[0] = 1
    z[0] = 1;                                          // z = y^{-1/2}:  2 y z' = -y' z
    for (int k = 0; k < 23; k++) {
        // coefficient of x^k in 2 y z' + y' z = 0
        ld s = 0;
        for (int i = 1; i <= k; i++) s += 2*y[i]*(k - i + 1)*z[k - i + 1];
        for (int i = 0; i <= k; i++) s += (i + 1)*y[i + 1]*z[k - i];
        z[k + 1] = -s/(2*(k + 1));
    }
    ld sv = 0;
    for (int k = 23; k >= 0; k--) sv += z[k]*powl(x0, k + 0.5L)/(k + 0.5L);
    *s0 = sv;
}

// ------------------------------------------------------------------------- right-end h_R
// End system UNIFORM_SHOT.md (4): H G_t = a, H a_t = C a + d, H d_t = (2C + G h) d,
// H (t h_t + 3h) = -10 - t (5 C h + G h^2), h(0) = -10/3, C = 6G - 2, H = 1 - 2 C t.
static void tser(ld g, ld a0, ld d0, ld t, ld* Gt, ld* at, ld* dt, ld* ht) {
    ld G[NS + 2], a[NS + 2], d[NS + 2], h[NS + 2], C[NS + 2], Gh[NS + 2];
    for (int i = 0; i < NS + 2; i++) G[i] = a[i] = d[i] = h[i] = C[i] = Gh[i] = 0;
    G[0] = g; a[0] = a0; d[0] = d0; C[0] = 6*g - 2;
    for (int k = 0; k < NS; k++) {
        // h_k
        ld s = (k == 0) ? -10.0L : 0.0L;
        if (k >= 1) {
            int j = k - 1;
            ld ch = 0, ghh = 0;
            for (int i = 0; i <= j; i++) ch += C[i]*h[j - i];
            for (int i = 0; i <= j; i++) ghh += Gh[i]*h[j - i];
            s -= 5*ch + ghh;
            for (int i = 0; i <= j; i++) s += 2*C[i]*(j - i + 3)*h[j - i];
        }
        h[k] = s/(k + 3);
        { ld x = 0; for (int i = 0; i <= k; i++) x += G[i]*h[k - i]; Gh[k] = x; }
        // G_{k+1}, a_{k+1}, d_{k+1}
        ld sG = a[k], sa = d[k], sd = 0;
        for (int i = 0; i <= k; i++) { sa += C[i]*a[k - i]; sd += 2*C[i]*d[k - i] + Gh[i]*d[k - i]; }
        for (int i = 0; i <= k - 1; i++) {
            int j = k - 1 - i;
            sG += 2*C[i]*(j + 1)*G[j + 1];
            sa += 2*C[i]*(j + 1)*a[j + 1];
            sd += 2*C[i]*(j + 1)*d[j + 1];
        }
        G[k + 1] = sG/(k + 1); a[k + 1] = sa/(k + 1); d[k + 1] = sd/(k + 1);
        C[k + 1] = 6*G[k + 1];
    }
    ld e0 = 0, e1 = 0, e2 = 0, e3 = 0;
    for (int k = NS; k >= 0; k--) { e0 = e0*t + G[k]; e1 = e1*t + a[k]; e2 = e2*t + d[k]; }
    for (int k = NS - 1; k >= 0; k--) e3 = e3*t + h[k];
    *Gt = e0; *at = e1; *dt = e2; *ht = e3;
}

// h_R from data (G, a, d) at t = 1/1024; returns 0 on failure
static int right_ratio(ld Gd, ld ad, ld dd, ld* hR, ld* gR, ld* aR, ld* dR) {
    const ld t = 1.0L/1024;
    ld g = Gd, a0 = ad, d0 = dd, Gt, at, dt, ht = -10.0L/3;
    for (int it = 0; it < 60; it++) {
        tser(g, a0, d0, t, &Gt, &at, &dt, &ht);
        ld e0 = Gd - Gt, e1 = ad - at, e2 = dd - dt;
        g += e0; a0 += e1; d0 += e2;
        if (fabsl(e0) + fabsl(e1) + fabsl(e2) < 1e-19L*(1 + fabsl(Gd) + fabsl(ad) + fabsl(dd))) break;
        if (!std::isfinite((double)g)) return 0;
    }
    tser(g, a0, d0, t, &Gt, &at, &dt, &ht);
    *hR = ht; *gR = g; *aR = a0; *dR = d0;
    return 1;
}

// ------------------------------------------------------------------------- Taylor step
// c[v][k]: Taylor coefficients of (r, G, A, u, v); tangents dc[t][v][k].
static void coeffs(ld c[5][NT + 1], int nt, ld dc[2][5][NT + 1]) {
    ld *r = c[0], *G = c[1], *A = c[2], *u = c[3], *v = c[4];
    for (int k = 0; k < NT; k++) {
        ld rr = 0, rA = 0, ru = 0, Gv = 0, rv = 0;
        for (int j = 0; j <= k; j++) {
            rr += r[j]*r[k - j]; rA += r[j]*A[k - j]; ru += r[j]*u[k - j];
            Gv += G[j]*v[k - j]; rv += r[j]*v[k - j];
        }
        ld kk = k + 1;
        r[k + 1] = (6*G[k] - (k == 0 ? 2.0L : 0.0L) - 0.5L*rr)/kk;
        G[k + 1] = A[k]/kk;
        A[k + 1] = (0.5L*rA + u[k])/kk;
        u[k + 1] = (ru - Gv)/kk;
        v[k + 1] = (10*u[k] - 1.5L*rv)/kk;
        for (int t = 0; t < nt; t++) {
            ld *dr = dc[t][0], *dG = dc[t][1], *dA = dc[t][2], *du = dc[t][3], *dv = dc[t][4];
            ld rdr = 0, drA = 0, rdA = 0, dru = 0, rdu = 0, dGv = 0, Gdv = 0, drv = 0, rdv = 0;
            for (int j = 0; j <= k; j++) {
                rdr += r[j]*dr[k - j]; drA += dr[j]*A[k - j]; rdA += r[j]*dA[k - j];
                dru += dr[j]*u[k - j]; rdu += r[j]*du[k - j]; dGv += dG[j]*v[k - j];
                Gdv += G[j]*dv[k - j]; drv += dr[j]*v[k - j]; rdv += r[j]*dv[k - j];
            }
            dr[k + 1] = (6*dG[k] - rdr)/kk;
            dG[k + 1] = dA[k]/kk;
            dA[k + 1] = (0.5L*(drA + rdA) + du[k])/kk;
            du[k + 1] = (dru + rdu - dGv - Gdv)/kk;
            dv[k + 1] = (10*du[k] - 1.5L*(drv + rdv))/kk;
        }
    }
}

// Two copies of the linear mode equation y' = [[r, -G], [10, -3r/2]] y along the state series.
static void coeffs_mode(ld c[5][NT + 1], ld y[2][2][NT + 1]) {
    ld *r = c[0], *G = c[1];
    for (int k = 0; k < NT; k++) {
        ld kk = k + 1;
        for (int j = 0; j < 2; j++) {
            ld *a = y[j][0], *b = y[j][1];
            ld ra = 0, Gb = 0, rb = 0;
            for (int i = 0; i <= k; i++) { ra += r[i]*a[k - i]; Gb += G[i]*b[k - i]; rb += r[i]*b[k - i]; }
            a[k + 1] = (ra - Gb)/kk;
            b[k + 1] = (10*a[k] - 1.5L*rb)/kk;
        }
    }
}

static ld stepsize(ld c[5][NT + 1]) {
    ld M = 1;
    for (int v = 0; v < 5; v++) M = std::max(M, fabsl(c[v][0]));
    ld a1 = 0, a2 = 0;
    for (int v = 0; v < 5; v++) { a1 = std::max(a1, fabsl(c[v][NT - 1])); a2 = std::max(a2, fabsl(c[v][NT])); }
    ld rho = 1e30L;
    if (a1 > 0) rho = std::min(rho, powl(M/a1, 1.0L/(NT - 1)));
    if (a2 > 0) rho = std::min(rho, powl(M/a2, 1.0L/NT));
    return 0.16L*rho;
}

static inline ld evalp(const ld* c, ld h) { ld s = 0; for (int k = NT; k >= 0; k--) s = s*h + c[k]; return s; }
static inline ld evali(const ld* c, ld h) { ld s = 0; for (int k = NT; k >= 0; k--) s = s*h + c[k]/(k + 1); return s*h; }
static inline ld evald(const ld* c, ld h) { ld s = 0; for (int k = NT; k >= 1; k--) s = s*h + k*c[k]; return s; }

static ld Pof(const ld* X) {   // P = rA + u - A^2/G + 2G(1-G)
    return X[0]*X[2] + X[3] - X[2]*X[2]/X[1] + 2*X[1]*(1 - X[1]);
}
static ld Usof(const ld* X) {  // U_s for U = log(G^2 P)
    ld r = X[0], G = X[1], A = X[2], u = X[3], v = X[4];
    ld rs = 6*G - 2 - r*r/2, As = r*A/2 + u, us = r*u - G*v, Gs = A;
    ld P = Pof(X);
    ld Ps = rs*A + r*As + us - 2*A*As/G + A*A*Gs/(G*G) + 2*Gs - 4*G*Gs;
    return 2*A/G + Ps/P;
}

extern "C" {

// Constants at K: m, gamma, omega, A(K)
void constants(double K, double* out) {
    ld m = upper_root(K);
    out[0] = (double)m; out[1] = (double)sqrtl(3*m - 1); out[2] = (double)(0.5L*sqrtl(25 - 35*m));
    out[3] = (double)(2*m*m*m*(1 - m));
}

// Single shot.  Inputs: log g (hi, lo), log p (hi, lo), K, mode (0: stop at witness;
// 1: continue to r = -32 on the return side and compute I), smax.
// out[0]  side: -1 return (Phi<0), +1 escape (Phi>0), 0 undecided
// out[1]  status of I: 1 ok, 0 not computed / failed
// out[2]  I
// out[3]  s at the witness decision
// out[4]  r_min before the witness decision
// out[5]  time with r < 0 before the witness decision
// out[6]  h_R,  out[7] g_R, out[8] p_R  (opposite axis data)
// out[9]  s at the cut,  out[10] slope ratio log(k_R/k_L) at the cut
// out[11] d0 (G''(0))
// out[12] max over the shot of |U - U_A| before the witness... (min of distance to E+ in r,G,A,u,v)
// out[13] s at the closest approach to E+
// out[14] mid-section real phase I_mid (same integer levels as I, well conditioned): the
//         left mode compared with the transported regular right direction, in the uniform
//         rotation coordinates of E+, at the exit section l.(X - E+) = -ETA after the return witness
// out[15] s at the exit section
void shot(double lg_hi, double lg_lo, double lp_hi, double lp_lo, double Kd, int mode, double smax,
          double* out) {
    for (int i = 0; i < 16; i++) out[i] = 0;
    ld K = Kd;
    ld g = expl((ld)lg_hi + (ld)lg_lo), p = expl((ld)lp_hi + (ld)lp_lo);
    ld m = upper_root(K), gam = sqrtl(3*m - 1), AK = 2*m*m*m*(1 - m);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    out[11] = (double)d0;
    ld sg = (d0 >= 0) ? 1.0L : -1.0L;
    ld X[5], s, logq0;
    germ(g, p, K, 1e-4L, X, &s, &logq0);
    ld c[5][NT + 1], dc[2][5][NT + 1];
    ld th = atan2l(sg*X[4], sg*X[3]);
    ld rmin = X[0], tneg = 0, logq = logq0;
    int side = 0;
    ld dmin = 1e30L, sdmin = 0, swit = 0;
    ld ym[2][2][NT + 1], Y[2][2] = {{1, 0}, {0, 1}}, uw = 0, vw = 0, smid = 0;
    ld lv = m/(4*gam*gam - 10*m), lu = -4*gam/(4*gam*gam - 10*m), om = 0.5L*sqrtl(25 - 35*m);
    bool track = false;
    while (s < smax) {
        for (int v = 0; v < 5; v++) c[v][0] = X[v];
        coeffs(c, 0, dc);
        if (track) {
            for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) ym[j][i][0] = Y[j][i];
            coeffs_mode(c, ym);
        }
        ld h = stepsize(c);
        ld wmax = 10 + fabsl(X[1]) + 1.25L*fabsl(X[0]) + 1;
        h = std::min(h, 0.5L/wmax);
        h = std::min(h, 1.0L);
        ld Xn[5];
        for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
        // cut r = -32 inside this step?
        if (side == -1 && Xn[0] < -32) {
            // Newton on the polynomial r(tau) = -32
            ld lo = 0, hi = h, tau = h/2;
            for (int it = 0; it < 80; it++) {
                ld f = evalp(c[0], tau) + 32;
                if (f > 0) lo = tau; else hi = tau;
                ld df = evald(c[0], tau);
                ld tn = tau - f/df;
                tau = (tn > lo && tn < hi) ? tn : (lo + hi)/2;
                if (hi - lo < 1e-21L) break;
            }
            for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], tau);
            if (track) for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) Y[j][i] = evalp(ym[j][i], tau);
            ld thn = atan2l(sg*Xn[4], sg*Xn[3]);
            ld dth = thn - fmodl(th, 2*M_PI);
            while (dth > M_PI) dth -= 2*M_PI;
            while (dth <= -M_PI) dth += 2*M_PI;
            th += dth;
            s += tau;
            logq += 0.5L*evali(c[0], tau);
            ld r = Xn[0];
            ld hR, gR, aR, dR;
            int ok = right_ratio(Xn[1], r*Xn[2], r*r*Xn[3], &hR, &gR, &aR, &dR);
            out[9] = (double)s;
            if (ok) {
                ld I = (th - atanl(hR/32))/M_PI;
                // mid-section phase: preimage of the required right direction (32, h_R) under the
                // fundamental matrix from the witness time to the cut, compared with the left mode there
                ld a11 = Y[0][0], a21 = Y[0][1], a12 = Y[1][0], a22 = Y[1][1];   // columns: images of e1, e2
                ld det = a11*a22 - a12*a21;
                ld c1 = (a22*32 - a12*hR)/det, c2 = (-a21*32 + a11*hR)/det;
                // angles in xi = S^{-1}(u, v), where the linearization at E+ is a uniform rotation
                ld s12 = 2.5L*gam/om, s22 = 10/om;
                ld xc2 = c2/s22, xc1 = c1 - s12*xc2;
                ld xl2 = sg*vw/s22, xl1 = sg*uw - s12*xl2;
                ld thc = atan2l(xc2, xc1), thl = atan2l(xl2, xl1);
                ld phi = fmodl(thl - thc, (ld)M_PI);
                if (phi < 0) phi += M_PI;
                ld k = floorl(I);
                // a shallow shot can reach the cut before crossing the exit section: then keep the
                // UNIFORM_SHOT phase, which has the same integer levels
                out[14] = track ? (double)(k + phi/M_PI) : (double)I;
                out[15] = (double)(smid);
                out[1] = 1; out[2] = (double)I; out[6] = (double)hR; out[7] = (double)gR;
                out[8] = (double)(aR + 2*gR*(1 - gR));
                // right slope in left units: q at the cut over q of the unit-slope right germ at t = 1/1024
                ld Cr = 6*gR - 2, tt = 1.0L/1024;
                ld logqunit = 0.5L*logl(tt) - 0.5L*logl(1 - 2*Cr*tt);
                out[10] = (double)(logq - logqunit);
            }
            break;
        }
        if (side == -1 && !track) {
            ld xi0 = X[2] + lu*X[3] + lv*X[4] + ETA, xi1 = Xn[2] + lu*Xn[3] + lv*Xn[4] + ETA;
            if (xi0 > 0 && xi1 <= 0) {
                // stop this step exactly on the exit section and start the mode copies there
                ld lo = 0, hi = h, tau = h/2;
                for (int it = 0; it < 100; it++) {
                    ld f = evalp(c[2], tau) + lu*evalp(c[3], tau) + lv*evalp(c[4], tau) + ETA;
                    if (f > 0) lo = tau; else hi = tau;
                    ld df = evald(c[2], tau) + lu*evald(c[3], tau) + lv*evald(c[4], tau);
                    ld tn = tau - f/df;
                    tau = (tn > lo && tn < hi) ? tn : (lo + hi)/2;
                    if (hi - lo < 1e-21L) break;
                }
                h = tau;
                for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
                track = true; uw = Xn[3]; vw = Xn[4];
                ld thn = atan2l(sg*Xn[4], sg*Xn[3]);
                ld dth = thn - fmodl(th, 2*M_PI);
                while (dth > M_PI) dth -= 2*M_PI;
                while (dth <= -M_PI) dth += 2*M_PI;
                th += dth;
                logq += 0.5L*evali(c[0], h);
                for (int v = 0; v < 5; v++) X[v] = Xn[v];
                s += h;
                smid = s;
                continue;
            }
        }
        ld thn = atan2l(sg*Xn[4], sg*Xn[3]);
        ld dth = thn - fmodl(th, 2*M_PI);
        while (dth > M_PI) dth -= 2*M_PI;
        while (dth <= -M_PI) dth += 2*M_PI;
        th += dth;
        logq += 0.5L*evali(c[0], h);
        if (track) for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) Y[j][i] = evalp(ym[j][i], h);
        for (int v = 0; v < 5; v++) X[v] = Xn[v];
        s += h;
        if (!(X[1] > 0 && X[1] < 1) || !std::isfinite((double)X[0])) { side = side ? side : 0; break; }
        if (side == 0) {
            if (X[0] < rmin) rmin = X[0];
            if (X[0] < 0) tneg += h;
            ld dist = fabsl(X[0] - 2*gam) + fabsl(X[1] - m) + fabsl(X[2]) + fabsl(X[3]) + fabsl(X[4]);
            if (dist < dmin) { dmin = dist; sdmin = s; }
            ld P = Pof(X);
            // small margins so that rounding at the homogeneous shot does not decide the side
            if (X[1]*X[1]*P > AK*(1 + 1e-14L)) { side = 1; swit = s; }
            else if (X[0] < -2 || Usof(X) < -1e-14L) { side = -1; swit = s; }
            if (side != 0 && (mode == 0 || side == 1)) break;
            if (side == -1 && X[2] + lu*X[3] + lv*X[4] + ETA <= 0) { track = true; uw = X[3]; vw = X[4]; smid = s; }
        }
    }
    out[0] = side; out[3] = (double)swit; out[4] = (double)rmin; out[5] = (double)tneg;
    out[12] = (double)dmin; out[13] = (double)sdmin;
}


// Variational shot: tangents d/d(log g), d/d(log p) at fixed K. At checkpoints gamma*s = 1, 2, ...
// records  e^{-gamma s} l.dX  for both tangents and the deviation l.(X - E+) e^{-gamma s}.
// out[4*j + 0..3] = (gamma s, val_g, val_p, dev) for j = 0..nmax-1; returns number of checkpoints.
int shot_var(double lg_hi, double lg_lo, double lp_hi, double lp_lo, double Kd, double smax,
             int nmax, double* out) {
    ld K = Kd;
    ld lg = (ld)lg_hi + (ld)lg_lo, lp = (ld)lp_hi + (ld)lp_lo;
    ld g = expl(lg), p = expl(lp);
    ld m = upper_root(K), gam = sqrtl(3*m - 1), AK = 2*m*m*m*(1 - m);
    ld lv = m/(4*gam*gam - 10*m), lu = -4*gam/(4*gam*gam - 10*m);
    ld X[5], s, lq, Xa[5], Xb[5], sa, sb;
    germ(g, p, K, 1e-4L, X, &s, &lq);
    ld c[5][NT + 1], dc[2][5][NT + 1], D[2][5];
    const ld e = 1e-7L;
    // central differences of the germ at the same x0; the start time s0 also varies, so move
    // the perturbed states to the common time s by one Euler-corrected Taylor shift (s0 differences ~1e-9)
    for (int t = 0; t < 2; t++) {
        ld g1 = t == 0 ? expl(lg + e) : g, p1 = t == 1 ? expl(lp + e) : p;
        ld g2 = t == 0 ? expl(lg - e) : g, p2 = t == 1 ? expl(lp - e) : p;
        germ(g1, p1, K, 1e-4L, Xa, &sa, &lq);
        germ(g2, p2, K, 1e-4L, Xb, &sb, &lq);
        // shift each to time s with the Taylor series of its own solution
        for (int w = 0; w < 2; w++) {
            ld* Y = w == 0 ? Xa : Xb; ld sy = w == 0 ? sa : sb;
            for (int v = 0; v < 5; v++) c[v][0] = Y[v];
            coeffs(c, 0, dc);
            for (int v = 0; v < 5; v++) Y[v] = evalp(c[v], s - sy);
        }
        for (int v = 0; v < 5; v++) D[t][v] = (Xa[v] - Xb[v])/(2*e);
    }
    int nrec = 0;
    ld next = 1;
    while (s < smax && nrec < nmax) {
        for (int v = 0; v < 5; v++) c[v][0] = X[v];
        for (int t = 0; t < 2; t++) for (int v = 0; v < 5; v++) dc[t][v][0] = D[t][v];
        coeffs(c, 2, dc);
        ld h = stepsize(c);
        h = std::min(h, 0.5L/(10 + fabsl(X[1]) + 1.25L*fabsl(X[0]) + 1));
        h = std::min(h, 1.0L);
        ld tgt = next/gam;
        bool rec = false;
        if (s + h >= tgt) { h = tgt - s; rec = true; }
        for (int v = 0; v < 5; v++) X[v] = evalp(c[v], h);
        for (int t = 0; t < 2; t++) for (int v = 0; v < 5; v++) D[t][v] = evalp(dc[t][v], h);
        s += h;
        if (rec) {
            ld w = expl(-gam*s);
            out[4*nrec + 0] = (double)(gam*s);
            for (int t = 0; t < 2; t++)
                out[4*nrec + 1 + t] = (double)(w*(D[t][2] + lu*D[t][3] + lv*D[t][4]));
            out[4*nrec + 3] = (double)(w*(X[2] + lu*X[3] + lv*X[4]));
            nrec++; next += 1;
        }
        if (!(X[1] > 0 && X[1] < 1)) break;
        // continue past the witness: stop only when the unstable deviation is no longer small
        if ((s*gam > 12 && fabsl(X[2] + lu*X[3] + lv*X[4]) > 1e-3L) || s*gam > 60) break;
        if (X[0] < -2) break;
    }
    (void)AK;
    return nrec;
}

void set_eta(double e) { ETA = e; }

// Right-end ratio test: given (G, a, d) at t = 1/1024 return h_R and the axis jets.
void right_end(double G, double a, double d, double* out) {
    ld hR, gR, aR, dR;
    int ok = right_ratio(G, a, d, &hR, &gR, &aR, &dR);
    out[0] = ok; out[1] = (double)hR; out[2] = (double)gR; out[3] = (double)aR; out[4] = (double)dR;
}

}  // extern "C"
