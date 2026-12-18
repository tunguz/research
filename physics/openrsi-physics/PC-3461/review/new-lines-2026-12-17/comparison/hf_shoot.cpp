// hf_shoot.cpp = radial-phase rp_shoot.cpp (unchanged, first part) + the hf extension (second part).
// Comparison study (Hellmann-Feynman test), FLOATING POINT.
// rp_shoot.cpp -- one regular shot from an axis with a balanced (mid-section) real phase Theta.
//
// Derived from review/depth-experiments-2026-12-17/exp1_shoot.cpp (same axis germ, same Taylor
// integrator, same right-end ratio h_R, same side witness). FLOATING POINT.
//
// NOTE on precision: the type `ld` is `long double`.  On the arm64 (Apple silicon) machine used for
// this study `long double` IS `double` (53-bit mantissa); the tolerances 1e-19/1e-21 inherited from
// exp1_shoot.cpp are therefore never reached and those loops simply run to their iteration caps.
//
// System (UNIFORM_SHOT.md (6)), s = proper distance, X = (r, G, A, u, v):
//     r' = 6G - 2 - r^2/2,  G' = A,  A' = rA/2 + u,  u' = r u - G v,  v' = 10 u - 3 r v/2.
// The mode y = (u, v) solves the linear equation y' = M(s) y,  M = [[r, -G], [10, -3r/2]].
//
// Phases returned for a return-side shot:
//   I      UNIFORM_SHOT.md (7): (theta_L(cut) - atan(h_R/32))/pi, theta_L = lifted angle of the divided
//          left mode (u, v)/d0, cut r = -32.  Integer levels I = n + 1 are the order-n sets.
//   Theta  the same two directions compared at the MID-SECTION s_m = s_+ + f (s_cut - s_+) (f = 1/2 by
//          default), where s_+ is the time of r = +32 after the left axis and s_cut that of r = -32.
//          The regular right direction (32, h_R) is carried back from the cut to s_m by the mode
//          equation (step by step, with a continuous lift of its angle), and both angles are measured
//          in a frame at s_m:
//              xi = T^{-1} y,   T^{-1} = [[1, -a/10], [0, c/10]],   a = 5 r(s_m)/4,
//          frame 1 (default): c^2 = 10 G(s_m); xi is then proportional to (Y', c Y) for the Liouville
//              form Y = q^(1/2) v, Y'' + V Y = 0 (UNIFORM_SHOT section 4), i.e. a Pruefer angle;
//          frame 0: c^2 = 10 G(s_m) - a^2, the frozen conformal frame (the frozen traceless part of M is a
//              rotation at rate c); it degenerates where c^2 -> 0 and is kept only for comparison;
//          frame 2: c^2 = 10 G(s_m) and a = 0.
//          Theta = (g(theta_L(s_m)) - g(phi_R(s_m)))/pi, g the lifted circle map induced by T^{-1}.
//          The difference of two lifted angles of solutions of the same projective flow never crosses
//          a multiple of pi, so floor(Theta) = floor(I) and {Theta = n + 1} = {I = n + 1} exactly.
//          For f = 1/2 the phase is reflection-symmetric: on the affine family Theta(t) = Theta(-t).
//   ThetaR the same as Theta but with angles measured directly in (u, v) (no frame).
//   I_mid  Experiment 1's exit-section phase (out[14] of exp1_shoot.cpp), for comparison.
//
// Build:  clang++ -O3 -std=c++20 -shared -fPIC rp_shoot.cpp -o librpshoot.so
#include <cmath>
#include <cstring>
#include <algorithm>
#include <vector>

typedef long double ld;
static const int NT = 28;      // Taylor order of the s-integrator
static const int NG = 40;      // order of the axis germ series
static const int NS = 30;      // order of the right-end t-series
static ld ETA = 1e-3L;         // exit section of I_mid: l.(X - E+) = -ETA
static ld HCAP = 0.5L;         // step cap h <= HCAP / wmax (exp1 uses 0.5)
static ld FMID = 0.5L;         // mid-section fraction
static int FRAME = 1;          // frame of the primary Theta (see out[19..21])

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
    ld y[24], z[24];
    for (int k = 0; k < 24; k++) y[k] = Q[k + 1];
    z[0] = 1;
    for (int k = 0; k < 23; k++) {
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
static void tser(ld g, ld a0, ld d0, ld t, ld* Gt, ld* at, ld* dt, ld* ht) {
    ld G[NS + 2], a[NS + 2], d[NS + 2], h[NS + 2], C[NS + 2], Gh[NS + 2];
    for (int i = 0; i < NS + 2; i++) G[i] = a[i] = d[i] = h[i] = C[i] = Gh[i] = 0;
    G[0] = g; a[0] = a0; d[0] = d0; C[0] = 6*g - 2;
    for (int k = 0; k < NS; k++) {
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
static void coeffs(ld c[5][NT + 1]) {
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
    }
}

// Two copies of the linear mode equation along the state series (copy j starts at e_j).
static void coeffs_mode(ld c[5][NT + 1], ld y[2][2][NT + 1]) {
    ld *r = c[0], *G = c[1];
    for (int j = 0; j < 2; j++) {
        for (int i = 0; i < 2; i++) { for (int k = 0; k <= NT; k++) y[j][i][k] = 0; }
        y[j][j][0] = 1;
    }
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

static ld Pof(const ld* X) { return X[0]*X[2] + X[3] - X[2]*X[2]/X[1] + 2*X[1]*(1 - X[1]); }
static ld Usof(const ld* X) {
    ld r = X[0], G = X[1], A = X[2], u = X[3], v = X[4];
    ld rs = 6*G - 2 - r*r/2, As = r*A/2 + u, us = r*u - G*v, Gs = A;
    ld P = Pof(X);
    ld Ps = rs*A + r*As + us - 2*A*As/G + A*A*Gs/(G*G) + 2*Gs - 4*G*Gs;
    return 2*A/G + Ps/P;
}

static inline ld wrap(ld d) {            // to (-pi, pi]
    while (d > M_PI) d -= 2*M_PI;
    while (d <= -M_PI) d += 2*M_PI;
    return d;
}

// lifted circle map of y -> T^{-1} y, T^{-1} = [[1, -a/10], [0, c/10]] (orientation preserving)
static inline ld gmap(ld th, ld a, ld c) {
    ld x = cosl(th) - a*sinl(th)/10, y = c*sinl(th)/10;
    return th + wrap(atan2l(y, x) - th);
}

// Newton+bisection root of a Taylor polynomial combination inside [0, h]
static ld root_in_step(const ld* cr, ld target, ld h) {
    ld lo = 0, hi = h, tau = h/2;
    ld flo = evalp(cr, 0) - target;
    for (int it = 0; it < 80; it++) {
        ld f = evalp(cr, tau) - target;
        if ((f > 0) == (flo > 0)) lo = tau; else hi = tau;
        ld df = evald(cr, tau);
        ld tn = tau - f/df;
        tau = (tn > lo && tn < hi) ? tn : (lo + hi)/2;
        if (hi - lo < 1e-21L) break;
    }
    return tau;
}

struct Step { ld X[5]; ld s, th, P[4]; };   // P: mode transition over the step, P[i*2+j] = Phi_ij

extern "C" {

void constants(double K, double* out) {
    ld m = upper_root(K);
    out[0] = (double)m; out[1] = (double)sqrtl(3*m - 1); out[2] = (double)(0.5L*sqrtl(25 - 35*m));
    out[3] = (double)(2*m*m*m*(1 - m));
}

void set_eta(double e) { ETA = e; }
void set_hcap(double e) { HCAP = e; }
void set_fmid(double e) { FMID = e; }
void set_frame(int f) { FRAME = f; }

// Single shot. Inputs: log g (hi, lo), log p (hi, lo), K, mode (0: stop at the witness; 1: full), smax.
// out[0]  side: -1 return (Phi<0), +1 escape (Phi>0), 0 undecided
// out[1]  status: 1 ok (cut reached, h_R found), 0 not computed
// out[2]  I (UNIFORM_SHOT (7))
// out[3]  s at the witness decision
// out[4]  Theta (mid-section phase, in the frame selected by set_frame, default 1)
// out[5]  ThetaR (mid-section phase, raw (u, v) angles)
// out[6]  h_R
// out[7]  s_+ (r = +32),  out[8] s_cut (r = -32),  out[9] s_m
// out[10] r(s_m),  out[11] G(s_m),  out[12] c^2 = 10 G - (5r/4)^2 at s_m
// out[13] number of sign changes of r on [s_+, s_cut]
// out[14] I_mid (Experiment 1's exit-section phase)
// out[15] d0
// out[16] min over the shot of the distance to E+ (l1, state space) before the witness
// out[17] number of steps
// out[18] theta_L(s_m) - phi_R(s_m) raw lifted difference / pi minus I  (should be in (-1, 1))
// out[19] Theta in frame 0 (frozen conformal: c^2 = 10 G - a^2, degenerate where c^2 <= 0)
// out[20] Theta in frame 1 (Pruefer frame of Y: c^2 = 10 G, shear a = 5 r/4)  <- default primary
// out[21] Theta in frame 2 (c^2 = 10 G, no shear)
// out[22] max of G over the integrated shot (> 1: outside UNIFORM_SHOT's domain, phase continued)
void shot(double lg_hi, double lg_lo, double lp_hi, double lp_lo, double Kd, int mode, double smax,
          double* out) {
    for (int i = 0; i < 24; i++) out[i] = 0;
    ld K = Kd;
    ld g = expl((ld)lg_hi + (ld)lg_lo), p = expl((ld)lp_hi + (ld)lp_lo);
    ld m = upper_root(K), gam = sqrtl(3*m - 1), AK = 2*m*m*m*(1 - m);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    out[15] = (double)d0;
    ld sg = (d0 >= 0) ? 1.0L : -1.0L;
    ld X[5], s, logq0;
    germ(g, p, K, 1e-4L, X, &s, &logq0);
    ld c[5][NT + 1];
    ld ym[2][2][NT + 1];
    ld th = atan2l(sg*X[4], sg*X[3]);
    int side = 0;
    ld dmin = 1e30L, swit = 0;
    ld Y[2][2] = {{1, 0}, {0, 1}}, uw = 0, vw = 0;
    ld lv = m/(4*gam*gam - 10*m), lu = -4*gam/(4*gam*gam - 10*m), om = 0.5L*sqrtl(25 - 35*m);
    bool track = false, starttrack = false;
    ld splus = -1, Gmax = X[1];
    int nsign = 0; ld rprev = X[0];
    std::vector<Step> st;
    st.reserve(4096);
    if (mode == 0) st.reserve(1);
    while (s < smax) {
        for (int v = 0; v < 5; v++) c[v][0] = X[v];
        coeffs(c);
        bool needmode = (mode != 0);     // the mid-section may lie before the witness
        if (needmode) coeffs_mode(c, ym);
        ld h = stepsize(c);
        ld wmax = 10 + fabsl(X[1]) + 1.25L*fabsl(X[0]) + 1;
        h = std::min(h, HCAP/wmax);
        h = std::min(h, 1.0L);
        ld Xn[5];
        for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
        bool cut = false;
        if (side == -1 && Xn[0] < -32) {
            h = root_in_step(c[0], -32, h);
            for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
            cut = true;
        } else if (side == -1 && !track) {
            ld xi0 = X[2] + lu*X[3] + lv*X[4] + ETA, xi1 = Xn[2] + lu*Xn[3] + lv*Xn[4] + ETA;
            if (xi0 > 0 && xi1 <= 0) {
                ld comb[NT + 1];
                for (int k = 0; k <= NT; k++) comb[k] = c[2][k] + lu*c[3][k] + lv*c[4][k];
                comb[0] += ETA;
                h = root_in_step(comb, 0, h);
                for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
                starttrack = true;      // exp1 tracking starts at the END of this step
            }
        }
        // mode transition over this step
        ld P[4] = {1, 0, 0, 1};
        if (needmode) {
            ld y00 = evalp(ym[0][0], h), y01 = evalp(ym[0][1], h), y10 = evalp(ym[1][0], h), y11 = evalp(ym[1][1], h);
            P[0] = y00; P[2] = y01; P[1] = y10; P[3] = y11;        // columns = images of e1, e2
        }
        if (mode != 0 && splus < 0 && X[0] >= 32 && Xn[0] < 32) {
            splus = s + root_in_step(c[0], 32, h);
        }
        if (mode != 0) {
            Step S; for (int v = 0; v < 5; v++) S.X[v] = X[v];
            S.s = s; S.th = th; for (int i = 0; i < 4; i++) S.P[i] = P[i];
            st.push_back(S);
        }
        ld thn = atan2l(sg*Xn[4], sg*Xn[3]);
        th += wrap(thn - th);
        // exp1 tracking matrix (from the exit section on)
        if (track) {
            ld n00 = P[0]*Y[0][0] + P[1]*Y[0][1], n01 = P[2]*Y[0][0] + P[3]*Y[0][1];
            ld n10 = P[0]*Y[1][0] + P[1]*Y[1][1], n11 = P[2]*Y[1][0] + P[3]*Y[1][1];
            Y[0][0] = n00; Y[0][1] = n01; Y[1][0] = n10; Y[1][1] = n11;
        }
        if (starttrack) {
            track = true; starttrack = false; uw = Xn[3]; vw = Xn[4];
            Y[0][0] = 1; Y[0][1] = 0; Y[1][0] = 0; Y[1][1] = 1;
        }
        for (int v = 0; v < 5; v++) X[v] = Xn[v];
        s += h;
        if (splus >= 0) {
            if ((X[0] > 0) != (rprev > 0)) nsign++;
            rprev = X[0];
        } else rprev = X[0];
        if (cut) {
            ld r = X[0];
            ld hR, gR, aR, dR;
            int ok = right_ratio(X[1], r*X[2], r*r*X[3], &hR, &gR, &aR, &dR);
            out[8] = (double)s;
            if (!ok || splus < 0) break;
            ld I = (th - atanl(hR/32))/M_PI;
            out[1] = 1; out[2] = (double)I; out[6] = (double)hR;
            // ---- Experiment 1's exit-section phase (for comparison)
            if (track) {
                ld a11 = Y[0][0], a21 = Y[0][1], a12 = Y[1][0], a22 = Y[1][1];
                ld det = a11*a22 - a12*a21;
                ld c1 = (a22*32 - a12*hR)/det, c2 = (-a21*32 + a11*hR)/det;
                ld s12 = 2.5L*gam/om, s22 = 10/om;
                ld xc2 = c2/s22, xc1 = c1 - s12*xc2;
                ld xl2 = sg*vw/s22, xl1 = sg*uw - s12*xl2;
                ld thc = atan2l(xc2, xc1), thl = atan2l(xl2, xl1);
                ld phi = fmodl(thl - thc, (ld)M_PI);
                if (phi < 0) phi += M_PI;
                out[14] = (double)(floorl(I) + phi/M_PI);
            } else out[14] = (double)I;
            // ---- mid-section phase
            ld scut = s;
            ld sm = splus + FMID*(scut - splus);
            out[7] = (double)splus; out[9] = (double)sm; out[13] = nsign;
            int ns = (int)st.size();
            int k = ns - 1;
            while (k > 0 && st[k].s > sm) k--;
            // carry the regular right direction back from the cut to the end of step k
            ld yr0 = 32, yr1 = hR;
            ld phiR = atan2l(yr1, yr0);
            for (int j = ns - 1; j > k; j--) {
                const ld* Pj = st[j].P;
                ld det = Pj[0]*Pj[3] - Pj[1]*Pj[2];
                ld z0 = ( Pj[3]*yr0 - Pj[1]*yr1)/det;
                ld z1 = (-Pj[2]*yr0 + Pj[0]*yr1)/det;
                phiR += wrap(atan2l(z1, z0) - atan2l(yr1, yr0));
                ld nn = sqrtl(z0*z0 + z1*z1);
                yr0 = z0/nn; yr1 = z1/nn;
            }
            // step k: recompute its series, go to s_m
            for (int v = 0; v < 5; v++) c[v][0] = st[k].X[v];
            coeffs(c);
            coeffs_mode(c, ym);
            ld tau = sm - st[k].s;
            {
                const ld* Pk = st[k].P;      // s_k -> s_{k+1}
                ld det = Pk[0]*Pk[3] - Pk[1]*Pk[2];
                ld z0 = ( Pk[3]*yr0 - Pk[1]*yr1)/det;
                ld z1 = (-Pk[2]*yr0 + Pk[0]*yr1)/det;     // back to s_k
                phiR += wrap(atan2l(z1, z0) - atan2l(yr1, yr0));
                yr0 = z0; yr1 = z1;
                ld q00 = evalp(ym[0][0], tau), q01 = evalp(ym[0][1], tau), q10 = evalp(ym[1][0], tau), q11 = evalp(ym[1][1], tau);
                z0 = q00*yr0 + q10*yr1; z1 = q01*yr0 + q11*yr1;   // forward to s_m
                phiR += wrap(atan2l(z1, z0) - atan2l(yr1, yr0));
                yr0 = z0; yr1 = z1;
            }
            ld Xm[5];
            for (int v = 0; v < 5; v++) Xm[v] = evalp(c[v], tau);
            ld thL = st[k].th + wrap(atan2l(sg*Xm[4], sg*Xm[3]) - st[k].th);
            ld rm = Xm[0], Gm = Xm[1];
            ld a = 1.25L*rm, c2 = 10*Gm - a*a;
            out[10] = (double)rm; out[11] = (double)Gm; out[12] = (double)c2;
            // frame 0: frozen conformal (c^2 = 10G - a^2; degenerate where c^2 <= 0)
            ld cc = sqrtl(fabsl(c2));
            if (c2 <= 0) cc = 1e-3L;
            ld Th0 = (gmap(thL, a, cc) - gmap(phiR, a, cc))/M_PI;
            // frame 1: Pruefer frame of Y = q^(1/2) v, angle of (Y', c Y) with c^2 = 10 G (never degenerate)
            ld c1 = sqrtl(10*Gm);
            ld Th1 = (gmap(thL, a, c1) - gmap(phiR, a, c1))/M_PI;
            // frame 2: no shear, c^2 = 10 G
            ld Th2 = (gmap(thL, 0, c1) - gmap(phiR, 0, c1))/M_PI;
            ld ThR = (thL - phiR)/M_PI;
            ld Th = (FRAME == 0) ? Th0 : (FRAME == 1 ? Th1 : Th2);
            out[4] = (double)Th; out[5] = (double)ThR;
            out[17] = ns;
            out[18] = (double)(ThR - I);
            out[19] = (double)Th0; out[20] = (double)Th1; out[21] = (double)Th2;
            break;
        }
        if (X[1] > Gmax) Gmax = X[1];
        // UNIFORM_SHOT's domain requires 0 < G < 1 on the middle segment.  The phase is continued through
        // shots with 1 <= G < 5/4 (no complete solution has G >= 1, so no integer level lies there; the right
        // germ (5) still exists); out[22] records max G.  Shots with G <= 0 or G >= 5/4 are not continued.
        if (!(X[1] > 0 && X[1] < 1.25L) || !std::isfinite((double)X[0])) { break; }
        if (side == 0) {
            ld dist = fabsl(X[0] - 2*gam) + fabsl(X[1] - m) + fabsl(X[2]) + fabsl(X[3]) + fabsl(X[4]);
            if (dist < dmin) dmin = dist;
            ld P2 = Pof(X);
            if (X[1]*X[1]*P2 > AK*(1 + 1e-14L)) { side = 1; swit = s; }
            else if (X[0] < -2 || Usof(X) < -1e-14L) { side = -1; swit = s; }
            if (side != 0 && (mode == 0 || side == 1)) break;
            if (side == -1 && !track && X[2] + lu*X[3] + lv*X[4] + ETA <= 0) {
                track = true; uw = X[3]; vw = X[4];
                Y[0][0] = 1; Y[0][1] = 0; Y[1][0] = 0; Y[1][1] = 1;
            }
        }
    }
    out[0] = side; out[3] = (double)swit; out[16] = (double)dmin; out[22] = (double)Gmax;
}

}  // extern "C"

// ============================================================================================================
// hf extension (comparison study): dense trajectory output and the lambda-mode of the Robin eigenvalue problem.
// FLOATING POINT (double precision: `long double` is the 64-bit double on the arm64 machine used).
//
// Robin problem on (0, s_cut] (README section 2):  -Y'' - V Y = lambda Y,  Y = q^{1/2} v,
//   V = (35/2) G - 5/2 - (35/16) r^2,  left end: the regular (limit-point) solution,
//   cut r = -32:  Y'/Y = beta = 40 + 320/h_R  (the regular right direction (u, v) ~ (32, h_R)).
// In the (u, v) variables of UNIFORM_SHOT (6) the lambda-equation is the mode equation with G -> G + lambda/10
// in the u-equation only:   u' = r u - (G + lambda/10) v,   v' = 10 u - (3/2) r v.
// The left-regular lambda-mode starts at the germ section s0 from the divided lambda = 0 mode corrected by the
// Frobenius term of Y = s^{7/2}(1 - (10/3 + lambda) s^2/16 + ...):  u -> u - lambda s0 v / 80   (error O(lambda s0^4)).
//
// Entry points:
//   shot_dense(lg_hi, lg_lo, lp_hi, lp_lo, K, smax, ds, maxgrid, out, grid)
//       one shot to the cut (requires the return side, as `shot`), stores its Taylor steps, and writes at the
//       grid points s_j = j*ds (s0 <= s_j < s_cut) the first NOUT Taylor coefficients in s of
//       (r, G, A, u, v, q, x), q = sqrt(Q) (q' = r q/2), x the volume coordinate (x' = q).  Row: s_j, then 7*NOUT.
//       out: 0 side, 1 status (1 ok), 2 I (lambda = 0, UNIFORM_SHOT (7)), 3 s_cut, 4 h_R, 5 beta,
//            6 s0, 7 steps, 8 grid rows, 9 d0, 10 max G, 11 x(s_cut), 12 q(s_cut), 13..17 state at the cut,
//            18 grid overflow flag
//   mode_dense(lam, ds, maxgrid, out, grid)
//       the left-regular lambda-mode along the stored shot; grid rows: u, v, log-scale (actual = (u, v) e^{scale});
//       out: 0 I(lambda) = (theta_lambda(s_cut) - atan(h_R/32))/pi,  1 u(cut), 2 v(cut), 3 log-scale at the cut,
//            4 grid rows.  Pass maxgrid = 0 for the angle only.
// ============================================================================================================
static const int NOUT = 5;
struct DStep { ld s, h; ld c[7][NT + 1]; };
static std::vector<DStep> DS;
static ld D_S0 = 0, D_U0 = 0, D_V0 = 0, D_HR = 0, D_SCUT = 0;

static void tshift(const ld* c, ld tau, ld* a) {
    ld b[NT + 1];
    for (int m = 0; m <= NT; m++) b[m] = c[m];
    for (int i = 0; i < NOUT; i++)
        for (int j = NT - 1; j >= i; j--) b[j] += tau*b[j + 1];
    for (int i = 0; i < NOUT; i++) a[i] = b[i];
}

extern "C" {

void shot_dense(double lg_hi, double lg_lo, double lp_hi, double lp_lo, double Kd, double smax, double ds,
                int maxgrid, double* out, double* grid) {
    for (int i = 0; i < 20; i++) out[i] = 0;
    DS.clear();
    ld K = Kd;
    ld g = expl((ld)lg_hi + (ld)lg_lo), p = expl((ld)lp_hi + (ld)lp_lo);
    ld m = upper_root(K), AK = 2*m*m*m*(1 - m);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    out[9] = (double)d0;
    ld sg = (d0 >= 0) ? 1.0L : -1.0L;
    ld X[5], s, logq0;
    const ld x0 = 1e-4L;
    germ(g, p, K, x0, X, &s, &logq0);
    ld q = expl(logq0), xv = x0;
    D_S0 = s;
    { ld nn = sqrtl(X[3]*X[3] + X[4]*X[4]); D_U0 = sg*X[3]/nn; D_V0 = sg*X[4]/nn; }
    ld th = atan2l(sg*X[4], sg*X[3]);
    int side = 0;
    ld Gmax = X[1];
    ld c[7][NT + 1];
    int ng = 0;
    long jg = (long)ceill(s/(ld)ds);
    DS.reserve(8192);
    while (s < smax) {
        for (int v = 0; v < 5; v++) c[v][0] = X[v];
        coeffs(c);
        c[5][0] = q; c[6][0] = xv;
        for (int k = 0; k < NT; k++) {
            ld rq = 0;
            for (int j = 0; j <= k; j++) rq += c[0][j]*c[5][k - j];
            c[5][k + 1] = 0.5L*rq/(k + 1);
            c[6][k + 1] = c[5][k]/(k + 1);
        }
        ld h = stepsize(c);
        ld wmax = 10 + fabsl(X[1]) + 1.25L*fabsl(X[0]) + 1;
        h = std::min(h, HCAP/wmax);
        h = std::min(h, 1.0L);
        ld Xn[5];
        for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
        bool cut = false;
        if (side == -1 && Xn[0] < -32) {
            h = root_in_step(c[0], -32, h);
            for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
            cut = true;
        }
        DStep D; D.s = s; D.h = h;
        for (int v = 0; v < 7; v++) for (int k = 0; k <= NT; k++) D.c[v][k] = c[v][k];
        DS.push_back(D);
        // grid points in [s, s + h)
        while ((ld)jg*(ld)ds < s + h) {
            ld sj = (ld)jg*(ld)ds;
            if (sj >= s && ng < maxgrid) {
                double* row = grid + (long)ng*(1 + 7*NOUT);
                row[0] = (double)sj;
                ld a[NOUT];
                for (int v = 0; v < 7; v++) {
                    tshift(c[v], sj - s, a);
                    for (int k = 0; k < NOUT; k++) row[1 + v*NOUT + k] = (double)a[k];
                }
                ng++;
            } else if (ng >= maxgrid) out[18] = 1;
            jg++;
        }
        ld thn = atan2l(sg*Xn[4], sg*Xn[3]);
        th += wrap(thn - th);
        q = evalp(c[5], h); xv = evalp(c[6], h);
        for (int v = 0; v < 5; v++) X[v] = Xn[v];
        s += h;
        if (cut) {
            ld r = X[0];
            ld hR, gR, aR, dR;
            int ok = right_ratio(X[1], r*X[2], r*r*X[3], &hR, &gR, &aR, &dR);
            out[3] = (double)s;
            if (!ok) break;
            out[1] = 1;
            out[2] = (double)((th - atanl(hR/32))/M_PI);
            out[4] = (double)hR; out[5] = (double)(40 + 320/hR);
            out[11] = (double)xv; out[12] = (double)q;
            for (int v = 0; v < 5; v++) out[13 + v] = (double)X[v];
            D_HR = hR; D_SCUT = s;
            break;
        }
        if (X[1] > Gmax) Gmax = X[1];
        if (!(X[1] > 0 && X[1] < 1.25L) || !std::isfinite((double)X[0])) break;
        if (side == 0) {
            ld P2 = Pof(X);
            if (X[1]*X[1]*P2 > AK*(1 + 1e-14L)) { side = 1; break; }
            else if (X[0] < -2 || Usof(X) < -1e-14L) { side = -1; }
        }
    }
    out[0] = side; out[6] = (double)D_S0; out[7] = (double)DS.size(); out[8] = ng; out[10] = (double)Gmax;
    if (out[1] != 1) DS.clear();
}

void mode_dense(double lamd, double ds, int maxgrid, double* out, double* grid) {
    for (int i = 0; i < 6; i++) out[i] = 0;
    if (DS.empty()) return;
    ld lam = lamd;
    ld y0 = D_U0 - lam*D_S0*D_V0/80, y1 = D_V0;
    ld nn = sqrtl(y0*y0 + y1*y1); y0 /= nn; y1 /= nn;
    ld th = atan2l(y1, y0), lsc = 0;
    int ng = 0;
    long jg = (long)ceill(D_S0/(ld)ds);
    ld a[NT + 1], b[NT + 1];
    for (size_t is = 0; is < DS.size(); is++) {
        const DStep& D = DS[is];
        const ld *r = D.c[0], *G = D.c[1];
        a[0] = y0; b[0] = y1;
        for (int k = 0; k < NT; k++) {
            ld ra = 0, Gb = 0, rb = 0;
            for (int i = 0; i <= k; i++) { ra += r[i]*a[k - i]; Gb += G[i]*b[k - i]; rb += r[i]*b[k - i]; }
            a[k + 1] = (ra - Gb - 0.1L*lam*b[k])/(k + 1);
            b[k + 1] = (10*a[k] - 1.5L*rb)/(k + 1);
        }
        while ((ld)jg*(ld)ds < D.s + D.h) {
            ld sj = (ld)jg*(ld)ds;
            if (sj >= D.s && ng < maxgrid) {
                double* row = grid + (long)ng*3;
                row[0] = (double)evalp(a, sj - D.s); row[1] = (double)evalp(b, sj - D.s); row[2] = (double)lsc;
                ng++;
            }
            jg++;
        }
        // lifted angle over the step, in 4 substeps
        ld pa = y0, pb = y1;
        for (int k = 1; k <= 4; k++) {
            ld t = D.h*k/4;
            ld na = evalp(a, t), nb = evalp(b, t);
            th += wrap(atan2l(nb, na) - atan2l(pb, pa));
            pa = na; pb = nb;
        }
        nn = sqrtl(pa*pa + pb*pb);
        y0 = pa/nn; y1 = pb/nn; lsc += logl(nn);
    }
    out[0] = (double)((th - atanl(D_HR/32))/M_PI);
    out[1] = (double)y0; out[2] = (double)y1; out[3] = (double)lsc; out[4] = ng;
}


// mode_right(lam, ds, maxgrid, out, grid): the right regular (Robin) lambda-mode, (u, v) ~ (32, h_R) at the cut,
// carried back along the stored shot.  Grid rows as in mode_dense (u, v, log-scale), same grid indices.
// out: 0 number of rows written, 1 last grid index + 1.
void mode_right(double lamd, double ds, int maxgrid, double* out, double* grid) {
    out[0] = out[1] = 0;
    if (DS.empty()) return;
    ld lam = lamd;
    long jfirst = (long)ceill(D_S0/(ld)ds);
    ld y0 = 32, y1 = D_HR;
    ld nn = sqrtl(y0*y0 + y1*y1); y0 /= nn; y1 /= nn;
    ld lsc = 0;
    ld col[2][2][NT + 1];
    long nmax = 0;
    for (long is = (long)DS.size() - 1; is >= 0; is--) {
        const DStep& D = DS[is];
        const ld *r = D.c[0], *G = D.c[1];
        for (int j = 0; j < 2; j++) {
            ld *a = col[j][0], *b = col[j][1];
            a[0] = (j == 0); b[0] = (j == 1);
            for (int k = 0; k < NT; k++) {
                ld ra = 0, Gb = 0, rb = 0;
                for (int i = 0; i <= k; i++) { ra += r[i]*a[k - i]; Gb += G[i]*b[k - i]; rb += r[i]*b[k - i]; }
                a[k + 1] = (ra - Gb - 0.1L*lam*b[k])/(k + 1);
                b[k + 1] = (10*a[k] - 1.5L*rb)/(k + 1);
            }
        }
        // transition over the step: columns = images of e1, e2
        ld p00 = evalp(col[0][0], D.h), p10 = evalp(col[0][1], D.h), p01 = evalp(col[1][0], D.h), p11 = evalp(col[1][1], D.h);
        ld det = p00*p11 - p01*p10;
        ld z0 = ( p11*y0 - p01*y1)/det, z1 = (-p10*y0 + p00*y1)/det;      // value at the start of the step
        nn = sqrtl(z0*z0 + z1*z1); z0 /= nn; z1 /= nn; lsc += logl(nn);
        long j0 = (long)ceill(D.s/(ld)ds);
        for (long jg = j0; (ld)jg*(ld)ds < D.s + D.h; jg++) {
            long row = jg - jfirst;
            if (row < 0 || row >= maxgrid) continue;
            ld t = (ld)jg*(ld)ds - D.s;
            ld q00 = evalp(col[0][0], t), q10 = evalp(col[0][1], t), q01 = evalp(col[1][0], t), q11 = evalp(col[1][1], t);
            grid[row*3 + 0] = (double)(q00*z0 + q01*z1);
            grid[row*3 + 1] = (double)(q10*z0 + q11*z1);
            grid[row*3 + 2] = (double)lsc;
            if (row + 1 > nmax) nmax = row + 1;
            out[0] += 1;
        }
        y0 = z0; y1 = z1;
    }
    out[1] = (double)nmax;
}

}  // extern "C"
