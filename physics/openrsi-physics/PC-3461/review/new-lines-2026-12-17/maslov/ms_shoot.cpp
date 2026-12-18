// ms_shoot.cpp -- copy of cx_shoot.cpp (counterexample search) with exact end geometry added (maslov study).
// cx_shoot.cpp -- long-double shooter for the counterexample search (floating point only).
//
// Lines up to the marked "New part" are copied unchanged from
// review/depth-experiments-2026-12-17/exp1_shoot.cpp (axis germ, right-end series, Taylor coefficients,
// witness functions). Units Lambda = -1, c = 1, unit inward slope at the shooting axis, data (g, p, K),
// polynomial s-system of UNIFORM_SHOT.md (6) in (r, G, A, u, v), ds = dx/sqrt(Q).
//
// Build:  clang++ -O3 -std=c++20 -shared -fPIC cx_shoot.cpp -o libcxshoot.so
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

// ------------------------------------------------------------------------- end geometry (new, maslov study)
// For the regular right germ with data (g, a0, d0) at t = 0 (unit inward slope at that axis), return
// log R(t) and x(t) at t, where R_t = R C / H, x_t = R / H, R(0) = 1, x(0) = 0, C = 6G - 2, H = 1 - 2 C t
// (UNIFORM_SHOT.md section 2), by power series in t of order NS.
static void endgeom(ld g, ld a0, ld d0, ld t, ld* logR, ld* xt) {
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
    const int N = NS;
    ld H[N + 1], iH[N + 1], CH[N + 1], lr[N + 2], R[N + 1], RH[N + 1], X[N + 2];
    H[0] = 1; for (int k = 1; k <= N; k++) H[k] = -2*C[k - 1];
    iH[0] = 1; for (int k = 1; k <= N; k++) { ld s = 0; for (int j = 1; j <= k; j++) s += H[j]*iH[k - j]; iH[k] = -s; }
    for (int k = 0; k <= N; k++) { ld s = 0; for (int j = 0; j <= k; j++) s += C[j]*iH[k - j]; CH[k] = s; }
    lr[0] = 0; for (int k = 0; k < N; k++) lr[k + 1] = CH[k]/(k + 1);
    R[0] = 1; for (int k = 1; k <= N; k++) { ld s = 0; for (int j = 1; j <= k; j++) s += j*lr[j]*R[k - j]; R[k] = s/k; }
    for (int k = 0; k <= N; k++) { ld s = 0; for (int j = 0; j <= k; j++) s += R[j]*iH[k - j]; RH[k] = s; }
    X[0] = 0; for (int k = 0; k < N; k++) X[k + 1] = RH[k]/(k + 1);
    ld e0 = 0, e1 = 0;
    for (int k = N; k >= 0; k--) { e0 = e0*t + lr[k]; e1 = e1*t + X[k]; }
    *logR = e0; *xt = e1;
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


// =====================================================================================================
// New part (counterexample search): a smooth, well-conditioned phase on the whole return side.
//
// The phase of UNIFORM_SHOT.md (7) compares the left mode with the regular right direction AT THE CUT
// r = -32. There the singular right mode dominates, so between integer levels that phase is a staircase
// (depth-experiments README, Experiment 1). Here the two are compared at the HALF-TIME section
// S: s = s_cut/2 (s = proper distance from the axis; s_cut from a first pass), with angles measured in
// the coordinates xi = (u - gamma v/4, omega v/10) in which the linearization at E+ is a rotation at rate
// omega (orientation preserving, so integer levels are unchanged). For deep shots S lies in the middle
// of the passage near E+, which makes It nearly linear in log(depth). The left mode is integrated forward
// from the axis to S (its dominant direction of integration), the regular right direction (32, h_R) is
// pulled back from the cut to S through the fundamental matrix of the mode equation (computed with cross
// products, i.e. as the kernel of the dominant component), and its lifted rotation between S and the cut
// is tracked step by step. Then
//     It = (F(theta_L(S)) - F(theta_R(S))) / pi,   F = lifted angle map of xi,
// with theta_R lifted so that its value at the cut is atan(h_R/32) as in UNIFORM_SHOT. It equals the
// UNIFORM_SHOT phase I exactly at every match (both are integers there), so {It = n+1} is the completed
// order-n set, and It is real analytic in (log g, log p, K) on the return side (S moves smoothly).
// =====================================================================================================
#include <vector>

static void coeffs7(ld c[7][NT + 1]) {
    // (r, G, A, u, v) as in coeffs(), plus q' = r q / 2 and x' = q (ds = dx / q).
    ld *r = c[0], *G = c[1], *A = c[2], *u = c[3], *v = c[4], *q = c[5], *x = c[6];
    for (int k = 0; k < NT; k++) {
        ld rr = 0, rA = 0, ru = 0, Gv = 0, rv = 0, rq = 0;
        for (int j = 0; j <= k; j++) {
            rr += r[j]*r[k - j]; rA += r[j]*A[k - j]; ru += r[j]*u[k - j];
            Gv += G[j]*v[k - j]; rv += r[j]*v[k - j]; rq += r[j]*q[k - j];
        }
        ld kk = k + 1;
        r[k + 1] = (6*G[k] - (k == 0 ? 2.0L : 0.0L) - 0.5L*rr)/kk;
        G[k + 1] = A[k]/kk;
        A[k + 1] = (0.5L*rA + u[k])/kk;
        u[k + 1] = (ru - Gv)/kk;
        v[k + 1] = (10*u[k] - 1.5L*rv)/kk;
        q[k + 1] = 0.5L*rq/kk;
        x[k + 1] = q[k]/kk;
    }
}

static ld stepsize5(ld c[7][NT + 1]) {
    ld M = 1;
    for (int v = 0; v < 5; v++) M = std::max(M, fabsl(c[v][0]));
    ld a1 = 0, a2 = 0;
    for (int v = 0; v < 5; v++) { a1 = std::max(a1, fabsl(c[v][NT - 1])); a2 = std::max(a2, fabsl(c[v][NT])); }
    ld rho = 1e30L;
    if (a1 > 0) rho = std::min(rho, powl(M/a1, 1.0L/(NT - 1)));
    if (a2 > 0) rho = std::min(rho, powl(M/a2, 1.0L/NT));
    return 0.16L*rho;
}

static ld root_poly(const ld* c, ld target, ld h) {
    // c(tau) - target changes sign on [0, h]; assume c increasing or decreasing; bisection + Newton
    ld lo = 0, hi = h, tau = h/2;
    ld flo = evalp(c, 0) - target;
    for (int it = 0; it < 120; it++) {
        ld f = evalp(c, tau) - target;
        if ((f > 0) == (flo > 0)) lo = tau; else hi = tau;
        ld df = evald(c, tau);
        ld tn = (df != 0) ? tau - f/df : (lo + hi)/2;
        tau = (tn > lo && tn < hi) ? tn : (lo + hi)/2;
        if (hi - lo < 1e-22L*(1 + h)) break;
    }
    return tau;
}

static inline ld unwrap_to(ld prev, ld a) {
    // lift angle a (any branch) to be within pi of prev
    ld d = a - prev;
    d = fmodl(d, 2*M_PI);
    if (d > M_PI) d -= 2*M_PI;
    if (d <= -M_PI) d += 2*M_PI;
    return prev + d;
}

struct Pass {
    int side = 0;          // -1 return, +1 escape, 0 undecided / failed
    int ok = 0;            // cut reached and right end computed
    ld I = 0;              // UNIFORM_SHOT phase
    ld x_cut = 0, s_cut = 0, hR = 0, gR = 0, pR = 0, logk = 0, logk_exact = 0, ell = 0, xend = 0;
    ld thL_S = 0, thR_S = 0, It = 0, It_raw = 0, chk = 0, s_S = 0, x_S = 0;
    ld rmin = 0, dmin = 1e30L, s_dmin = 0;
    int nsteps = 0;
    int why = 0;           // 0 normal, 1 G<=0, 2 G>=1, 3 non-finite, 4 smax
    ld Xend[5] = {0, 0, 0, 0, 0};
};

// One pass. If xmid > 0, the comparison section s = xmid is used (pass 2).
static Pass run_pass(ld g, ld p, ld K, ld smax, ld xmid) {
    Pass R;
    ld m = upper_root(K), gam = sqrtl(3*m - 1), AK = 2*m*m*m*(1 - m);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    ld sg = (d0 >= 0) ? 1.0L : -1.0L;
    ld X[5], s, logq0;
    const ld x0 = 1e-4L;
    germ(g, p, K, x0, X, &s, &logq0);
    ld q = expl(logq0), x = x0;
    ld c[7][NT + 1];
    ld th = atan2l(sg*X[4], sg*X[3]);
    ld rmin = X[0];
    int side = 0;
    bool track = false;
    ld Y[2][2] = {{1, 0}, {0, 1}};
    ld ym[2][2][NT + 1];
    std::vector<ld> Ys;    // stored fundamental matrices after S (4 per step)
    ld logq = logq0;
    while (s < smax) {
        R.nsteps++;
        for (int v = 0; v < 5; v++) c[v][0] = X[v];
        c[5][0] = q; c[6][0] = x;
        coeffs7(c);
        if (track) {
            for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) ym[j][i][0] = Y[j][i];
            coeffs_mode((ld (*)[NT + 1])c, ym);
        }
        ld h = stepsize5(c);
        ld wmax = 10 + fabsl(X[1]) + 1.25L*fabsl(X[0]) + 1;
        h = std::min(h, 0.5L/wmax);
        h = std::min(h, 1.0L);
        // section crossing (pass 2)
        if (xmid > 0 && !track && s + h >= xmid) {
            ld tau = xmid - s;
            if (tau < 0) tau = 0;
            ld Xn[5];
            for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], tau);
            th = unwrap_to(th, atan2l(sg*Xn[4], sg*Xn[3]));
            q = evalp(c[5], tau); x = evalp(c[6], tau);
            for (int v = 0; v < 5; v++) X[v] = Xn[v];
            s += tau;
            track = true;
            R.thL_S = th; R.s_S = s; R.x_S = x;
            Y[0][0] = 1; Y[0][1] = 0; Y[1][0] = 0; Y[1][1] = 1;
            Ys.push_back(1); Ys.push_back(0); Ys.push_back(0); Ys.push_back(1);
            continue;
        }
        ld Xn[5];
        for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], h);
        if (side == -1 && Xn[0] < -32) {
            ld tau = root_poly(c[0], -32.0L, h);
            for (int v = 0; v < 5; v++) Xn[v] = evalp(c[v], tau);
            if (track) {
                for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) Y[j][i] = evalp(ym[j][i], tau);
                Ys.push_back(Y[0][0]); Ys.push_back(Y[0][1]); Ys.push_back(Y[1][0]); Ys.push_back(Y[1][1]);
            }
            th = unwrap_to(th, atan2l(sg*Xn[4], sg*Xn[3]));
            q = evalp(c[5], tau); x = evalp(c[6], tau);
            s += tau;
            logq += 0.5L*evali(c[0], tau);
            ld r = Xn[0];
            ld hR, gR, aR, dR;
            int ok = right_ratio(Xn[1], r*Xn[2], r*r*Xn[3], &hR, &gR, &aR, &dR);
            R.x_cut = x; R.s_cut = s;
            if (ok) {
                R.ok = 1;
                R.I = (th - atanl(hR/32))/M_PI;
                R.hR = hR; R.gR = gR; R.pR = aR + 2*gR*(1 - gR);
                ld Cr = 6*gR - 2, tt = 1.0L/1024;
                ld logqunit = 0.5L*logl(tt) - 0.5L*logl(1 - 2*Cr*tt);
                R.logk = logq - logqunit;
                {
                    ld lR, xe;
                    endgeom(gR, aR, dR, tt, &lR, &xe);
                    R.logk_exact = logq - (0.5L*logl(tt) + lR);
                    R.xend = xe;
                    R.ell = x + expl(R.logk_exact)*xe;
                }
                if (track) {
                    // Y columns: Y[j] = image of e_j (Y[j][0], Y[j][1]) = (u, v) components
                    ld a11 = Y[0][0], a21 = Y[0][1], a12 = Y[1][0], a22 = Y[1][1];
                    ld w1 = 32, w2 = hR;
                    // c = adj(Y) w  (direction of Y^{-1} w)
                    ld c1 = a22*w1 - a12*w2, c2 = -a21*w1 + a11*w2;
                    ld nc = sqrtl(c1*c1 + c2*c2);
                    c1 /= nc; c2 /= nc;
                    ld ang0 = atan2l(c2, c1), a = ang0;
                    size_t ns = Ys.size()/4;
                    for (size_t k = 1; k < ns; k++) {
                        ld y1 = Ys[4*k + 0]*c1 + Ys[4*k + 2]*c2;
                        ld y2 = Ys[4*k + 1]*c1 + Ys[4*k + 3]*c2;
                        a = unwrap_to(a, atan2l(y2, y1));
                    }
                    ld target = atanl(hR/32);
                    ld kk = roundl((target - a)/M_PI);
                    R.chk = fabsl(target - a - kk*M_PI);
                    R.thR_S = ang0 + kk*M_PI;
                    R.It_raw = (R.thL_S - R.thR_S)/M_PI;
                    ld om = 0.5L*sqrtl(25 - 35*m);
                    auto Fxi = [&](ld th) {
                        ld cu = cosl(th), sv = sinl(th);
                        ld a2 = atan2l(om/10*sv, cu - gam/4*sv);
                        ld d = fmodl(a2 - th, 2*M_PI);
                        if (d > M_PI) d -= 2*M_PI;
                        if (d <= -M_PI) d += 2*M_PI;
                        return th + d;
                    };
                    R.It = (Fxi(R.thL_S) - Fxi(R.thR_S))/M_PI;
                }
            }
            break;
        }
        th = unwrap_to(th, atan2l(sg*Xn[4], sg*Xn[3]));
        logq += 0.5L*evali(c[0], h);
        q = evalp(c[5], h); x = evalp(c[6], h);
        if (track) {
            for (int j = 0; j < 2; j++) for (int i = 0; i < 2; i++) Y[j][i] = evalp(ym[j][i], h);
            Ys.push_back(Y[0][0]); Ys.push_back(Y[0][1]); Ys.push_back(Y[1][0]); Ys.push_back(Y[1][1]);
        }
        for (int v = 0; v < 5; v++) X[v] = Xn[v];
        s += h;
        // before the return witness a shot with G >= 1 escapes (no solution); after it, G is allowed up to
        // 3 so that the phase stays defined on return shots that overshoot G = 1 on the way to the cap
        // (such shots are never solutions, since every solution has 0 < G < 1; they sit next to near-matches,
        // where the singular right mode lifts G near the cap)
        ld Gmax = (side == -1) ? 3.0L : 1.0L;
        if (!(X[1] > 0 && X[1] < Gmax) || !std::isfinite((double)X[0])) {
            R.why = !std::isfinite((double)X[0]) ? 3 : (X[1] <= 0 ? 1 : 2);
            for (int v = 0; v < 5; v++) R.Xend[v] = X[v];
            break;
        }
        if (side == 0) {
            if (X[0] < rmin) rmin = X[0];
            ld dist = fabsl(X[0] - 2*gam) + fabsl(X[1] - m) + fabsl(X[2]) + fabsl(X[3]) + fabsl(X[4]);
            if (dist < R.dmin) { R.dmin = dist; R.s_dmin = s; }
            ld P = Pof(X);
            if (X[1]*X[1]*P > AK*(1 + 1e-14L)) side = 1;
            else if (X[0] < -2 || Usof(X) < -1e-14L) side = -1;
            if (side == 1) break;
        }
    }
    if (s >= smax) R.why = 4;
    R.side = side; R.rmin = rmin;
    return R;
}

extern "C" {

void constants(double K, double* out) {
    ld m = upper_root(K);
    out[0] = (double)m; out[1] = (double)sqrtl(3*m - 1); out[2] = (double)(0.5L*sqrtl(25 - 35*m));
    out[3] = (double)(2*m*m*m*(1 - m));
}

// Smooth-phase shot. Inputs: log g = lg_hi + lg_lo, log p = lp_hi + lp_lo, K, smax, want (0: side only,
// 1: also UNIFORM_SHOT I, 2: also smooth phase It).
// out[0] side (-1 return, +1 escape, 0 undecided/failed)   out[1] status (1: I ok; 2: I and It ok)
// out[2] I (UNIFORM_SHOT)   out[3] It (half-length phase)   out[4] d0 = G''(0)
// out[5] log(k_R/k_L) at the cut (slope ratio)   out[6] g_R   out[7] p_R   out[8] x_cut   out[9] s_cut
// out[10] consistency of the right-direction lift (should be ~0)   out[11] s at S
// out[12] It_raw (same section, raw (u, v) angles)   out[13] rmin before witness   out[14] steps (pass 2)
// out[15] why pass 1 stopped early: 0 normal, 1 G<=0, 2 G>=1, 3 non-finite, 4 smax
void shot2(double lg_hi, double lg_lo, double lp_hi, double lp_lo, double Kd, double smax, int want,
           double* out) {
    for (int i = 0; i < 16; i++) out[i] = 0;
    ld K = Kd;
    ld g = expl((ld)lg_hi + (ld)lg_lo), p = expl((ld)lp_hi + (ld)lp_lo);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    out[4] = (double)d0;
    Pass A = run_pass(g, p, K, smax, -1);
    out[0] = A.side; out[13] = (double)A.rmin; out[15] = A.why;
    if (want == 0 || A.side != -1 || !A.ok) return;
    out[1] = 1; out[2] = (double)A.I; out[5] = (double)A.logk; out[6] = (double)A.gR; out[7] = (double)A.pR;
    out[8] = (double)A.x_cut; out[9] = (double)A.s_cut;
    if (want < 2) return;
    Pass B = run_pass(g, p, K, smax, A.s_cut/2);
    if (B.side != -1 || !B.ok) return;
    out[1] = 2; out[3] = (double)B.It; out[10] = (double)B.chk; out[11] = (double)B.s_S; out[14] = B.nsteps;
    out[12] = (double)B.It_raw;
    // consistency: same integer structure as I
    (void)0;
}

// shot3 (maslov study): as shot2, plus out[16] log(k_R/k_L) from the exact end integrals, out[17] full length
// ell = x_cut + k_R x_end, out[18] x_end (unit-slope x at t = 1/1024 of the right germ), out[19] h_R,
// out[20] a_R, out[21] d_R (fitted right germ), out[22] I from pass 2, out[23] x at the section S
void shot3(double lg, double lp, double Kd, double smax, int want, double* out) {
    for (int i = 0; i < 24; i++) out[i] = 0;
    ld K = Kd;
    ld g = expl((ld)lg), p = expl((ld)lp);
    ld d0 = K/(2*g*p) - 2*(1 - g)*(p - g);
    out[4] = (double)d0;
    Pass A = run_pass(g, p, K, smax, -1);
    out[0] = A.side; out[13] = (double)A.rmin; out[15] = A.why;
    if (want == 0 || A.side != -1 || !A.ok) return;
    out[1] = 1; out[2] = (double)A.I; out[5] = (double)A.logk; out[6] = (double)A.gR; out[7] = (double)A.pR;
    out[8] = (double)A.x_cut; out[9] = (double)A.s_cut;
    out[16] = (double)A.logk_exact; out[17] = (double)A.ell; out[18] = (double)A.xend; out[19] = (double)A.hR;
    if (want < 2) return;
    Pass B = run_pass(g, p, K, smax, A.s_cut/2);
    if (B.side != -1 || !B.ok) return;
    out[1] = 2; out[3] = (double)B.It; out[10] = (double)B.chk; out[11] = (double)B.s_S; out[14] = B.nsteps;
    out[12] = (double)B.It_raw; out[22] = (double)B.I; out[23] = (double)B.x_S;
}

void shot3_batch(int n, const double* lg, const double* lp, const double* K, double smax, int want, double* out) {
    for (int i = 0; i < n; i++) shot3(lg[i], lp[i], K[i], smax, want, out + 24*i);
}

// Batch version: n points (lg, lp) as doubles (hi only), fills out[16*i ...]
void shot2_batch(int n, const double* lg, const double* lp, double Kd, double smax, int want, double* out) {
    for (int i = 0; i < n; i++) shot2(lg[i], 0.0, lp[i], 0.0, Kd, smax, want, out + 16*i);
}

}  // extern "C"
