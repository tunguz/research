// Flux orientation only. The interior inequalities are valid for either
// sign and every order. See reversal.md, equations (3) and (4).
if (G.lo() >= .667 && r.lo() > 0 && (32 * G - 16 - sq(r)).lo() >= 0)
  return ESCAPE;
{
  I peak = (16 + sq(I(max(r.hi(), 0.)))) / 32.;
  I M = min(1., max((I(2) / 3.).hi(), peak.hi()));
#ifdef PC3461_THREE_RISE
  if (r.lo() > 0 && G.lo() > .5) {
    I a = A/G, C = 6*G-4;
    bool strict = a.lo() > 0 && (r-a).lo() > 0 &&
                  (2*r*a - sq(a) - C).hi() < 0;
    if (G.lo() >= .667 || strict) {
      I E = .25*sq(r) + 1.5*r*a - .75*sq(a) - C;
      if ((E*sq(M)-2*sq(G)*G).hi() < 0)
        return NODE;
    }
  }
#endif
#ifdef PC3461_THREE_CROSS
  // At the first downward crossing of H=sqrt(K/2), the warp is at
  // most max(3/5 - L/5, peak - L/8). Here L = H/G^2 at the crossing.
  // For K <= 1/128, H >= 8K there. Allow H already below threshold.
  if (high <= 1. / 128) {
    I bound = min(1., max((I(3) / 5.).hi(), peak.hi()));
    I L = 8 * I(max(low, ang.lo())) / sq(bound);
    double atCross = max((I(3) / 5. - L / 5.).hi(), (peak - L / 8.).hi());
    M = min(M.hi(), max(G.hi(), atCross));
  }
#endif
  if ((2 * sq(G * H0) -
#ifdef PC3461_THREE_CROSS
       I(min(high, ang.hi())) * sq(M)).lo()
#else
       ang * sq(M)).lo()
#endif
      > 0) {
    I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
    if ((r * H0 - S).lo() > 0 && (G * S + A * H0).lo() > 0)
      return NODE;
  }
}

#ifdef PC3461_THREE_EARLY
// Earlier cap from neg_low_phase.md (2a). The divided signs at the
// right end of an order-three match are u>0, v<0 for either sign.
if (r.hi() <= -1) {
  I b = -r, B = .5 * sq(b) + 2 - 6 * G, X = 2 - .25 * sq(b);
  bool cap = b.lo() >= 2.83 || (16 * B - 11 * X).lo() >= 0 ||
             (b.lo() >= 1.125 && (3 * B - 2 * X).lo() >= 0) ||
             (b.lo() >= 2 && (8 * B - 5 * X).lo() >= 0);
#ifdef PC3461_THREE_ENERGY
  if (!cap && B.lo() >= 0) {
    double z = max(0., max((9 * G - 1 - sq(b)).hi(), ((5 - 4 * sq(b)) / 7.).hi()));
    if (z <= .5) {
      I d = z * (6 - 2 * I(z));
      if (z == 0 || (1458 * I(max(low, ang.lo())) - sq(d) * d).lo() > 0)
        cap = true;
    }
  }
#endif
  if (cap) {
    if (u.hi() <= 0 || v.lo() >= 0 || (b * v + 2 * u).lo() > 0 ||
        (b * v + 6 * u).hi() < 0)
      return END;
    stage = 7;
  }
}
#endif

#ifdef PC3461_THREE_LATE
// In the final quadrant with lambda < 0, A_s < -b*A/2.
// A bound on the maximum G gives an upper barrier for h=-b*v/u.
if (stage == 7 && c.hi() < 0 && u.lo() > 0 && r.hi() <= -1) {
  I b = -r, b0 = b.lo();
  I maxG = I(G.hi()) + 2 * I(max(A.hi(), 0.)) / b0;
  if ((sq(b0) / 2. + 2 - 6 * maxG).lo() > 0) {
    for (double z : {4., 4.5, 5., 5.5, 6., 7., 8., 9., 10., 11., 12.})
      if ((b * v + z * u).hi() < 0 &&
          ((3 * z - 10) * sq(b0) + z * (2 - (6 + z) * maxG)).lo() > 0)
        return END;
  }
}
#endif

#ifdef PC3461_THREE_SECTION
#include "orient_return.hpp"
#endif
