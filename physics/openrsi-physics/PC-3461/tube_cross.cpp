bool cross(const Box &u, const Pars &c) {
  auto S = u.state();
  auto [r, p, l, h, j] = S;
  if (r.hi() < -.5 || r.lo() > .55 || p.lo() > .04 || (l - c.L0).mag() > .65 ||
      h.mag() > .6)
    return false;
  auto [dr, dp, dl, dh, dj] = u.tangent();
  try {
    I U = logRatio(c.J0 * c.L0 / (l * j)), M = -U / c.z;
    if (M.hi() > .179999999)
      return false;
    I W = logRatio(l / c.L0), q = c.J0 / (4 - 2 * c.m);
    I e = -(W + q * U) / 3, et = -(h + q * p) / 3, E = e / c.z;
    if (E.mag() > .5)
      return false;
    I chi = c.a * e - c.b * U, f = root(I(2)) * expSmall(-chi) / c.d;
    I R = f * (r + c.a * et - c.b * p), Z = f * c.d * et / c.z, P = f * p / c.z;
    if (P.hi() > .239999999 || R.lo() < -.769999999 || R.hi() > 1.099999999)
      return false;
    bool first = M.hi() <= .099999999;

    I B = Z + c.d * R * E / 2;
    I G = reconstruct(S);
    I Gt = (-dl - dj + 4 * (dr * p + r * dp) -
            2 * ((2 * p + h) * dp + (p + 2 * h) * dh) / 3) /
           6;
    I dU = -dj / j - dl / l, alt = 3 * Gt / G + dl / l;
    if (alt.r < dU.r)
      dU = alt;
    if ((2 * G - j).lo() > .25) {
      I alt2 = (4 * (dr * p + r * dp) -
                2 * ((2 * p + h) * dp + (p + 2 * h) * dh) / 3 +
                (2 * G + j - l) * dl / l) /
               (2 * G - j);
      if (alt2.r < dU.r)
        dU = alt2;
    }
    I de = -(dl / l + q * dU) / 3, dchi = c.a * de - c.b * dU,
      det = -(dh + q * dp) / 3;
    I dZ = f * c.d * (det - et * dchi) / c.z;
    I dR = f * (dr + c.a * det - c.b * dp) - R * dchi;
    I dP = f * (dp - p * dchi) / c.z;
    I dE = de / c.z, dB = dZ + c.d * (R * dE + E * dR) / 2;
    I dJ = dP + dU / c.z + 1.5 * c.d * ((B + c.d * E) * dE + E * dB);
    if (lowerAbs(dJ) < 1.e-9)
      return false;
    I ratio = dR / dJ,
      de2 = (c.O2 - c.z * square(R) / 4) * square(dE / dJ) + square(dB / dJ);
    auto pass = [&](double am, double ap, I a1, double C, double j0) {
      double upper = min(M.hi(), ((P + 1.5 * c.d * E * B) / j0).hi());
      if (upper < 0)
        return false;
      I top = ap - a1 * R;
      return top.lo() > 0 && (ratio * upper).lo() > -am &&
             (ratio * upper - top).hi() < 0 &&
             (de2 * upper).hi() < C * C - 1.e-8;
    };
    if (M.hi() <= .039999999 &&
        pass(.529999999, .729999999, I(.15, 1.e-10), .42, .819999999))
      return true;
    if (M.hi() <= .079999999 && R.lo() >= -.699999999 &&
        pass(.529999999, .729999999, I(.15, 1.e-10), .42, .809999999))
      return true;
    if (M.hi() <= .119999999 && R.lo() >= -.619999999 &&
        pass(.449999999, .659999999, I(.18, 1.e-10), .42, .799999999))
      return true;
    if (first && R.lo() >= -.599999999 &&
        pass(.429999999, .649999999, I(.27, 1.e-10), .42, .799999999))
      return true;
    return R.lo() >= -.479999999 &&
           pass(.339999999, .469999999, I(.21, 1.e-10), .35, .75);
  } catch (Bad &) {
    return false;
  }
}
