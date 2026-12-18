// Positive inward W in the angular cap. See orient_return.md.
if (c.hi() < 0 && r.hi() <= -2 && (8 + sq(r) - 24 * G).lo() > 0) {
  I b = -r, U = c * u;
  if (u.hi() <= 0 || v.lo() >= 0)
    return END;
  if ((48 * A - b * b * b).hi() < 0 && ((b * v + I(3.75, 1.) * u).lo() > 0 ||
                                        (b * v + I(3.75, 1.) * u).hi() < 0))
    return END;
  // b0, a, d, L, H, cG, cA, cU
  static constexpr double sections[][8] = {
      {2, .154, .149, 2.84375, 4.625, 58, 46, 27},
      {2, .166, .099, 2.84375, 4.625, 41, 42, 32},
      {2.125, .199, .199, 2.875, 4.5, 31, 25, 16},
      {2.25, .237, .249, 2.9375, 4.40625, 18, 15, 11},
      {2.375, .278, .299, 2.96875, 4.34375, 13, 11, 8},
      {2.5, .299, .299, 3, 4.28125, 10, 7, 4}};
  for (auto &[b0, a, d, L, H, cg, ca, cu] : sections) {
    if (b.lo() < b0 || A.mag() > a || U.lo() < -d)
      continue;
    I J((L + H) / 2, (H - L) / 2);
    I val = b * v + J * u;
    if (val.lo() > 0 || val.hi() < 0)
      return END;
    I shift = dr / (2 - 6 * G + .5 * b * b);
    I dG = dg + shift * A, dA = da + shift * (U + .5 * r * A),
      dU = du + shift * (r * u - G * v),
      dV = dv + shift * (10 * u - 1.5 * r * v);
    I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
    I Z = up(max(cg * dG.mag(), max(ca * dA.mag(), cu * dPhys.mag())));
    I margin = b * u.mag() * Z;
    if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
      return HIT;
  }
}
