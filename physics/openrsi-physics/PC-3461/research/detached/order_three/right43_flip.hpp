// Fixed-Q Lyapunov form, valid from the sample to the regular axis.
// See right43.md for the bounds and right43.py for the exact matrix tests.
if (stage == 7 && c.hi() < 0 && r.hi() <= -2 && G.hi() < .41 &&
    A.hi() < 0 && A.lo() > -.82 && u.lo() > 0 && (c * u).lo() > -.82) {
  I b = -r, U = c * u, V = -c * v, B = 2 - 6 * G + .5 * sq(b);
  if (B.lo() > 0) {
    static constexpr int C0[5][5] = {
        {-1000000, -231127, -1000000, -291960, -645869},
        {-231127, -1000000, -255193, -378084, 21443},
        {-1000000, -255193, 1000000, 200733, 146962},
        {-291960, -378084, 200733, -1000000, -1000000},
        {-645869, 21443, 146962, -1000000, 1000000},
    };
    static constexpr int C1[5][5] = {
        {-139978, -70578, 335787, -171946, 391251},
        {-70578, -628766, -169552, -322019, 44245},
        {335787, -169552, -1000000, 14064, -210213},
        {-171946, -322019, 14064, -742764, 568649},
        {391251, 44245, -210213, 568649, -747476},
    };
    Vec field{A, U - .5 * b * A, B, -b * U + G * V, -10 * U + 1.5 * b * V};
    Vec col{dg, da, -dr, c * du + dc * u, -c * dv - dc * v};
    Vec z, d;
    for (int i = 0; i < 5; ++i) {
      I x = col[i] + 2 * dlg * field[i] / b;
      z[i] = x.x;
      d[i] = I(0, x.r);
    }
    I R(0), p = I(5) / b - 1;
    for (int i = 0; i < 5; ++i) {
      I a(0), e(0);
      for (int j = 0; j < 5; ++j) {
        I y = C0[i][j] + p * C1[i][j];
        a = a + y * z[j];
        e = e + y * d[j];
      }
      R = R + a * (z[i] + 2 * d[i]) + e * d[i];
    }
    if (R.lo() > 0)
      return HIT;
  }
}
