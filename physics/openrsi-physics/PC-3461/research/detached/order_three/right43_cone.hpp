// Fixed-Q Lyapunov form, valid from the sample to the regular axis.
// See right43.md for the bounds and right43.py for the exact matrix tests.
if (stage == 7 && c.lo() > 0 && r.hi() <= -2.25 && G.lo() > .6 &&
    A.lo() > 0 && A.hi() < .21 && u.lo() > 0 && (c * u).hi() < .2) {
  I b = -r, U = c * u, V = -c * v, B = 2 - 6 * G + .5 * sq(b);
  if (B.lo() > 0) {
    static constexpr int C0[5][5] = {
        {-263657, 1000000, -1000000, 406881, 75752},
        {1000000, -1000000, -1000000, -762772, 138508},
        {-1000000, -1000000, 650766, -1000000, 76360},
        {406881, -762772, -1000000, -1000000, -1000000},
        {75752, 138508, 76360, -1000000, 245513},
    };
    static constexpr int C1[5][5] = {
        {1000000, 876827, -230143, -128434, 18341},
        {876827, -446673, 52031, -82069, 424067},
        {-230143, 52031, -93120, 259414, 67500},
        {-128434, -82069, 259414, 535290, 24397},
        {18341, 424067, 67500, 24397, 202869},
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
