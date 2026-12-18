// Extra tests inserted at the start of the cap checks in AxisTest::test
// by neg_low.py. The physical fields are U = c*u, V = -c*v.
// See neg_low.md for the comparison with the opposite axis.
#ifdef PC3461_NEG_LOW_EARLY
if (phase == 5 && A.hi() < 0 && r.hi() <= -2 && G.hi() <= .5) {
  I b = -r;
  if ((b * V - 5 * U).hi() < 0 || (b * V - (I(14) / 5) * U).lo() > 0)
    return END;
  I C = 6 * G - 2;
  for (double a : {1., 1.02, 1.05, 1.1, 1.2}) {
    I t = I(a) / b;
    if ((1 - I(a) + .5 * C * t * t).hi() >= 0)
      continue;
    I h = 1 - .5 * I(max(0., C.hi())) * t * t;
    if (h.lo() > 0 &&
        (G + A * t + I(min(0., U.lo())) * t * t / h - .25).lo() >= 0)
      return ++conditional, NODE;
    break;
  }
}
#endif
if (r.hi() <= -3) {
  I b = -r;
  if ((G - .25 - 2 * I(max(0., -A.lo())) / b +
       2 * I(min(0., U.lo())) / (b * b - 6))
          .lo() >= 0)
    return ++conditional, NODE;
}
