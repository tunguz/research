// Last-node sign test and cap bound. See right43.md.
if (c.lo() > 0 && !leftCut && stage == 5 && u.hi() < 0 && v.lo() > 0 &&
    (4 * u + v).hi() < 0) {
  I g1, a1, b1, u1, dB, dL;
  if (node(false, G, A, r, c * u, -c * v, dg, da, dr, c * du + dc * u,
           -c * dv - dc * v, dlg, g1, a1, b1, u1, dB, dL)) {
    if (debug)
      printf("node G %.6g+-%g A %.6g+-%g b %.6g+-%g U %.6g+-%g dB %.6g+-%g dL "
             "%.6g+-%g\n",
             g1.x, g1.r, a1.x, a1.r, b1.x, b1.r, u1.x, u1.r, dB.x, dB.r, dL.x,
             dL.r);
    if (g1.lo() > .43 && g1.hi() < .76 && b1.lo() > .5 && b1.hi() < 1.426 &&
        a1.hi() < 0 && u1.hi() < -.009 && dB.lo() > 0 && dL.hi() < 0)
      leftCut = true;
  }
}
if (leftCut && stage == 7 && A.lo() > 0 && u.lo() > 0 && G.lo() > .34 &&
    r.hi() <= -2.25) {
  I U = c * u, b = -r, B = 2 + .5 * sq(b) - 6 * G;
  if ((G + A / b).lo() > 69. / 128)
    for (int t = 31; t > 0; --t) {
      I p(t / 64.);
      if ((B - p * sq(b)).lo() <= 0)
        continue;
      I W = p * (1 - 2 * p) * sq(b) * b;
      if ((W - 6 * A).lo() <= 0 || (W * b - 12 * U).lo() <= 0)
        continue;
      I hi = G + (A + U / (3 * p * b)) / ((p + .5) * b);
      if (debug)
        printf("axis upper %g lower %g at %d\n", hi.hi(), (G + A / b).lo(), k);
      if (hi.hi() < 104. / 128) {
        ++paired;
        return HIT;
      }
    }
}
