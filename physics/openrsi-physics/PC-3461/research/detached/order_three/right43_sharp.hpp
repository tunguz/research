// See right43.md. The cap comparison improves h<6 to h<177/32.
// Test r v - (177/32) u before dropping the propagated correlations.
if (stage == 7 && r.hi() <= -2.25 && u.lo() > 0 &&
    (1 + sq(r) - 9 * G).lo() > 0 &&
    (2 + .5 * sq(r) - 6 * G).lo() > 0) {
  Acc testH;
  testH.prod(x[2], x[4]);
  testH.add(-177. / 32, x[3]);
  auto y = testH.finish(1, p);
  if (I(y.x, y.yr).lo() > 0)
    return END;
}
