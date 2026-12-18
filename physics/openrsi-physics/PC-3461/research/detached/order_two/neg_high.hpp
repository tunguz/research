// Extra exclusion for the central-flux orientation. Inserted before the
// ordinary flux checks by neg_high.py. See neg_high.md.
if (r.lo() > 0 && A.lo() > 0 && G.lo() > .6) {
  I a = A / G, C = 6 * G - 4;
  if ((r - a).lo() > 0 && (2 * r * a - sq(a) - C).hi() < 0 &&
      (sq(r) * .25 + 1.5 * r * a - .75 * sq(a) - C - 2 * sq(G) * G).hi() < 0)
    return NODE;
}
