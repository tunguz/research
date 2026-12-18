// Third node from the left, first from the right. See zerolimit.md.
// Stage >= 3 with v strictly positive gives the lobe between nodes 2 and 3.
if (c.hi() < 0 && stage >= 3 && v.lo() > 0) {
  if (!leftCut && G.lo() > .65 && r.hi() < -2.35 && A.lo() > 0 &&
      A.hi() < .17 && u.hi() < 0 && (c * u).hi() < .14) {
    I b = -r, U = c * u, V = -c * v;
    I z = calc({dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
               {A, U - b * A * .5, .5 * b * b + 2 - 6 * G,
                G * V - b * U, 1.5 * b * V - 10 * U},
               dlg, b, -V);
    if (z.lo() > 0)
      leftCut = true;
  }
  if (leftCut && G.lo() > .8 && r.hi() < -1.9)
    return HIT;
}
