// Additional return section, used after the last divided-mode turn.
// See ../order_two/continuation.md for the persistence and variation estimates.
if (stage == 7 && c.lo() > 0 && r.hi() <= -1.5 && u.lo() > 0 &&
    G.hi() <= .159 && A.hi() <= 0 && A.lo() >= -.119 && (c * u).hi() <= .089 &&
    (-c * v).hi() <= .239) {
  I b = -r, J(3.25, .75);
  I possible = b * v + J * u;
  if (possible.lo() > 0 || possible.hi() < 0)
    return END;
  I B = 2 - 6 * G + .5 * b * b;
  I shift = dr / B;
  I dG = dg + shift * A, dA = da + shift * (c * u + .5 * r * A),
    dU = du + shift * (r * u - G * v), dV = dv + shift * (10 * u - 1.5 * r * v);
  I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
  I Z = up(max(48. * dG.mag(), max(48. * dA.mag(), 32. * dPhys.mag())));
  I margin = b * u.mag() * Z;
  if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
    return HIT;
}
// Checks at a decreasing warp on the final lobe in the positive inward shot.
// See ../order_two/continuation.md. Requires the global order-three quadrant
// lower bound.
if (stage == 7 && c.hi() < 0 && A.hi() < 0 && u.lo() > 0 && r.hi() <= -1.5) {
  I U = c * u, b = -r;
  bool wideCut =
      r.hi() <= -2 && G.hi() <= .364 && A.lo() >= -.609 && U.lo() >= -.609;
  bool lateCut =
      r.hi() <= -2.25 && G.hi() <= .5 && A.lo() >= -.179 && U.lo() >= -.179;
  bool lowCut = G.hi() <= .199 && A.lo() >= -.149 && U.lo() >= -.099;
  if (wideCut || lateCut || lowCut) {
    I J = wideCut ? I(3.375, .625) : lateCut ? I(3.75, 1.) : I(3.25, .75);
    I possible = b * v + J * u;
    if (possible.lo() > 0 || possible.hi() < 0)
      return END;
    I shift = dr / (2 - 6 * G + .5 * b * b);
    I dG = dg + shift * A, dA = da + shift * (U + .5 * r * A),
      dU = du + shift * (r * u - G * v),
      dV = dv + shift * (10 * u - 1.5 * r * v);
    I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
    I Z = wideCut || lateCut
              ? up(max(18. * dG.mag(), max(12. * dA.mag(), 6. * dPhys.mag())))
              : up(max(32. * dG.mag(), max(24. * dA.mag(), 13. * dPhys.mag())));
    I margin = b * u.mag() * Z;
    if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
      return HIT;
  }
}
