// Additional return section, used after the last divided-mode turn.
// See continuation.md for the persistence and variation estimates.
if (stage == 5 && r.hi() <= -1.5 && u.hi() < 0 && G.hi() <= .159 &&
    A.hi() <= 0 && A.lo() >= -.119 && (c * u).hi() <= .089 &&
    (-c * v).hi() <= .239) {
  I b = -r, J(3.25, .75);
  I possible = b * v + J * u;
  if (possible.lo() > 0 || possible.hi() < 0)
    return END;
  I B = 2 - 6 * G + .5 * b * b;
  I shift = dr / B;
  I dG = dg + shift * A, dA = da + shift * (c * u + .5 * r * A),
    dU = du + shift * (r * u - G * v),
    dV = dv + shift * (10 * u - 1.5 * r * v);
  I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
  I Z = up(max(48. * dG.mag(), max(48. * dA.mag(), 32. * dPhys.mag())));
  I margin = b * u.mag() * Z;
  if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
    return HIT;
}
