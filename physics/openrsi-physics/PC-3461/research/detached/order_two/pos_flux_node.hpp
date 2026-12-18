// Enclose the next V=0 section. Use signed variables U/c, V/c in the
// right shot and c=1 in the left shot. Both inputs are negative.
// Inputs are in the current inward orientation. Outputs use global b=-r
// with r measured from the positive-W end.  See pos_flux_right.md.
#pragma once
using LocalJet = std::array<I, 11>;
inline LocalJet node_rhs(LocalJet z, I c, I dc) {
  auto [g, a, r, u, v, dg, da, dr, du, dv, l] = z;
  return {a,
          c * u + .5 * r * a,
          6 * g - 2 - .5 * r * r,
          g * v + r * u,
          -1.5 * r * v - 10 * u,
          da,
          c * du + dc * u + .5 * (dr * a + r * da),
          6 * dg - r * dr,
          dg * v + g * dv + dr * u + r * du,
          -1.5 * (dr * v + r * dv) - 10 * du,
          .5 * dr};
}
// First variation of the preceding polynomial, applied to w.
inline LocalJet node_diff(LocalJet z, LocalJet w, I c, I dc) {
  auto [g, a, r, u, v, dg, da, dr, du, dv, l] = z;
  auto [G, A, R, U, V, DG, DA, DR, DU, DV, L] = w;
  return {A,
          c * U + .5 * (R * a + r * A),
          6 * G - r * R,
          G * v + g * V + R * u + r * U,
          -1.5 * (R * v + r * V) - 10 * U,
          DA,
          c * DU + dc * U + .5 * (DR * a + dr * A + R * da + r * DA),
          6 * DG - R * dr - r * DR,
          DG * v + dg * V + G * dv + g * DV + DR * u + dr * U + R * du + r * DU,
          -1.5 * (DR * v + dr * V + R * dv + r * DV) - 10 * DU,
          .5 * DR};
}
inline bool node(bool right, I c, I dc, I G, I A, I r, I U, I V, I dg, I da,
                 I dr, I dU, I dV, I dl, I &nodeG, I &nodeA, I &nodeB, I &nodeU,
                 I &nodeDB, I &nodeDL) {
  if (!(V.hi() < 0 && U.hi() < 0))
    return false;
  try {
    LocalJet x{G, A, r, U, V, dg, da, dr, dU, dV, dl};
    bool seen = false;
    constexpr double h = 1. / 64;
    for (int k = 0; k < 17; ++k) {
      LocalJet f = node_rhs(x, c, dc), tube = x, slopes = f;
      // Picard enclosure by the first-exit criterion.
      for (int n = 0;; ++n) {
        for (int i = 0; i < 11; i++)
          tube[i].r = up(x[i].r + 1.25 * h * slopes[i].mag() + 0x1p-65);
        slopes = node_rhs(tube, c, dc);
        bool ok = true;
        for (int i = 0; i < 11; i++)
          if (!(up(x[i].r + h * slopes[i].mag()) < tube[i].r))
            ok = false;
        if (ok)
          break;
        if (n == 10)
          return false;
      }
      // Taylor to first order with the interval second derivative.
      LocalJet dd = node_diff(tube, slopes, c, dc);
      LocalJet y;
      for (int i = 0; i < 11; i++) {
        y[i] = x[i] + h * f[i] + (.5 * h * h) * dd[i];
        y[i].check();
      }
      if (tube[4].lo() <= 0 && tube[4].hi() >= 0) {
        if (!(tube[3].hi() < 0))
          return false;
        // Each possible zero lies in the tube. Correct for its moving
        // time by adding dV/(10U) times the vector field at V=0.
        auto [g, a, b, u, v, dg0, da0, db, du, dv, l] = tube;
        I shift = dv / (10 * u);
        I corrected = db + shift * (6 * g - 2 - .5 * b * b);
        auto add = [&](I &dst, I val) {
          if (!seen)
            dst = val;
          else
            dst.r = max(dst.r, (val - I(dst.x)).mag());
        };
        add(nodeG, g);
        add(nodeA, right ? -a : a);
        add(nodeB, right ? b : -b);
        add(nodeU, c * u);
        add(nodeDB, right ? corrected : -corrected);
        add(nodeDL, l + .5 * b * shift);
        seen = true;
      }
      if (y[4].lo() > 0)
        return seen;
      if (tube[0].mag() > 2 || tube[2].mag() > 6)
        return false;
      x = y;
    }
  } catch (Bad &) {
  }
  return false;
}
