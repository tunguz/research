// Included by one.cpp for the central flux orientation at negative sign.
using Vec = std::array<I, 5>;
namespace fixedK {
constexpr int C[5][5] = {{-1117, 358, -1567, 38, 1173},
                         {358, -2000, -760, -1201, 1001},
                         {-1567, -760, 897, -1238, 100},
                         {38, -1201, -1238, -2000, -2000},
                         {1173, 1001, 100, -2000, 1120}};
I bil(const Vec &a, const Vec &b) {
  I u(0);
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      u = u + C[i][j] * a[i] * b[j];
  return u;
}
bool positive(Vec a, Vec f, I l, I b) {
  Vec w;
  for (int i = 0; i < 5; i++)
    w[i] = a[i] + (2 * l / b) * f[i];
  Vec center, delta;
  for (int i = 0; i < 5; i++) {
    center[i] = w[i].x;
    delta[i] = I(0, w[i].r);
  }
  I m = bil(center, center) + bil(delta, delta);
  for (int i = 0; i < 5; i++) {
    I v(0);
    for (int j = 0; j < 5; j++)
      v = v + C[i][j] * center[j];
    m = m + 2 * v * delta[i];
  }
  return m.lo() > 0;
}
} // namespace fixedK
struct Negative : Test {
  int test(Axis ax) {
    try {
      auto [g, q, w] = ax;
      I tilt = s * (I(g.x) - g0) + t * (I(q.x) - q0);
      I mid = I(w.x) + tilt;
      w = w + s * (g - g0) + t * (q - q0);
      I P = (1 - q) * w, D = q * w;
      if (w.hi() <= 0 || w.lo() >= 48)
        return BOUND;
      I ang = 2 * g * q * (1 - q) * w * w;
      if (ang.lo() > high || ang.hi() < low || (8 * g * g * P).lo() > 1 ||
          (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
        return BOUND;

      if ((D - 2 * (1 - g) * (P - g)).hi() <= 0)
        return BOUND;
      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
      X x;
      bool chi = g0 < .125 && q0 > .70 && q0 < .875;
      dlg = I(0, .01);
      lg = 0;
      // Any two binary-rational constants here define a tangent at fixed K.
      I a((g0 - .2728) * .25), b((q0 - .3241) * .25);
      I tw = -.5 * w * ((1 - g) * a + (1 - 2 * q) * b);
      auto init = [&]<int n>() {
        if (chi)
          return initialDir<n>(ax, -g / 16, -3 * q * (1 - q) / 16,
                               (2 - 3 * q) * w / 16, mid);
        return initialDir<n>(ax, g * (1 - g) * a, q * (1 - q) * b, tw, mid);
      };
      try {
        x = init.template operator()<12>();
      } catch (Bad &) {
        x = init.template operator()<22>();
        if (chi)
          dlg = I(0, 2);
      }
      bool had_node = false, had_peak = false, had_final = false;
      I c(amp.x, amp.yr), dc(amp.v[3], amp.d);
      for (int k = 0; k < 200; k++) {
        steps++;
        I s[5], d[5];
        for (int j = 0; j < 5; j++) {
          s[j] = I(x[j].x, x[j].yr);
          double yd = x[j].d;
          for (int k = 4; k < 9; k++)
            yd += abs(x[j].v[k]) * p.s[k];
          d[j] = I(x[j].v[3], wide(yd));
        }
        auto [G, A, r, u, v] = s;
        auto [dg, da, dr, du, dv] = d;
        if (debug)
          printf("%d G %.4g +-%.2g A %.4g +-%.2g r %.4g +-%.2g u %.4g +-%.2g v "
                 "%.4g +-%.2g dv %.4g +-%.2g\n",
                 k, G.x, G.r, A.x, A.r, r.x, r.r, u.x, u.r, v.x, v.r, dv.x,
                 dv.r);
        if (G.lo() >= 1 || G.hi() <= 0)
          return ESCAPE;
        I H = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H.hi() <= 0)
          return ESCAPE;
        if ((2 * sq(G * H) - ang).lo() > 0) {
          I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H - S).lo() > 0 && (G * S + A * H).lo() > 0)
            return NODE;
        }
        if (had_node && v.lo() >= 0)
          return NODE;
        if (had_final && u.hi() <= 0)
          return NODE;
        if (v.hi() < 0)
          had_node = true;
        if (u.hi() < 0)
          had_peak = true;
        if ((had_node || had_peak) && u.lo() > 0)
          had_final = true;
        if (g0 < 4. / 128 && had_node && A.lo() > 0 && G.lo() > .996 &&
            r.lo() > 2.78 && r.hi() < 2.8284)
          return ESCAPE;
        if (had_final && v.lo() >= 0)
          return NODE;

        if (had_node && u.lo() > 0 && A.lo() > 0 && r.hi() < 0) {
          I b = -r, U = c * u, V = -c * v, br = .5 * b * b + 2 - 6 * G;
          if (br.hi() <= 0)
            return END;
          if (b.lo() >= 2.25 && (V - 3 * U).lo() > 0)
            return END;
          if (chi && b.lo() >= 2.25 && G.lo() > .60 && A.hi() < .24 &&
              U.hi() < .18 &&
              fixedK::positive(
                  {dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                  {A, U - b * A * .5, br, G * V - b * U, 1.5 * b * V - 10 * U},
                  dlg, b))
            return HIT;
        }
        if (r.hi() <= -3) {
          I val = -r * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.hi() <= 0 || v.lo() >= 0)
            return END;
        }
        if (r.hi() <= -4) {
          I b = -r, H(-3.5, .5);
          I val = b * v - H * u;
          if (val.lo() > 0 || val.hi() < 0 || u.hi() <= 0 || v.lo() >= 0)
            return END;
          // Compare at fixed b rather than fixed elapsed time.
          if ((b * A).mag() < 2 && (b * b * c * u).mag() < 3) {
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + c * u);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
                max(dg.mag(), max((b * da / 8).mag(),
                                  (b * b * (c * du + dc * u) / 20).mag()));
            I lhs = b * dv - H * du;
            if (debug)
              printf("tangent %.5g +-%g rhs %.5g\n", lhs.x, lhs.r,
                     12 * u.mag() * z);
            // The absolute version of the cap tangent test accepts either sign.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h =
            (chi ? .334 : .40) / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
