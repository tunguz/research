// Extend the four vertex intervals with rescaled L.
#define PC3461_VERTEX
#include "tilt_offset.cpp"
double seed(int face, double t) {
  double lo = 0, hi = face == 0 ? 1.1 : face == 1 ? 4. : 3.;
  for (int j = 0; j < 50; j++) {
    double m = (lo + hi) / 2, q = 0;
    auto y = vcap(face, m, t, q, 1);
    bool high = false;
    for (double s = 0; s < 32;) {
      auto [p, r, l, h] = y;
      double g = (4 - l + 4 * r * p - 2 * (p * p + p * h + h * h) / 3) / 6;
      if (r < -.75 || p < 0 || g < 0)
        break;
      if (g > 1 || 8 * g * g * g * l > 1) {
        high = true;
        break;
      }
      double dh = .35 / (1 + 1.5 * max({abs(r), abs(l), abs(h), abs(p)}));
      y = vstep(y, dh, q, 1, 1);
      s += dh;
    }
    if (high)
      hi = m;
    else
      lo = m;
  }
  return (lo + hi) / 2;
}
void make_mesh(Cert &c) {
  double t = c.t.a[0], q = 0;
  auto y = vcap(c.face, c.m.a[0], t, q, 1);
  auto scale = [](double l) {
    return min(1., exp2(ceil(log2(max(1e-100, abs(l) * 2.)))));
  };
  double k = scale(y[2]);
  double a = -log(t) + 5;
  for (double s = 0; s < a + 85;) {
    Block b;
    b.scale = k;
    double peak = 0;
    for (int j = 0; j < 4; j++) {
      double f = (j == 2 && k > 0 ? y[j] / k : y[j]);
      b.z[j] = f;
      peak = max(peak, abs(f));
    }
    if (c.a.size() > 800 || peak > 20)
      throw runtime_error("seed");
    b.h = (k ? .57 : .5) / (1 + 2.5 * peak);
    s += b.h;
    if (k) {
      if (s < a) {
        y = vstep(y, b.h, q, 1, 1);
        k = scale(y[2]);
      } else {
        y = vstep(y, b.h, q, 1, 0);
        k = 0;
      }
    } else if (s < a + 8)
      y = step(y, b.h, q);
    else
      y = {};
    b.outscale = k;
    c.a.push_back(b);
  }
  c.a.push_back(Block());
}
int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0);
  int f;
  double t, r;
  while (cin >> f >> t >> r) {
    try {
      if (!(f >= 0 && f <= 3 && r > 0 && t > r && t <= .016))
        throw runtime_error("input");
      testing = false;
      Cert p;
      p.face = f;
      p.t = t;
      p.t.a[1] = r;
      p.m = seed(f, t);
      make_mesh(p);
      for (int j = 0; j < 5; j++)
        p.improve();
      for (auto &b : p.a) {
        double d = 0;
        for (auto v : b.z)
          d = max(d, v.span());
        b.room = max(1e-12, d) * 4e-6;
      }
      testing = true;
      p.eval();
      if (p.a.back().scale != 0 || p.a.back().outscale != 0)
        throw runtime_error("terminal");
      for (int i = 0; i < int(p.a.size()) - 1; i++) {
        auto &b = p.a[i];
        if (!(b.alpha > 1e-5 && b.alpha < 1e5 && b.h > 0 && b.h < 1 &&
              b.outscale == p.a[i + 1].scale))
          throw runtime_error("mesh");
      }
      cout << p.check() << "\n";
    } catch (exception &e) {
      cout << "fail " << e.what() << "\n";
    }
  }
}
