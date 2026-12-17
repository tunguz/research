// Taylor enclosure over the complex unit bidisk
struct Poly {
  static constexpr int b = 6;
  static constexpr int at(int i, int j) { return i * (b + 1) + j; }
  double a[(b + 1) * (b + 1)]{}, e = 0;
  Poly(double d = 0) { a[at(0, 0)] = d; }
  double span(int n = 0) const {
    double s = e;
    for (int i = 0; i <= b; i++)
      for (int j = max(0, n - i); j <= b - i; j++)
        s += abs(a[at(i, j)]);
    return s;
  }
  friend Poly operator+(Poly x, const Poly &y) {
    for (int i = 0; i <= b; i++)
      for (int j = 0; j <= b - i; j++)
        x.a[at(i, j)] += y.a[at(i, j)];
    if (testing)
#ifdef PC3461_FOUR
      x.e = tup(x.e + y.e + 1.12e-16 * x.span());
#else
      x.e = tup(x.e + y.e + 0x1p-51 * x.span());
#endif
    return x;
  }
  Poly operator-() const {
    Poly x = *this;
    for (auto &u : x.a)
      u = -u;
    return x;
  }
  friend Poly operator-(const Poly &x, const Poly &y) { return x + (-y); }
  friend Poly operator*(const Poly &x, const Poly &y) {
    Poly p;
    double re = 0;
    for (int i = 0; i <= b; i++)
      for (int j = 0; j <= b - i; j++) {
        for (int k = 0; k <= b - i - j; k++)
          for (int h = 0; h <= b - i - j - k; h++)
            p.a[at(i + k, j + h)] += x.a[at(i, j)] * y.a[at(k, h)];
        if (testing)
          re += abs(x.a[at(i, j)]) * y.span(b + 1 - i - j);
      }
#ifdef PC3461_FOUR
    if (testing) {
      // Only one product contributes to the constant coefficient.
      double roundoff = 1.12e-16 * abs(x.a[0] * y.a[0]) +
                        4e-15 * (x.span(1) * y.span() + abs(x.a[0]) * y.span(1));
      p.e = tup(re + x.e * y.span() + roundoff);
    }
#else
    if (testing)
      p.e = tup(re + (x.e + 0x1p-45 * x.span()) * y.span());
#endif
    return p;
  }
  friend Poly inv(const Poly &x) {
    Poly z(1 / x.a[at(0, 0)]);
    for (int i = 0; i < 4; i++)
      z = z * (2 - x * z);
    double lo = abs(x.a[at(0, 0)]) - tup(x.span(1));
    if (!(lo > 0))
      throw runtime_error("inv");
    z.e = 0;
    z.e = tup((1 - x * z).span() / lo);
    return z;
  }
  friend Poly operator/(const Poly &x, const Poly &y) { return x * inv(y); }
  friend Poly tsqrt(const Poly &x) {
    Poly z(sqrt(x.a[at(0, 0)]));
    for (int i = 0; i < 4; i++)
      z = .5 * (z + x / z);
    z.e = 0;
    double lo = z.a[at(0, 0)] - tup(z.span(1));
    if (!(lo > 0 && x.a[at(0, 0)] > tup(x.span(1))))
      throw runtime_error("sqrt");
    z.e = tup((x - z * z).span() / lo);
    return z;
  }
  friend double tnorm(const Poly &x) { return tup(x.span()); }
  friend void tinflate(Poly &x, double d) {
    if (testing)
      x.e = tup(x.e + d);
  }
};
using D = Poly;
