// Weighted passage near A+. See ends_passage.md.
template <class V> Vec<V> vcap(int face, V m, V t, V &Q, double k) {
  if (!(k > 0 && k <= 1))
    throw runtime_error("initial scale");
  auto [R, p, L, h, q] = capjet(face, m, t, true);
  Q = q;
  return {p, R, L / k, h};
}
template <class V>
Vec<V> vstep(Vec<V> y, double h, V &logq, double k, double out) {
  if (k == 0) {
    if (out != 0)
      throw runtime_error("outscale");
    return step(y, h, logq);
  }
  if (!(k > 0 && k <= 1 && out >= 0 && out <= 1 && h > 0 && h < 1))
    throw runtime_error("scale");
  Vec<V> a[N + 1];
  a[0] = y;
  logq = 0;
  for (int i = 0; i < N; i++) {
    V p = 0, r = 0, l = 0, b = 0;
    for (int j = 0; j <= i; j++) {
      auto &s = a[j];
      auto &v = a[i - j];
      V g = s[1] * v[0], z = (s[0] * v[0] + (s[0] + s[3]) * v[3]) / 3;
      p = p + g - z;
      r = r + g - z * .5 - s[1] * v[1];
      l = l + s[2] * v[3];
      b = b - s[1] * v[3];
    }
    V d = V(h) / (i + 1);
    logq = logq + d * (a[i][1] - (i == 0 ? .5 : 0));
    V L = k * a[i][2];
    a[i + 1] = {d * p, d * (r - .25 * L + (i == 0 ? .5 : 0)), d * l,
                d * (b - L + (i == 0 ? 1 : 0))};
    for (int j = 0; j < 4; j++)
      y[j] = y[j] + a[i + 1][j];
  }
  if (testing) {
    double c[N + 1], s = 0, f = 0, l = 0;
    for (int i = 0; i <= N; i++) {
      auto &z = a[i];
      c[i] = max({tnorm(z[0]), tnorm(z[1]), tnorm(z[2]), tnorm(z[3])});
      s += c[i];
    }
    for (int i = 0; i <= N; i++) {
      f += c[N - i];
      l += c[i] * f;
    }
    double d = h / (N + 1), e = tup(2 * d * (c[N] + 2.5 * l));
    if (!(d * (c[N] + 2.5 * l + e * (1 + 5 * s + 2.5 * e)) < .999 * e))
      throw runtime_error("passage tail");
    for (auto &v : y)
      tinflate(v, e);
    tinflate(logq, tup(d * (c[N] + e)));
  }
  y[2] = y[2] * k;
  if (out > 0) {
    y[2] = y[2] / out;
    return y;
  }
  V x = y[2] - 1;
  return {y[0], y[1] - .5 - y[0] / 3 + (x - 2 * y[3]) / 12, x,
          (y[3] + x / 4) / omega<V>()};
}
