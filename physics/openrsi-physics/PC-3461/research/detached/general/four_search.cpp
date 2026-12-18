// Divided-mode variant of hessian_census.cpp retaining the scale and volume.
// Exploratory binary64 continuation only. See four_search.md.
#include "hessian_census.cpp"

namespace Survey {
using HC::Jet;
using HC::State;
template <int N> State cap_data(double g, double p, double k, double r) {
  Jet G[N + 1] = {{g, g}}, A[N + 1] = {Jet(p, 0, p) - 2 * G[0] * (1 - G[0])};
  Jet amp = Jet(k, 0, 0, k) / (2 * G[0] * Jet(p, 0, p)) -
            2 * (1 - G[0]) * (Jet(p, 0, p) - G[0]),
      U[N + 1] = {1};
  Jet V[N + 1] = {U[0] * (-10. / 3)}, R[N + 1] = {1}, X[N + 1] = {0},
            C[N + 1] = {6 * G[0] - 2};
  for (int i = 0; i < N; i++) {
    Jet jg = A[i], ja = amp * U[i], ju = 0, jv = 0, jr = 0, jx = R[i];
    for (int j = 0; j <= i; j++) {
      auto c = C[i - j];
      jg = jg + (2 * j) * c * G[j];
      ja = ja + (2 * j + 1) * c * A[j];
      ju = ju + (2 * j + 2) * c * U[j] + G[i - j] * V[j];
      jv = jv + (2 * j + 3) * c * V[j];
      jr = jr + (2 * j + 1) * c * R[j];
      jx = jx + (2 * j) * c * X[j];
    }
    double z = 1. / (i + 1);
    G[i + 1] = jg * z;
    A[i + 1] = ja * z;
    C[i + 1] = 6 * G[i + 1];
    U[i + 1] = ju * z;
    V[i + 1] = (jv - 10 * U[i + 1]) * (1. / (i + 4));
    R[i + 1] = jr * z;
    X[i + 1] = jx * z;
  }
  auto eval = [&](Jet *y) {
    Jet f = y[N];
    for (int i = N; i-- > 0;)
      f = y[i] + f * (1. / (r * r));
    return f;
  };
  return {eval(G),
          eval(A) * (1 / r),
          r,
          eval(U) * (1 / (r * r)),
          eval(V) * (-1 / (r * r * r)),
          eval(R) * (1 / r),
          eval(X)};
}
template <int N> int half(State &s, Jet amp, double time) {
  State w[N + 1];
  int nodes = 0;
  for (int step = 0; time > 0; step++) {
    if (step > 2000 || abs(s[0].a) > 8 || !isfinite(s[2].a))
      return -1;
    double h = min(time, 0.245 / (1 + .65 * abs(s[2].a) + .5 * abs(s[1].a) +
                                  .4 * abs(s[0].a)));
    w[0] = s;
    for (int i = 0; i < N; i++) {
      Jet ra = 0, rr = 0, ru = 0, gv = 0, rv = 0, rq = 0;
      for (int j = 0; j <= i; j++) {
        auto &x = w[j], &y = w[i - j];
        ra = ra + x[2] * y[1];
        rr = rr + x[2] * y[2];
        ru = ru + x[2] * y[3];
        gv = gv + x[0] * y[4];
        rv = rv + x[2] * y[4];
        rq = rq + x[2] * y[5];
      }
      auto &x = w[i];
      double b = 1. / (i + 1);
      w[i + 1] = {x[1] * b,
                  (.5 * ra + amp * x[3]) * b,
                  (6 * x[0] - (i ? 0 : 2) - .5 * rr) * b,
                  (ru - gv) * b,
                  (10 * x[3] - 1.5 * rv) * b,
                  .5 * rq * b,
                  x[5] * b};
    }
    auto prev = s[4].a;
    s = w[N];
    for (int i = N; i-- > 0;)
      for (int j = 0; j < 7; j++)
        s[j] = w[i][j] + h * s[j];
    nodes += (prev > 0) != (s[4].a > 0);
    time -= h;
  }
  return nodes;
}
void fill(State s, Jet amp, double *z) {
  auto [g, a, r, u, v, q, x] = s;
  double der[7] = {a.a,
                   (.5 * r * a + amp * u).a,
                   (6 * g - 2 - .5 * r * r).a,
                   (r * u - g * v).a,
                   (10 * u - 1.5 * r * v).a,
                   .5 * r.a * q.a,
                   q.a};
  for (int j = 0; j < 7; j++) {
    *z++ = s[j].a;
    *z++ = s[j].dg;
    *z++ = s[j].dp;
    *z++ = s[j].dt;
    *z++ = der[j] * .5;
  }
}
extern "C" int divided(const double *x, double *z) {
  double g = exp(x[0]), p = exp(x[1]), gr = exp(x[2]), pr = exp(x[3]),
         k = exp(x[4]);
  if (!(x[5] > 0 && x[5] < 120 && g < 1.1 && gr < 1.1 && k < .047))
    return -1;
  State l = cap_data<18>(g, p, k, 16), r = cap_data<18>(gr, pr, k, 10);
  auto amp = [](Jet g, Jet p, Jet k) {
    return k / (2 * g * p) - 2 * (1 - g) * (p - g);
  };
  Jet al = amp({g, g}, {p, 0, p}, {k, 0, 0, k}),
      ar = amp({gr, gr}, {pr, 0, pr}, {k, 0, 0, k});
  int nl = half<20>(l, al, .5 * x[5]), nr = half<20>(r, ar, .5 * x[5]);
  if (nl < 0 || nr < 0)
    return -1;
  fill(l, al, z);
  fill(r, ar, z + 35);
  return nl + nr;
}
} // namespace Survey
