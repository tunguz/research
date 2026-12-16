// Shared left-to-right quadratic test for the two order-two orientations.
// Include inside namespace one after the extended matrix and Vec are defined.
#pragma once
using namespace limitextended;
I calc(Vec a, Vec f, I l, I b, I V) {
  // V is minus the global physical mode. Its positive part belongs to
  // the interval V if V.x > -V.r. Otherwise the C1 contribution is zero.
  Vec z, d;
  for (int j = 0; j < 5; j++) {
    // The left variation is already in the global orientation.
    // Shift from elapsed time to fixed Q.
    I w = a[j] + 2 * l * f[j] / b;
    z[j] = w.x;
    d[j] = I(0, w.r);
  }
  I result(0);
  for (int m = 0; m <= 2; m++) {
    if (m == 1 && V.x <= -V.r)
      continue;
    auto &c = (m == 2 ? C2 : m ? C1 : C0);
    I x(0);
    for (int i = 0; i < 5; i++) {
      I u(0), v(0);
      for (int j = 0; j < 5; j++) {
        u = u + c[i][j] * z[j];
        v = v + c[i][j] * d[j];
      }
      x = x + u * (z[i] + 2 * d[i]) + v * d[i];
    }
    result = result + (m == 2 ? (I(10) / b - I(19) / 5) * x : (m ? V * x : x));
  }
  return result;
}
