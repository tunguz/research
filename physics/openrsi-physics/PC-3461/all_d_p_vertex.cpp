// Additional A+ test for the P_0=0 face. See ALL_D_P.md.
#define PC3461_FACE_LIBRARY
#include "verify_tail_faces.cpp"

namespace {
constexpr double vm = 1. / 4096, um = 1. / 128;
// Quadratic remainder in eigen-coordinates. The linear and constant terms
// have been removed before evaluation.
VI quadratic(VI y) {
  const auto [R, p, L, H] = y;
  I Z = (sq(p) + p * H + sq(H)) / 3;
  VI eq{-sq(R) + R * p - Z / 2, R * p - Z, L * H, -R * H};
  auto m = inverseA();
  VI f{};
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j)
      f[i] = f[i] + m[i][j] * eq[j];
  return f;
}
void local() {
  // Bounds on the quadratic terms and their directional derivatives.
  auto a = eigenA();
  V radius{au, vm, vm, al};
  V cap{1., .25, .25, 1.};
  VI size{}, change{};
  for (int j = 0; j < 4; ++j) {
    for (int k = j; k < 4; ++k) {
      VI co = quadratic(a[j]);
      if (k != j) {
        VI x;
        for (int i = 0; i < 4; ++i)
          x[i] = a[j][i] + a[k][i];
        auto sum = quadratic(x), v = quadratic(a[k]);
        for (int i = 0; i < 4; ++i)
          co[i] = sum[i] - co[i] - v[i];
      }
      for (int i = 0; i < 4; ++i) {
        I mag = co[i].mag();
        size[i] = size[i] + mag * radius[j] * radius[k];
        change[i] =
            change[i] + mag * (I(cap[j]) * radius[k] + I(cap[k]) * radius[j]);
      }
    }
  }
  I nu = (root(I(5.)) - 1.) / 2.;
  I H = 1., dH = 0;
  for (int i = 0; i < 4; ++i) {
    H = H + a[i][3] * I(0., radius[i]);
    dH = dH + a[i][3] * I(0., cap[i]);
  }
  assert(size[1].hi() < ((1 + nu) * vm).lo() && size[2].hi() < vm);
  assert((H - al * dH.mag()).lo() > .97);
  assert((nu + change[0]).hi() < .97);
  assert(change[1].hi() < .25 && change[2].hi() < .25);
  // Apply the flow shift to a variation with delta(log L)=1.
  I minU = (nu * um - size[0]) / H - al;
  I maxV = ((1 + nu) * vm + size[1]) / H + al / 4;
  I maxW = (I(vm) + size[2]) / H + al / 4;
  assert(minU.lo() > .004);
  assert(maxV.hi() < minU.lo() / 4 && maxW.hi() < minU.lo() / 4);
  std::printf(
      "PASS angular cone. Shifted |du| lower %.9g, |dv|,|dw| upper %.9g %.9g\n",
      minU.lo(), maxV.hi(), maxW.hi());
}
Box shifted(I d) {
  MI a = eigenA();
  End v{};
  Box u{};
  u.vertex = true;
  u.r = {d.r, vm, vm, 0.};
  u.s = {1., .25, .25, 0.};
  v.rel = -1.;
  for (int i = 0; i < 4; i++) {
    I c = double(i != 2) + a[0][i] * d.x + a[3][i] * al;
    v.c[i] = c.x;
    double e = c.r, w = 0;
    for (int j = 0; j < 4; j++) {
      v.b[j][i] = a[j][i].x;
      e += a[j][i].r * u.r[j];
      w += a[j][i].r * u.s[j];
    }
    v.e[i] = up(e);
    v.d[i] = up(w);
  }
  return enclose(u, v);
}
} // namespace
int main() {
  checkEnvironment();
  local();
  if (!edges())
    return 1;
  std::puts("PASS original A+ exit sections");
  // The old lower-u exit is contained in the existing larger block.
  // Here we verify the new L exit in 32 equal intervals of u.
  for (int j = 0; j < 32; j++) {
    I d(-au + (2 * j + 1) * au / 32, au / 32);
    Driver z;
    z.weak = d.x - d.r >= -um;
    z.allowA = false;
    z.maxrad = .012;
    z.budget = 100000;
    if (!z.run(shifted(d)) || z.nD || z.nA || (z.weak && z.ne))
      return 1;
  }
  std::puts("PASS 20 exclusion and 12 shifted tangent intervals");
}
