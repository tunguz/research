// PC-3461. C-C matches on the opposite side of the affine direction.
// Domain and proof in CC_SECOND_EDGE.md. See CONNECTED_SHOTS.md first.
#define main cc_other_faces
#include "verify_simple_rays.cpp"
#undef main

namespace second_edge {
using finite_caps::Check;
using finite_caps::startJet;
struct Certificate {
  long steps = 0, visited = 0, boxes = 0, tangent = 0, vertex = 0;
  bool cover(Jet j, int depth = 0) {
    if (++visited > 2000000 || depth > 86)
      return false;
    // Pair 5 has p = r theta, D = r. The product is monotone in both inputs.
    I r(max(0., j.r.lo())), t(max(0., j.t.lo()));
    if ((3*r*t/16+r/48).lo() > 1.)
      return true;
    if (j.r.r < .21 * (1 + j.r.x) && j.t.r < .55 * (j.t.x + .02)) {
      Check test;
      test.maxsteps = 1300;
      try {
        if (startJet(test, j)) {
          ++boxes;
          steps += test.n;
          tangent += test.counts[finite_caps::HIT];
          vertex += test.counts[7];
          return true;
        }
      } catch (Bad &) {
        // Failed enclosures require both exact dyadic subboxes.
      }
      steps += test.n;
    }
    // A split heuristic only. The equalities below check the exact covering.
    double scale = .125 / max(j.t.x, .0001220703125);
    bool radial = j.r.r > scale * j.t.r;
    auto a = j, b = j;
    I &u = radial ? a.r : a.t, &v = radial ? b.r : b.t;
    double h = u.r / 2, c = u.x;
    if (h < 0x1p-48)
      return false;
    assert(c >= 2*h && (c + h) - c == h && c - (c - h) == h);
    u = I(c-h,h);
    v = I(c+h,h);
    return cover(a, depth+1) && cover(b, depth+1);
  }
};

struct Sector {
  Jet j;
  Certificate cert{};
  bool ok = false;
};
int run(int argc, char **argv) {
  int part = argc > 1 ? std::atoi(argv[1]) : 0;
  int workers = argc > 2 ? std::atoi(argv[2]) : 5;
  if (part < 0 || part > 3 || workers < 1 || workers > 32 || argc > 3)
    return 2;
  checkEnvironment();
  double low[] = {0., 1./256, 1./8, 3./16, 1./4};
  double x = low[part+1];
  std::vector<Sector> sectors;
  while (x > low[part]) {
    double next = x <= 0x1p-20 ? 0 : max(low[part], x/2);
    int pieces = x >= .25 ? 64 : x >= 1./128 ? 32 : 8;
    double d = (x-next)/(2*pieces);
    for(int i=0; i<pieces; ++i) {
      I t(x-d,d);
      assert(t.x+t.r == x);
      x = t.x-t.r;
      sectors.push_back({Jet{5,I(32,32),t}});
    }
    assert(x == next);
  }
  assert(x == low[part]);
  if (part == 0)
    std::reverse(sectors.begin(),sectors.end());
  std::atomic_size_t current{0}, done{0};
  std::vector<std::thread> pool;
  for (int n = 0; n < workers; ++n)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        auto k = current++;
        if (k >= sectors.size())
          return;
        auto &s = sectors[k];
        s.ok = s.cert.cover(s.j);
        std::fprintf(stderr, "%zu/%zu task %zu at %.10g +/- %.10g %s boxes %ld steps %ld\n",
                     ++done, sectors.size(), k, s.j.t.x, s.j.t.r, s.ok ? "pass" : "FAIL",
                     s.cert.visited, s.cert.steps);
      }
    });
  for(auto &t : pool)
    t.join();
  Certificate sum;
  for (auto &s : sectors) {
    if (!s.ok)
      return 1;
    sum.visited += s.cert.visited;
    sum.boxes += s.cert.boxes;
    sum.steps += s.cert.steps;
    sum.tangent += s.cert.tangent;
    sum.vertex += s.cert.vertex;
  }
  std::printf("PASS part %d on [%.10g,%.10g] with %zu sectors, %ld boxes visited, %ld propagated, "
              "%ld direct hits, %ld vertex entries, %ld steps.\n", part, low[part], low[part+1],
              sectors.size(), sum.visited, sum.boxes, sum.tangent, sum.vertex, sum.steps);
  return 0;
}
} // namespace second_edge

int main(int argc,char **argv) { return second_edge::run(argc,argv); }
