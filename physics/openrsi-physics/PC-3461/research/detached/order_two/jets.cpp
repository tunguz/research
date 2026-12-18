// Additional independent rectangular exclusions at order two.  See positive.md.
#define PC3461_UPPER_LIBRARY
#define PC3461_UPPER_PHASE
#include "upper.cpp"
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 8);
  int g0 = atoi(argv[1]), g1 = atoi(argv[2]), q0 = atoi(argv[3]),
      q1 = atoi(argv[4]), w0 = atoi(argv[5]), w1 = atoi(argv[6]),
      jobs = atoi(argv[7]);
  assert(0 <= g0 && g0 < g1 && g1 <= 64 && 0 <= q0 && q0 < q1 && q1 <= 86 &&
         0 <= w0 && w0 < w1 && w1 <= 192 && 1 <= jobs && jobs <= 32);
  one::low = 0;
  one::high = 1. / 64;
  std::vector<one::Stats> stats(jobs);
  std::atomic_int index{0};
  int n = (g1 - g0) * (q1 - q0) * (w1 - w0);
  std::vector<std::thread> pool;
  for (int t = 0; t < jobs; t++)
    pool.emplace_back([&, t] {
      checkEnvironment();
      auto &T = stats[t];
      T.s = T.t = 0;
      for (;;) {
        int x = index++;
        if (x >= n)
          break;
        int k = w0 + x % (w1 - w0);
        x /= (w1 - w0);
        int j = q0 + x % (q1 - q0), i = g0 + x / (q1 - q0);
        T.g0 = (i + .5) / 128;
        T.q0 = (j + .5) / 128;
        T.cover(
            {I(T.g0, 1. / 256), I(T.q0, 1. / 256), I((k + .5) / 64, 1. / 128)});
      }
    });
  for (auto &thread : pool)
    thread.join();
  long c[6]{}, steps = 0;
  int depth = 0;
  for (auto &S : stats) {
    steps += S.steps;
    depth = std::max(depth, S.depth);
    for (int j = 0; j < 6; j++)
      c[j] += S.count[j];
  }
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == n + c[0]);
  printf("%d %d %d %d %d %d %d %ld %ld %ld %ld %ld %ld %d %ld\n", g0, g1, q0,
         q1, w0, w1, n, c[0], c[1], c[2], c[3], c[4], c[5], depth, steps);
}
