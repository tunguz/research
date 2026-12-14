// PC-3461. C-C matches on 0 < lambda_L <= 1/4.
// See CONNECTED_SHOTS.md. Reuse the verifier, including both exit faces,
// without altering the entry point for the earlier A-C and B-C tasks.
#define main pc3461_verify_simple_rays
#include "verify_simple_rays.cpp"
#undef main

int main(int argc, char **argv) {
  using finite_caps::Job;
  checkEnvironment();
  int threads = argc > 1 ? std::atoi(argv[1]) : 8;
  if (threads < 1 || threads > 32 || argc > 2)
    return 2;

  // Pair 4 has g = 0, P_0 = r, D_0 = r theta. The a priori bound
  // 3 P_0/16 + D_0/48 <= 1 allows the entire radial interval [0,8].
  std::vector<Job> jobs;
  double x = .5;
  int index = 0;
  for (int depth = 2; depth <= 19; depth++) {
    double next = depth == 19 ? 0 : x * .5;
    int pieces = depth == 2 ? 128 : depth <= 5 ? 16 : 4;
    double d = (x - next) / (2 * pieces);
    for (int k = 0; k < pieces; k++) {
      I t(x - d, d);
      assert(t.x + t.r == x);
      x = t.x - t.r;
      Job z{Job::FIELD, index++};
      z.j = Jet{4, I(4, 4), t};
      jobs.push_back(z);
    }
    assert(x == next);
  }
  assert(x == 0 && index == 232);

  // Recheck the common gates and A_+ exits in this same binary.
  for (int j = 0; j < 6; j++)
    jobs.push_back({Job::GATE, j});
  for (int j = -65; j <= 63; j++)
    jobs.push_back({Job::EDGE, j});
  assert(jobs.size() == 367);

  // Expensive sectors near theta = 0 start early.
  std::reverse(jobs.begin(), jobs.end());
  std::atomic_size_t current{0}, done{0};
  std::vector<std::thread> pool;
  for (int j = 0; j < threads; j++)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        auto i = current++;
        if (i >= jobs.size())
          return;
        jobs[i].run();
        auto completed = ++done;
        if (completed % 20 == 0)
          std::fprintf(stderr, "%zu of %zu tasks complete\n", completed, jobs.size());
      }
    });
  for (auto &thread : pool)
    thread.join();

  long gates = 0, exits = 0, boxes = 0, propagated = 0, hits = 0, visits = 0, steps = 0;
  for (auto &job : jobs) {
    if (!job.ok)
      return 1;
    if (job.kind == Job::GATE) {
      gates += job.gate.count;
      steps += job.gate.nt;
    } else if (job.kind == Job::EDGE) {
      exits += job.edge.m;
      steps += job.edge.steps;
      assert(job.edge.cts[7] == 0);
    } else {
      boxes += job.fields.ar;
      propagated += job.fields.m;
      hits += job.fields.reason[finite_caps::HIT];
      visits += job.fields.reason[7];
      steps += job.fields.n;
    }
  }
  std::printf("PASS %zu tasks, %ld gate boxes, %ld exit boxes.\n", jobs.size(), gates, exits);
  std::printf("PASS pair 4, %d sectors, %ld boxes visited, %ld propagated, %ld direct hits.\n",
              index, boxes, propagated, hits);
  std::printf("PASS %ld vertex entrances, %ld trial steps.\n", visits, steps);
  return 0;
}
