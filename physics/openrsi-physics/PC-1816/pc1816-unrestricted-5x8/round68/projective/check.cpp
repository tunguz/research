// Two shared Bob bases. Include the earlier single-basis generator,
// compatibility, pricing, terminal test, and Alice initialization.
#include "colored.hpp"
using Code = array<unsigned, 5>;
using slot = array<int, 3>;
vector<slot> slotperm;
Code pair_code(Pattern A, Pattern B) {
  if (slotperm.empty()) {
    slot s = {0, 1, 2};
    do {
      slotperm.push_back(s);
    } while (next_permutation(s.begin(), s.end()));
  }
  // Sort responses under the independent slot permutations. Keep the order of
  // the two Bob inputs fixed.
  int v[6][2][15] = {};
  for (int h = 0; h < 6; h++)
    for (int k = 0; k < 3; k++) {
      int j = slotperm[h][k];
      for (auto z = A[j]; z; z &= z - 1)
        v[h][0][__builtin_ctz(z)] |= bit(k);
      for (auto z = B[j]; z; z &= z - 1)
        v[h][1][__builtin_ctz(z)] |= bit(k + 3);
    }
  Code best;
  best.fill(10000000);
  for (int h = 0; h < 6; h++)
    for (int j = 0; j < 6; j++) {
      Code x{};
      for (int t = 0; t < 15; t += 3) {
        int a = v[h][0][t] | v[j][1][t], b = v[h][0][t + 1] | v[j][1][t + 1],
            c = v[h][0][t + 2] | v[j][1][t + 2];
        if (a > b)
          swap(a, b);
        if (b > c)
          swap(b, c);
        if (a > b)
          swap(a, b);
        x[t / 3] = (a << 12) | (b << 6) | c;
      }
      sort(x.begin(), x.end());
      best = min(best, x);
    }
  return best;
}
struct Pair : Exact {
  using Exact::Exact;
  long long total = 0, tests = 0;

  void run_pair() {
    start();
    order(shared);
    set<Code> seen;
    vector<unsigned> edge, pres;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        if (i / 3 != j / 3 && (d.adjacent[i] & bit(j)))
          edge.push_back(bit(i) | bit(j));
    for (auto &c : shared)
      pres.push_back(sharedset(c.p));
    pool = shared;
    pool.insert(pool.end(), disjoint.begin(), disjoint.end());
    n = int(pool.size());
    if (n > 30000)
      throw runtime_error("candidate cap");
    len = (n + 63) / 64;
    incomp.resize(n);
    fill_n(freq, 243, 1);
    for (int k = 0; k < 243; k++)
      orderW.push_back(k);

    for (int i = 0; i < int(shared.size()); i++) {
      // Order by original word count. Six disjoint bases can
      // cover at most 150 additional words.
      auto &A = shared[i];
      Mask left = all - A.kill;
      for (int j = i + 1; j < int(shared.size()); j++) {
        auto &B = shared[j];
        if (A.count + B.count < 93)
          break;
        // The two anchors witness every recorded cross edge
        // and every shared ray. Apply the Round 67 condition.
        auto m = pres[i] | pres[j];
        if (pop(m) < 3)
          continue;
        bool ok = true;
        for (auto e : edge)
          if (!(e & m)) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        if (pop(m) == 3) {
          for (auto z = m; z; z &= z - 1)
            if (pop(d.adjacent[__builtin_ctz(z)] & m) == 2) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
        }
        if (!compat(A.p, B.p))
          continue;
        auto r = left - B.kill;
        if (r.size() > 150)
          continue;
        total++;
        if (!seen.insert(pair_code(A.p, B.p)).second)
          continue;
        branch = {i, j};
        if (!geo.test(d, pool, branch))
          continue;
        ++tests;
        // Both anchors are fixed. Require compatibility and then cover
        // the exact remaining words with disjoint candidates only.
        todo[6].clear();
        for (int k = int(shared.size()); k < n; k++)
          if (compat(A.p, pool[k].p) && compat(B.p, pool[k].p))
            todo[6].push_back(k);
        cover(r, 6);
        if (found || !witness.empty())
          throw runtime_error("surviving cover");
      }
    }
  }
};
int main() {
  auto D = family();
  if (D.size() != 7042)
    throw runtime_error("diagram family");
  vector<Mask> h(1 << 15);
  Exact ctrl(D[0], h);
  ctrl.start();
  ctrl.cabello();
  long long candidates = 0, seeds = 0, nodes = 0, checks = 0;
  int diagrams = 0, used = 0;
  for (int i = 1; i < int(D.size()); i++)
    if (D[i].n == 15) {
      Pair a(D[i], h);
      a.run_pair();
      ++diagrams;
      used += (a.tests > 0);
      candidates += a.total;
      seeds += a.tests;
      nodes += a.result.nodes;
      checks += a.rc;
      if (i % 100 == 0)
        cout << "through diagram " << i << ", pairs tested " << seeds << endl;
    }
  if (diagrams != 3003 || used != 522 || candidates != 610898 || seeds != 11018)
    throw runtime_error("prefix counts");
  cout << "PASS " << diagrams << " nonempty diagrams, " << used
       << " with candidate pairs, " << candidates << " pairs before symmetry, "
       << seeds << " after, " << nodes << " search nodes, " << checks
       << " terminal tests, no cover" << endl;
}
