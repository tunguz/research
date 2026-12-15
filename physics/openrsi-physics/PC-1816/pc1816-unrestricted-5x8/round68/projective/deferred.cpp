#include "colored.hpp"
struct Deferred : Exact {
  using Exact::Exact;

  using Set = __uint128_t;
  Set plain[243] = {}, friends[127] = {};
  vector<Candidate> low;
  long long leaves = 0;
  int pop2(Set x) {
    return __builtin_popcountll(U(x)) + __builtin_popcountll(U(x >> 64));
  }
  int fb(Set x) {
    return U(x) ? __builtin_ctzll(U(x)) : 64 + __builtin_ctzll(U(x >> 64));
  }
  bool compatible_low(int i) {
    for (int u : branch)
      if (!compat(pool[u].p, low[i].p))
        return false;
    return true;
  }
  void rec(Mask w, Set available, const vector<int> *needed = nullptr) {
    ++result.nodes;
    int k = branch.size();
    if (k + (needed ? 1 : 0) > 8)
      return;
    if (!w.size()) {
      if (!needed) {
        leaves++;
        if (geo.test(d, pool, branch))
          found++;
      } else
        for (int l : *needed)
          if (compatible_low(l)) {
            ++leaves;
            pool[n] = low[l];
            if (geo.test(d, pool, branch, n))
              ++found;
          }
      return;
    }
    if (k == 8)
      return;
    // Choose an uncovered word with fewest possible blockers
    // among bases containing at least two Alice rays.
    int t = -1, best = 128;
    for (int b = 0; b < 4; b++)
      for (auto m = w.a[b]; m; m &= m - 1) {
        int j = 64 * b + __builtin_ctzll(m);
        int degree = pop2(plain[j] & available);
        if (degree < best) {
          best = degree;
          t = j;
          if (!best)
            goto choose;
        }
      }
  choose:
    // Try the first such blocker, removing it before the next trial.
    for (auto p = available & plain[t]; p; p &= p - 1) {
      int i = fb(p);
      branch.push_back(i);
      rec(w - pool[i].kill, available & friends[i], needed);
      branch.pop_back();
      available ^= Set(1) << i;
    }
    if (k == 7) {
      for (int j = 0; j < int(low.size()); j++)
        if (!(w - low[j].kill).size() &&
            (!needed ||
             find(needed->begin(), needed->end(), j) != needed->end()) &&
            compatible_low(j)) {
          ++leaves;
          pool[n] = low[j];
          if (geo.test(d, pool, branch, n))
            ++found;
        }
      return;
    }
    // No such blocker in the completion. Defer the choice of the
    // one remaining type of basis and retain all possible witnesses.
    vector<int> work;
    auto take = [&](int j) {
      if ((low[j].kill.a[t >> 6] >> (t % 64)) & 1)
        if (compatible_low(j))
          work.push_back(j);
    };
    if (needed) {
      for (int j : *needed)
        take(j);
    } else
      for (int j = 0; j < int(low.size()); j++)
        take(j);
    if (work.empty())
      return;
    w.a[t >> 6] ^= U(1) << (t % 64);
    rec(w, available, &work);
  }
  void run_deferred() {
    if (!geo.test(d, pool, branch))
      return;
    start();
    low = std::move(disjoint);
    for (auto &c : shared) {
      if (pop(sharedset(c.p)) >= 2)
        pool.push_back(c);
      else
        low.push_back(c);
    }
    order(pool);
    n = int(pool.size());
    if (n > 127)
      throw runtime_error("candidate cap");
    vector<int> live;
    for (int i = 0; i < n; i++)
      if (geo.test(d, pool, branch, i))
        live.push_back(i);
    if (live.size() < 7)
      return;
    Set avail = 0;
    for (int i : live) {
      avail |= Set(1) << i;
      for (int b = 0; b < 4; b++)
        for (U m = pool[i].kill.a[b]; m; m &= m - 1)
          plain[b * 64 + __builtin_ctzll(m)] |= Set(1) << i;
      for (int j : live)
        if (i != j && compat(pool[i].p, pool[j].p))
          friends[i] |= Set(1) << j;
    }
    pool.push_back({}); // scratch entry for a final low candidate
    rec(all, avail);
    if (found)
      throw runtime_error("surviving cover");
  }
};
int main() {
  auto D = family();
  if (D.size() != 7042)
    throw runtime_error("family");
  vector<Mask> h(1 << 15);
  long long nodes = 0, terminals = 0;
  int diagrams = 0, live = 0;
  for (int i = 1; i < int(D.size()); i++)
    if (D[i].n == 15) {
      Deferred s(D[i], h);
      s.run_deferred();
      ++diagrams;
      live += s.result.nodes > 0;
      nodes += s.result.nodes;
      terminals += s.leaves;
    }
  if (diagrams != 3003 || live != 2915)
    throw runtime_error("diagram count");
  cout << "PASS " << diagrams << " diagrams, " << live << " searched, " << nodes
       << " nodes, " << terminals << " terminal geometry tests, no cover"
       << endl;
}
