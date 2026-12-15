// Four Bob measurements that are exact copies of four Alice bases.
#include "colored.hpp"
struct Copies : Exact {
  using Exact::Exact;
  long long tests = 0;
  void run_copies() {
    start();
    order(shared);
    vector<unsigned> edge, pres;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        if (i / 3 != j / 3 && (d.adjacent[i] & bit(j)))
          edge.push_back(bit(i) | bit(j));
    for (auto &c : shared) {
      unsigned m = 0;
      for (auto a : c.p)
        for (int i = 0; i < 15; i++)
          if (d.adjacent[i] == a)
            m |= bit(i);
      pres.push_back(m);
    }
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

    vector<int> full(5, -1);
    for (int j = 0; j < int(shared.size()); j++)
      if (pop(pres[j]) == 3)
        for (int z = 0; z < 5; z++)
          if (pres[j] == d.mask[z])
            full[z] = j;
    for (int a = 1; a < 32; a++)
      if (pop(a) == 4) {
        unsigned m = 0;
        bool ok = true;
        Mask w = all;
        branch.clear();
        for (int z = 0; z < 5; z++)
          if (a & bit(z)) {
            m |= d.mask[z];
            int j = full[z];
            if (j < 0) {
              ok = false;
              break;
            }
            w = w - shared[j].kill;
            branch.push_back(j);
          }
        if (!ok)
          continue;
        // A word blocked only by one copy must use a cross
        // edge to the fifth input. No additional Bob basis
        // may contain either endpoint of that edge.
        unsigned forbid = 0;
        for (int z = 0; z < 5; z++)
          if (a & bit(z)) {
            bool cut = false;
            for (auto e : edge)
              if ((e & d.mask[z]) && (e & ~m)) {
                cut = true;
                forbid |= e;
              }
            if (!cut)
              ok = false;
          }
        if (!ok)
          continue;
        ++tests;
        auto &v = todo[4];
        v.clear();
        for (int j = 0; j < n; j++)
          if ((pool[j].kill & w).size()) {
            if (j < int(pres.size()) && (pres[j] & forbid))
              continue;
            bool co = true;
            for (int i : branch)
              if (!compat(pool[i].p, pool[j].p)) {
                co = false;
                break;
              }
            if (co)
              v.push_back(j);
          }
        if (!w.size())
          throw runtime_error("unexpected four-input cover");
        cover(w, 4);
        if (found)
          throw runtime_error("surviving cover");
      }
  }
};
int main() {
  auto D = family();
  if (D.size() != 7042)
    throw runtime_error("family");
  vector<Mask> h(1 << 15);
  long long diagrams = 0, trials = 0, nodes = 0, checks = 0;
  for (int i = 1; i < int(D.size()); i++)
    if (D[i].n == 15) {
      Copies a(D[i], h);
      a.run_copies();
      ++diagrams;
      trials += a.tests;
      nodes += a.result.nodes;
      checks += a.rc;
    }
  if (diagrams != 3003 || trials != 5842)
    throw runtime_error("copy count");
  cout << "PASS " << diagrams << " diagrams, " << trials
       << " sets of four copies, " << nodes << " nodes, " << checks
       << " terminal tests, no cover" << endl;
}
