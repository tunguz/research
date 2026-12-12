// Exact word cover for two projective five-input parties at maximal
// entanglement. See PROOF.md. No floating point or solver dependencies.
#include "graphs.hpp"
#include <atomic>
#include <string>
#include <thread>
using namespace five;

// The low 243 bits encode the Alice words in base-three order.
struct Mask {
  unsigned long long a[4] = {};
  int size() const {
    int s = 0;
    for (auto x : a)
      s += __builtin_popcountll(x);
    return s;
  }
  Mask operator&(Mask t) const {
    for (int i = 0; i < 4; i++)
      t.a[i] &= a[i];
    return t;
  }
  Mask operator-(Mask t) const {
    for (int i = 0; i < 4; i++)
      t.a[i] = a[i] & ~t.a[i];
    return t;
  }
};
using Pattern = array<unsigned, 3>;
struct Candidate {
  Mask kill;
  Pattern p;
  int count;
};
struct Result {
  long long nodes;
  bool disjoint;
  bool covered;
};

class Search {
  const Diagram &d;
  vector<Mask> &hit;
  vector<Candidate> shared, disjoint;
  Mask all;
  unsigned group[15] = {};
  G g;
  array<int, 3> b;
  Pattern picked[5];
  Result result = {};

  // An existing path of length three would create a four-cycle.
  bool creates_cycle(int i, int j) const {
    unsigned z = g[i];
    while (z) {
      int u = __builtin_ctz(z);
      if (g[u] & g[j])
        return true;
      z &= z - 1;
    }
    return false;
  }
  void extend(unsigned remaining, int n) {
    if (!remaining || n == 3) {
      Pattern p;
      for (int i = 0; i < 3; i++)
        p[i] = g[b[i]] & 32767;
      // Only the fresh axes need sorting. The shared ones were chosen
      // in increasing Alice vertex order.
      for (int i = n + 1; i < 3; i++)
        if (p[i] < p[i - 1])
          return;
      Mask mask = hit[p[0]] & hit[p[1]] & hit[p[2]];
      int w = mask.size();
      if (w) {
        sort(p.begin(), p.end());
        auto &v = n ? shared : disjoint;
        v.push_back({mask, p, w});
      }
      return;
    }
    int x = __builtin_ctz(remaining);
    // No edge here. Alternatively connect one free Alice vertex to
    // one fresh axis and mark every input containing this vertex.
    extend(remaining ^ bit(x), n);
    for (int i : d.slots[x])
      if ((group[i] & remaining) == group[i]) {
        for (int h = n; h < 3; h++) {
          int j = b[h];
          if (creates_cycle(i, j))
            continue;
          join(g, i, j);
          extend(remaining ^ group[i], n);
          g[i] ^= bit(j);
          g[j] ^= bit(i);
        }
      }
  }
  void seed(int n, array<int, 3> initial) {
    b = initial;
    g = d.adjacent;
    unsigned occupied = 0;
    // No further free incidences are possible against a basis sharing
    // a ray with Bob or a disjoint basis with a known perpendicularity.
    for (int i = 0; i < n; i++) {
      occupied |= group[b[i]];
      for (int x = 0; x < 5; x++)
        if (g[b[i]] & d.mask[x])
          occupied |= bit(x);
    }
    for (int i = n; i < 3; i++) {
      b[i] = 15 + i;
      for (int j = 0; j < i; j++)
        join(g, b[i], b[j]);
    }
    if (clean(g))
      extend(31 ^ occupied, n);
  }
  // Select the subset of Bob's rays belonging to the Alice list.
  void collect(int n, array<int, 3> initial, int start) {
    if (n)
      seed(n, initial);
    if (n == 3)
      return;
    for (int x = start; x < d.n; x++) {
      bool ok = true;
      for (int i = 0; i < n; i++)
        if (!(d.adjacent[x] & bit(initial[i])))
          ok = false;
      if (ok) {
        initial[n] = x;
        collect(n + 1, initial, x + 1);
      }
    }
  }
  static void order(vector<Candidate> &c) {
    sort(c.begin(), c.end(), [](const auto &x, const auto &y) {
      if (x.count != y.count)
        return x.count > y.count;
      return x.p < y.p;
    });
  }
  static bool compatible(Pattern a, Pattern b) {
    // Two distinct common Alice neighbours determine the Bob ray.
    for (auto u : a)
      for (auto v : b)
        if (u != v && pop(u & v) > 1)
          return false;
    return true;
  }
  bool cover(Mask left, int k, int last) {
    result.nodes++;
    int w = left.size(), need = (w + k - 1) / k;
    // A disjoint basis covers at most 25 different Alice words.
    if (need <= 25 && !result.disjoint) {
      result.disjoint = true;
      seed(0, {});
      order(disjoint);
      if (!disjoint.empty() && disjoint[0].count > 25)
        throw runtime_error("disjoint volume");
    }
    for (auto c : {&shared, &disjoint}) {
      if (c == &disjoint && need > 25)
        break;
      for (const auto &v : *c) {
        if (v.count < need)
          break;
        int t = (v.kill & left).size();
        if (t < need || t > last)
          continue;
        bool good = true;
        for (int i = 0; i < 5 - k; i++)
          if (!compatible(picked[i], v.p)) {
            good = false;
            break;
          }
        if (!good)
          continue;
        picked[5 - k] = v.p;
        if (t == w)
          return true;
        if (k > 1 && cover(left - v.kill, k - 1, t))
          return true;
      }
    }
    return false;
  }

  // Positive control, the nine historical masks from
  // round43/controls/cabello.json, with Alice slots numbered 0..14.
  void cabello() const {
    const Pattern masks[9] = {
        {3, 148, 9220},  {3, 76, 4612},    {3, 292, 18436},
        {5, 1042, 8322}, {5, 2082, 16642}, {5, 522, 4162},
        {6, 1153, 8209}, {6, 577, 4105},   {6, 2305, 16417}};
    Mask left = all;
    for (const auto &p : masks) {
      auto found = find_if(shared.begin(), shared.end(),
                           [&](const auto &c) { return c.p == p; });
      if (found == shared.end() || found->count != 50)
        throw runtime_error("missing Cabello mask");
      for (const auto &q : masks)
        if (!compatible(p, q))
          throw runtime_error("Cabello compatibility");
      left = left - found->kill;
    }
    if (left.size())
      throw runtime_error("incomplete Cabello cover");
  }

public:
  Search(const Diagram &diagram, vector<Mask> &buffer)
      : d(diagram), hit(buffer) {}
  Result run(bool control) {
    for (int x = 0; x < 5; x++)
      for (int u : d.slots[x])
        group[u] |= bit(x);
    // For each set of Alice neighbours, the words hitting at least one.
    for (int i = 0; i < d.n; i++)
      hit[bit(i)] = {};
    for (int t = 0; t < 243; t++) {
      all.a[t / 64] |= 1ull << (t % 64);
      int q = t;
      for (int x = 0; x < 5; x++) {
        int u = d.slots[x][q % 3];
        q /= 3;
        hit[bit(u)].a[t / 64] |= 1ull << (t % 64);
      }
    }
    for (unsigned v = 1; v < bit(d.n); v++)
      if (v & (v - 1)) {
        for (int z = 0; z < 4; z++)
          hit[v].a[z] = hit[v & (v - 1)].a[z] | hit[v & -v].a[z];
      }
    collect(0, {}, 0);
    order(shared);
    if (control)
      cabello();
    result.covered = cover(all, 5, 243);
    return result;
  }
};
int main(int argc, char **argv) {
  int workers = argc < 2 ? 1 : stoi(argv[1]);
  if (workers < 1 || workers > 128)
    throw runtime_error("invalid worker count");
  const auto diagrams = family();
  vector<Result> results(diagrams.size());
  atomic<size_t> next{0};
  auto work = [&]() {
    vector<Mask> hit(1 << 15);
    for (;;) {
      size_t i = next.fetch_add(1);
      if (i >= diagrams.size())
        break;
      results[i] = Search(diagrams[i], hit).run(i == 0);
    }
  };
  vector<thread> pool;
  for (int t = 1; t < workers; t++)
    pool.emplace_back(work);
  work();
  for (auto &t : pool)
    t.join();
  array<int, 6> counts = {};
  array<long long, 6> nodes = {};
  for (size_t i = 0; i < diagrams.size(); i++) {
    int r = 15 - diagrams[i].n;
    if (results[i].covered || !results[i].nodes || r < 0 || r > 5) {
      cerr << "unresolved graph " << i << endl;
      return 1;
    }
    counts[r]++;
    nodes[r] += results[i].nodes;
  }
  if (counts != array<int, 6>{3004, 2878, 986, 161, 12, 1})
    throw runtime_error("unexpected graph counts");
  cout << "PASS Cabello 5x9 control, nine 50-word masks" << endl;
  cout << "repeated rays | Alice graphs | search nodes" << endl;
  for (int i = 0; i < 6; i++)
    cout << i << " | " << counts[i] << " | " << nodes[i] << endl;
  cout << "PASS projective 5x5 at maximal entanglement, " << diagrams.size()
       << " graphs" << endl;
}
