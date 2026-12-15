// Exact shared-axis requirements for five disjoint Alice bases against eight.
#include "search.hpp"
#include <set>

using Key = array<int, 15>;

// Within one basis the cross-edge neighbourhood of a vertex is specified by
// its neighbouring basis numbers. Each pair of bases has at most one edge.
Key label(const Diagram &d, unsigned active, V dest) {
  Key k{};
  for (int i = 0; i < 15; ++i) {
    int t = (active & bit(i)) ? 32 : 0;
    for (int j = 0; j < 15; j++)
      if (i / 3 != j / 3 && (d.adjacent[i] & bit(j)))
        t |= bit(dest[j / 3]);
    k[3 * dest[i / 3] + i % 3] = t;
  }
  for (int i = 0; i < 15; i += 3)
    sort(k.begin() + i, k.begin() + i + 3);
  return k;
}
struct Exact : Search {
  using Search::Search;
  unsigned active = 0;
  void start() {
    if (d.n != 15)
      throw runtime_error("disjointness");
    for (int i = 0; i < 15; i++) {
      if (d.slots[i / 3][i % 3] != i)
        throw runtime_error("numbering");
      group[i] = bit(i / 3);
      hit[bit(i)] = {};
    }
    for (int t = 0; t < 243; t++) {
      auto z = U(1) << (t % 64);
      all.a[t / 64] |= z;
      int q = t;
      for (int i = 0; i < 5; i++, q /= 3)
        hit[bit(3 * i + q % 3)].a[t / 64] |= z;
    }
    for (unsigned v = 1; v < bit(15); v++)
      if (v & (v - 1))
        for (int j = 0; j < 4; j++)
          hit[v].a[j] = hit[v & (v - 1)].a[j] | hit[v & -v].a[j];
    collect(0, {}, 0);
    seed(0, {});
  }
  unsigned sharedset(const Pattern &p) {
    unsigned v = 0;
    for (auto x : p)
      for (int i = 0; i < 15; i++)
        if (x == d.adjacent[i])
          v |= bit(i);
    return v;
  }
  void candidates() {
    // A nonempty cross-edge list leaves enough space to encode one
    // requirement per active vertex. Give each requirement four copies.
    Mask unused;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        if (i / 3 != j / 3 && (d.adjacent[i] & bit(j))) {
          if (!(active & (bit(i) | bit(j))))
            throw runtime_error("unrecorded endpoint");
          auto m = hit[bit(i)] & hit[bit(j)];
          for (int b = 0; b < 4; b++)
            unused.a[b] |= m.a[b];
        }
    Mask plain = all - unused;
    Mask tags[15];
    for (int i = 0; i < 15; i++)
      if (active & bit(i)) {
        for (int j = 0; j < 4; j++) {
          int b = 0;
          while (b < 4 && !unused.a[b])
            b++;
          if (b == 4)
            throw runtime_error("label capacity");
          U x = unused.a[b] & -unused.a[b];
          unused.a[b] ^= x;
          tags[i].a[b] |= x;
        }
      }
    all = all - unused;
    for (auto v : {&shared, &disjoint})
      for (auto c : *v) {
        auto present = sharedset(c.p);
        if (present & ~active)
          continue;
        c.kill = c.kill & plain;
        for (int i = 0; i < 15; i++)
          if (present & bit(i))
            for (int b = 0; b < 4; b++)
              c.kill.a[b] |= tags[i].a[b];
        c.count = c.kill.size();
        if (c.count)
          pool.push_back(c);
      }
    order(pool);
    n = int(pool.size());
    if (!n || n > 30000)
      throw runtime_error("pool size");
    len = (n + 63) / 64;
    incomp.resize(n);
    fill_n(freq, 243, 0);
    for (auto &p : pool)
      for (int j = 0; j < 4; j++)
        for (auto x = p.kill.a[j]; x; x &= x - 1)
          ++freq[64 * j + __builtin_ctzll(x)];
    for (int i = 0; i < 243; i++)
      orderW.push_back(i);
    sort(orderW.begin(), orderW.end(), [&](int i, int j) {
      return freq[i] < freq[j] || (freq[i] == freq[j] && i < j);
    });
  }
  void automorphisms() {
    // Enumerate basis permutations, allowing any local bijection
    // preserving the vertex colors and prescribed edges.
    unordered_map<U, int> id;
    auto encode = [](Pattern p) {
      return U(p[0]) << 32 | U(p[1]) << 16 | p[2];
    };
    for (int i = 0; i < n; i++)
      if (!id.emplace(encode(pool[i].p), i).second)
        throw runtime_error("duplicate");
    Perm image{};
    for (auto a : perms) {
      auto visit = [&](auto &rec, int i, unsigned used) -> void {
        if (i == 15) {
          vector<unsigned short> h(n);
          for (int j = 0; j < n; j++) {
            Pattern q{};
            for (int b = 0; b < 3; b++)
              for (auto m = pool[j].p[b]; m; m &= m - 1)
                q[b] |= bit(image[__builtin_ctz(m)]);
            sort(q.begin(), q.end());
            h[j] = id.at(encode(q));
          }
          sym[K].push_back(int(maps.size()));
          maps.push_back(std::move(h));
          return;
        }
        for (int j : d.slots[a[i / 3]]) {
          if ((used & bit(j)) || ((active >> i ^ active >> j) & 1) ||
              pop(d.adjacent[i]) != pop(d.adjacent[j]))
            continue;
          bool ok = true;
          for (int z = 0; z < i; z++)
            if (((d.adjacent[i] >> z) ^ (d.adjacent[j] >> image[z])) & 1)
              ok = false;
          if (ok) {
            image[i] = j;
            rec(rec, i + 1, used | bit(j));
          }
        }
      };
      visit(visit, 0, 0);
    }
    for (auto &m : lex)
      m.resize(n);
  }
  void solve(unsigned u) {
    active = u;
    start();
    candidates();
    if (n > 3000)
      automorphisms();
    for (int j = 0; j < n; j++)
      todo[K].push_back(j);
    cover(all, K);
    if (found || !witness.empty())
      throw runtime_error("surviving cover");
  }
};
int main() {
  auto diagrams = family();
  if (diagrams.size() != 7042)
    throw runtime_error("family");
  vector<Mask> buffer(1 << 15);
  Exact control(diagrams[0], buffer);
  control.start();
  control.cabello();
  int total[4]{}, reps[4]{};
  long long nodes[4]{}, test[4]{};
  for (int h = 1; h < int(diagrams.size()); h++) {
    const auto &d = diagrams[h];
    if (d.n != 15)
      continue;
    set<Key> seen;
    vector<unsigned> edges;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        if (i / 3 != j / 3 && (d.adjacent[i] & bit(j)))
          edges.push_back(bit(i) | bit(j));
    if (edges.empty())
      throw runtime_error("empty graph");
    for (unsigned u = 1; u < bit(15); u++) {
      int r = pop(u);
      if (r > 3)
        continue;
      bool ok = true;
      if (r == 3) {
        // At most one nonorthogonal pair iff one of the three axes
        // is orthogonal to the other two.
        ok = false;
        for (int i = 0; i < 15; i++)
          if ((u & bit(i)) && !(u & ~(d.adjacent[i] | bit(i))))
            ok = true;
      }
      for (auto m : edges)
        if (!(u & m))
          ok = false;
      if (!ok)
        continue;
      ++total[r];
      Key key = label(d, u, perms[0]);
      for (auto p : perms)
        key = min(key, label(d, u, p));
      if (!seen.insert(key).second)
        continue;
      Exact job(d, buffer);
      job.solve(u);
      ++reps[r];
      nodes[r] += job.result.nodes;
      test[r] += job.rc;
      cout << "diagram " << h << " active " << u << " nodes "
           << job.result.nodes << " terminals " << job.rc << endl;
    }
  }
  for (int r = 1; r <= 3; r++)
    cout << "PASS " << r << " active, assignments " << total[r] << " orbits "
         << reps[r] << " nodes " << nodes[r] << " terminals " << test[r]
         << endl;
  if (reps[1] != 4 || reps[2] != 57 || reps[3] != 81)
    throw runtime_error("orbit counts");
}
