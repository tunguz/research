// Five against six, two maximally entangled qutrits and projective
// measurements. See PROOF.md. All tests use integer arithmetic.
#include "graphs.hpp"
#include <atomic>
#include <string>
#include <thread>
#include <unordered_map>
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

constexpr int K = 6;
struct Result {
  long long nodes = 0, complete = 0;
  bool done = false;
};
class Search {
public:
  const Diagram &d;
  vector<Mask> &hit;
  vector<Candidate> shared, disjoint;
  Mask all;
  unsigned group[15] = {};
  G g;
  array<int, 3> b;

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
  using U = unsigned long long;
  int n, len;
  vector<Candidate> pool;
  vector<vector<U>> compatible;
  vector<int> orderW;
  // A common pair of distinct neighbours determines the same ray.
  // Against a shared axis the two complementary pairs cannot hit
  // a common Alice vertex other than the shared axis itself.
  bool compat(const Pattern &a, const Pattern &b) const {
    if (a == b)
      return true;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
        unsigned x = a[i], y = b[j];
        if (pop(x & y) < 2)
          continue;
        if (x != y)
          return false;
        // one common axis. Other two axes can only hit the common ray in
        // common.
        unsigned z = (a[(i + 1) % 3] | a[(i + 2) % 3]) &
                     (b[(j + 1) % 3] | b[(j + 2) % 3]);
        if (z && (pop(z) > 1 || d.adjacent[__builtin_ctz(z)] != x))
          return false;
      }
    return true;
  }
  const vector<U> &friendsOf(int i) {
    vector<U> &u = compatible[i];
    if (!u.empty())
      return u;
    u.assign(len, 0);
    for (int j = 0; j < n; j++)
      if (j != i && compat(pool[i].p, pool[j].p))
        u[j >> 6] |= 1ull << (j % 64);

    return u;
  }

  // For a,b orthogonal respectively to i,j in a triangle i,j,r,
  // x(a,b) = x(a,r) x(b,r). Reject cycles of strict comparisons.
  struct Geometry {
    static constexpr int N = 42, L = N * N;
    U adj[N];
    unsigned sig[N];
    int n;
    int first[L], to[16384], nxt[16384], e = 0;
    unsigned char vis[L];
    U bit0(int i) { return U(1) << i; }
    int firstbit(U x) { return __builtin_ctzll(x); }
    // Singleton signatures may name the same ray. Never infer
    // distinctness of two such vertices just from their indices.
    bool diff(int i, int j) { return sig[i] != sig[j] || ((adj[i] >> j) & 1); }
    bool acyclic(int u) {
      if (vis[u])
        return vis[u] == 2;
      vis[u] = 1;
      for (int v = first[u]; v >= 0; v = nxt[v])
        if (!acyclic(to[v]))
          return false;
      vis[u] = 2;
      return true;
    }
    int pair(int i, int j) { return min(i, j) * n + max(i, j); }
    void less(int u, int v) {
      if (e == 16384)
        throw runtime_error("order size");
      nxt[e] = first[u];
      first[u] = e;
      to[e++] = v;
    }
    void project(int i, int j, int r) {
      U reject = bit0(i) | bit0(j) | bit0(r);
      U A = adj[i] & ~reject, B = adj[j] & ~reject;
      if (!A || !B)
        return;
      while (A) {
        int a = firstbit(A);
        A &= A - 1;
        if (!diff(a, j) || !diff(a, r))
          continue;
        int ar = pair(a, r);
        U C = B;
        while (C) {
          int b = firstbit(C);
          C &= C - 1;
          if (!diff(b, i) || !diff(b, r))
            continue;
          int ab = pair(a, b);
          less(ab, ar);
          less(ab, pair(b, r));
        }
      }
    }
    bool test(const Diagram &d, const vector<Candidate> &pool,
              const vector<int> &path, int extra = -1) {
      n = d.n;
      e = 0;
      for (int i = 0; i < n; i++)
        adj[i] = sig[i] = d.adjacent[i];
      auto include = [&](const Pattern &P) {
        U mask = 0;
        for (unsigned a : P) {
          // Exact Alice neighbourhoods of size two or more
          // identify a vertex, including a possible Alice ray.
          int j = 0;
          if (pop(a) > 1)
            while (j < n && sig[j] != a)
              j++;
          else
            j = n;
          if (j == n) {
            if (n >= N)
              throw runtime_error("vertices");
            sig[n] = a;
            adj[n] = a;
            for (unsigned m = a; m; m &= m - 1)
              adj[firstbit(m)] |= bit0(n);
            n++;
          }
          mask |= bit0(j);
        }
        for (U c = mask; c; c &= c - 1)
          adj[firstbit(c)] |= mask ^ bit0(firstbit(c));
      };
      for (int t : path)
        include(pool[t].p);
      if (extra >= 0)
        include(pool[extra].p);
      for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++) {
          U shared = adj[i] & adj[j];
          if ((shared & (shared - 1)) && diff(i, j)) {
            int a = firstbit(shared);
            for (U q = shared & (shared - 1); q; q &= q - 1)
              if (diff(a, firstbit(q)))
                return false;
          }
        }
      fill_n(first, n * n, -1);
      for (int i = 0; i < n; i++) {
        for (U h = adj[i] & ~(bit0(i + 1) - 1); h; h &= h - 1) {
          int j = firstbit(h);
          for (U c = adj[i] & adj[j] & ~(bit0(j + 1) - 1); c; c &= c - 1) {
            int r = firstbit(c);
            project(i, j, r);
            project(j, r, i);
            project(i, r, j);
          }
        }
      }
      fill_n(vis, n * n, 0);
      for (int v = 0; v < n * n; v++)
        if (first[v] != -1 && !acyclic(v))
          return false;
      return true;
    }
  } geo;
  // Only small groups are needed. Any family of automorphisms suffices.
  using Perm = array<int, 15>;
  vector<vector<int>> maps;
  vector<int> sym[10], lex[10];
  bool noedge() const {
    if (d.n != 15)
      return false;
    for (int i = 0; i < 15; i++)
      if (pop(d.adjacent[i]) != 2)
        return false;
    return true;
  }
  void autos() {
    bool special = noedge();
    int maxauto = 7000000 / n;
#ifdef MINIMAL_SYMMETRY
    if (!special)
      return;
#endif
    vector<int> deg(15), idxs;
    array<array<int, 15>, 15> co{};
    for (int i = 0; i < d.n; i++) {
      for (int j = 0; j < d.n; j++)
        co[i][j] = pop(group[i] & group[j]);
      deg[i] = pop(d.adjacent[i]) * 4 + pop(group[i]);
      idxs.push_back(i);
    }
    sort(idxs.begin(), idxs.end(), [&](int i, int j) {
      return deg[i] > deg[j] || (deg[i] == deg[j] && i < j);
    });
    unordered_map<U, int> index;
    auto key = [](Pattern a) { return U(a[0]) << 32 | U(a[1]) << 16 | a[2]; };
    for (int i = 0; i < n; i++)
      index[key(pool[i].p)] = i;
    Perm z;
    auto gen = [&](auto &&rec, int a, unsigned used) -> void {
      if (int(maps.size()) >= maxauto)
        return;
      if (a == d.n) {
        auto image = [&](unsigned m) {
          unsigned t = 0;
          for (; m; m &= m - 1)
            t |= bit(z[__builtin_ctz(m)]);
          return t;
        };
        for (auto b : d.mask) {
          unsigned v = image(b);
          if (find(d.mask.begin(), d.mask.end(), v) == d.mask.end())
            return;
        }
        auto transform = [&](Pattern q) {
          for (auto &m : q)
            m = image(m);
          sort(q.begin(), q.end());
          return q;
        };
        if (special && transform(pool[0].p) != pool[0].p)
          return;
        vector<int> h(n);
        for (int i = 0; i < n; i++) {
          auto j = index.find(key(transform(pool[i].p)));
          if (j == index.end())
            throw runtime_error("orbit action");
          h[i] = j->second;
        }
        maps.push_back(std::move(h));
        return;
      }
      int u = idxs[a];
      for (int y = 0; y < d.n; y++)
        if (!(used & bit(y)) && deg[y] == deg[u]) {
          bool ok = true;
          for (int j = 0; j < a; j++) {
            int v = idxs[j];
            if (co[u][v] != co[y][z[v]] ||
                ((d.adjacent[u] >> v ^ d.adjacent[y] >> z[v]) & 1)) {
              ok = false;
              break;
            }
          }
          if (ok) {
            z[u] = y;
            rec(rec, a + 1, used | bit(y));
          }
        }
    };
    gen(gen, 0, 0);
    for (int i = 1; i < int(maps.size()); i++)
      sym[K].push_back(i);
    for (auto &m : lex)
      m.resize(n);
  }
  // Evaluate a compact integer weight function on the current words.
  struct Price {
    Mask w[5];
    int operator()(Mask k) const {
      return (w[0] & k).size() + 2 * (w[1] & k).size() + 4 * (w[2] & k).size() +
             8 * (w[3] & k).size() + 16 * (w[4] & k).size();
    }
    void set(int t, int v) {
      for (int j = 0; j < 5; j++)
        if (v >> j & 1)
          w[j].a[t >> 6] |= 1ull << (t & 63);
    }
  };

  void check(int j, int h = -1) {
    ++result.complete;
    branch.push_back(j);
    if (geo.test(d, pool, branch, h))
      throw runtime_error("unexcluded cover");
    branch.pop_back();
  }
  vector<int> branch;
  struct Item {
    int id, profit;
  };
  vector<int> todo[10];
  vector<Item> temp[10];
  vector<short> cost[10];
  int freq[243];
  int iter[10] = {0, 0, 0, 3, 8, 14, 35, 20, 20, 20};
  int optW(Mask w, int k, vector<int> &a, vector<Item> &tmp) {
    int n = w.size();
    int sum = 0;
    int ids[243], s = 0;
    long long x[243] = {};
    for (int i = 0; i < 4; i++) {
      auto z = w.a[i];
      while (z) {
        int t = 64 * i + __builtin_ctzll(z);
        ids[s++] = t;
        z &= z - 1;
      }
    }
    long long best = 1LL << 62;
    auto &g = cost[k];
    g.resize(a.size());
    // No particular weight choice is needed for correctness.
    // In each pass record the gains of one whole weight vector.
    // The score only chooses which pass to keep.
    int u[243] = {};
    int m = 0;
    for (int i = 0; i < n; i++) {
      int r = ids[i];
      m += freq[r];
    }
    m /= n;
    for (int i = 0; i < n; i++)
      u[ids[i]] = min(31, max(1, 6 * m / max(1, freq[ids[i]])));

    for (int round = 0; round < iter[k]; round++) {
      Price p{};
      int t = 0;
      for (int i = 0; i < n; i++) {
        int r = ids[i];
        p.set(r, u[r]);
        t += u[r];
      }
      int maxp = 0;
      long long over = 0, cnt = 0;
      for (int i = 0; i < int(a.size()); i++) {
        int b = p(pool[a[i]].kill);
        g[i] = b;
        if (b * k >= t) {
          maxp = max(maxp, b);
          cnt++;
          over += 1LL * (b * k - t) * (b * k - t);
        }
      }
      if (!cnt)
        return -1;
      long long obj = 1000000 * over / (t * t) + 3000 * cnt;
      if (obj < best) {
        best = obj;
        sum = t;
        tmp.clear();
        for (int i = 0; i < int(a.size()); i++)
          if (g[i])
            tmp.push_back({a[i], g[i]});
      }
      if (cnt == 1 || round + 1 == iter[k])
        break;
      // accumulate excess on remaining words
      long long wtot = 0;
      fill_n(x, 243, 0);
      int keep = max(1, (k * maxp - t) / 10);
      for (int i = 0; i < int(a.size()); i++)
        if (g[i] * k >= t) {
          int gain = g[i] * k - t + keep;
          wtot += gain;
          Mask mask = pool[a[i]].kill & w;
          for (int j = 0; j < 4; j++) {
            auto z = mask.a[j];
            while (z) {
              x[64 * j + __builtin_ctzll(z)] += gain;
              z &= z - 1;
            }
          }
        }
      int step = max(4, 14 - round);
      for (int i = 0; i < n; i++) {
        int r = ids[i];
        int del = (long long)step * (wtot - k * x[r]) / wtot;
        u[r] = clamp(u[r] + del, 1, 31);
      }
    }
    return sum;
  }
  void cover(Mask w, int k) {
    ++result.nodes;
    auto &a = todo[k];
    auto &tmp = temp[k];
    int n = w.size();
    if (!n)
      throw runtime_error("unchecked cover");
    int sum = n;
    if (k >= 3 && a.size() > 20) {
      sum = optW(w, k, a, tmp);
      if (sum < 0)
        return;
    } else {
      int tot = 0;
      Mask hard{};
      if (k > 2)
        for (int r : orderW)
          if (w.a[r >> 6] >> (r & 63) & 1) {
            hard.a[r >> 6] |= 1ull << (r & 63);
            if (++tot * 4 >= n)
              break;
          }
      tmp.clear();
      int best = 0;
      sum = n + 3 * tot;
      for (int j : a) {
        const auto &p = pool[j];
        int t = (p.kill & w).size();
        if (t == n) {
          check(j);
          continue;
        }
        if (k <= 1)
          continue;
        if (k > 2)
          t += 3 * (p.kill & hard).size();
        best = max(best, t);
        if (t > 0)
          tmp.push_back({j, t});
      }
      if (k <= 1 || k * best < sum)
        return;
    }
    auto &b = todo[k - 1];
    auto &flags = lex[k];
    bool use = k >= 4 && !sym[k].empty();
    auto &stable = sym[k - 1];
    stable.clear();
    vector<int> good;
    // Only use maps preserving the live gains and fixing every
    // previous choice. Minimize the first maximum-gain index.
    if (use) {
      fill(flags.begin(), flags.end(), 0);
      for (auto [j, z] : tmp)
        flags[j] = z;
      for (auto i : sym[k]) {
        auto &h = maps[i];
        bool ok = true;
        for (auto [j, z] : tmp)
          if (flags[h[j]] != z) {
            ok = false;
            break;
          }
        if (ok)
          good.push_back(i);
      }
      for (auto [j, z] : tmp)
        if (k * z >= sum) {
          for (int i : good)
            if (maps[i][j] < j) {
              flags[j] = 0;
              break;
            }
        }
    }
    for (auto [j, z] : tmp) {
      if (k * z < sum || (use && !flags[j]))
        continue;

      if (k >= 4 && !geo.test(d, pool, branch, j))
        continue;
      stable.clear();
      if (k > 4)
        for (int i : good)
          if (maps[i][j] == j)
            stable.push_back(i);
      Mask left = w - pool[j].kill;
      if (!left.size()) {
        check(j);
        continue;
      }
      b.clear();
      auto &ok = friendsOf(j);
      // All remaining members have gain <= z in these same weights.
      // Any one of them must contribute at least sum-(k-1)*z.
      int cutoff = max(1, sum - (k - 1) * z);
      if (k == 2) {
        int num = left.size();

        for (auto [h, v] : tmp)
          if (v >= cutoff && (v < z || (v == z && h > j)) &&
              pool[h].count >= num && (ok[h / 64] >> (h & 63) & 1) &&
              !(left - pool[h].kill).size()) {
            check(j, h);
          }
        continue;
      }
      for (auto [h, v] : tmp)
        if (v >= cutoff && (v < z || (v == z && h > j)) &&
            (ok[h / 64] >> (h & 63) & 1))
          b.push_back(h);
      branch.push_back(j);
      if (!b.empty())
        cover(left, k - 1);
      branch.pop_back();
    }
    return;
  }
  void begin() {
    seed(0, {});
    pool = std::move(shared);
    pool.insert(pool.end(), disjoint.begin(), disjoint.end());
    order(pool);
    n = pool.size();
    len = (n + 63) / 64;

    if (!n)
      return;
    // Also makes the bounds in the pricing calculation explicit.
    if (n > 30000)
      throw runtime_error("unexpected candidate count");
    compatible.resize(n);
    fill_n(freq, 243, 0);
    for (const auto &p : pool)
      for (int j = 0; j < 4; j++) {
        U z = p.kill.a[j];
        while (z) {
          int w = 64 * j + __builtin_ctzll(z);
          z &= z - 1;
          ++freq[w];
        }
      }
    for (int i = 0; i < 243; i++)
      orderW.push_back(i);
    sort(orderW.begin(), orderW.end(), [&](int i, int j) {
      return freq[i] < freq[j] || (freq[i] == freq[j] && i < j);
    });
    if (!geo.test(d, pool, branch))
      return;
    autos();
    if (noedge()) {
      // A member must cover >=41 words. In this diagram those
      // members form one orbit, of size 3645, all covering 50.
      int heavy = 0;
      for (auto &p : pool)
        if (p.count >= 41) {
          if (p.count != 50)
            throw runtime_error("heavy size");
          ++heavy;
        }
      if (heavy != 3645 || pool[0].count != 50)
        throw runtime_error("heavy orbit");
      branch.push_back(0);
      sym[K - 1] = sym[K];
      for (int i = 1; i < n; i++)
        if (compat(pool[0].p, pool[i].p))
          todo[K - 1].push_back(i);
      cover(all - pool[0].kill, K - 1);
      branch.pop_back();
    } else {
      for (int i = 0; i < n; i++)
        if (geo.test(d, pool, branch, i))
          todo[K].push_back(i);
      cover(all, K);
    }
  }
  // Positive control, the nine historical masks from
  // round43/controls/cabello.json, with Alice slots numbered 0..14.
  void cabello() {
    const Pattern masks[9] = {
        {3, 148, 9220},  {3, 76, 4612},    {3, 292, 18436},
        {5, 1042, 8322}, {5, 2082, 16642}, {5, 522, 4162},
        {6, 1153, 8209}, {6, 577, 4105},   {6, 2305, 16417}};
    pool = shared;
    vector<int> line;
    Mask left = all;
    for (const auto &p : masks) {
      auto found = find_if(shared.begin(), shared.end(),
                           [&](const auto &c) { return c.p == p; });
      if (found == shared.end() || found->count != 50)
        throw runtime_error("missing Cabello mask");
      for (const auto &q : masks)
        if (!compat(p, q))
          throw runtime_error("Cabello compatibility");
      line.push_back(int(found - shared.begin()));
      if (!geo.test(d, pool, line))
        throw runtime_error("Cabello geometry");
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
    begin();
    result.done = true;
    return result;
  }
};

int main(int argc, char **argv) {
  if (argc > 2)
    throw runtime_error("usage: verify [workers]");
  int workers = argc > 1 ? stoi(argv[1]) : 8;
  if (workers < 1 || workers > 256)
    throw runtime_error("bad worker count");
  const auto diagrams = family();
  if (diagrams.size() != 7042)
    throw runtime_error("Alice enumeration");
  vector<Result> results(diagrams.size());
  atomic<int> idx(0);
  auto run = [&]() {
    vector<Mask> hit(1 << 15);
    while (true) {
      int a = idx.fetch_add(1);
      if (a >= int(diagrams.size()))
        break;
      Search m(diagrams[a], hit);
      if ((a == 0) != m.noedge())
        throw runtime_error("empty cross graph");
      results[a] = m.run(a == 0);
    }
  };
  vector<thread> work;
  for (int i = 0; i < workers; i++)
    work.emplace_back(run);
  for (auto &t : work)
    t.join();
  cout << "Cabello control passed (9 x 50, union 243)." << endl;
  long long total = 0, complete = 0;
  for (int r = 0; r <= 5; r++) {
    int num = 0;
    long long count = 0, attempts = 0;
    for (size_t i = 0; i < results.size(); i++) {
      auto z = results[i];
      if (!z.done || diagrams[i].n < 10 || diagrams[i].n > 15)
        throw runtime_error("incomplete diagram");
      if (diagrams[i].n == 15 - r) {
        num++;
        count += z.nodes;
        attempts += z.complete;
      }
    }
    total += count;
    complete += attempts;
    cout << r << " repeats, " << num << " diagrams, " << count << " nodes, "
         << attempts << " terminal tests" << endl;
  }
  cout << "PASS 5 x 6: " << diagrams.size() << " diagrams, " << total
       << " nodes, " << complete << " terminal tests, no cover survives."
       << endl;
}
