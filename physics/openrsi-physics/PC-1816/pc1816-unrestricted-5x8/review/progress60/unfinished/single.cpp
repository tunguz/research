#include <chrono>
// Five against eight, two maximally entangled qutrits with projective
// measurements. Exact integer search. See PROOF.md.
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

constexpr int K = 8;
struct Result {
  long long nodes = 0;
  bool done = false;
};
atomic<int> take_next(0);
class Search {
public:
  int slot = -1, ordinal = 0;
  const Diagram &d;
  vector<Mask> &hit;
  vector<Candidate> shared, disjoint;
  Mask all;
  vector<Mask> edgeitems;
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
  vector<vector<U>> incomp;
  vector<int> orderW;

  array<long long, 10> visits{};
  // Two distinct common Alice neighbours force a ray to coincide.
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
    vector<U> &u = incomp[i];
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
    // Equal singleton signatures can denote the same ray.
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
    // An even node denotes a squared overlap, its odd mate the complement.
    // Ignore a proposed identification x=1-x. It may be true at x=1/2.
    int parent[L];
    int findsign(int u) {
      if (parent[u >> 1] == (u & ~1))
        return u;
      int &v = parent[u >> 1];
      v = findsign(v);
      return v ^ (u & 1);
    }
    int xi(int i, int j) { return max(i, j) * (max(i, j) - 1) + 2 * min(i, j); }
    void unite(int x, int y) {
      x = findsign(x);
      y = findsign(y);
      if ((x >> 1) != (y >> 1))
        parent[x >> 1] = y ^ (x & 1);
    }
    unsigned used = 0;
    bool positive(int i, int j, int na) {
      if (i < na && j < na && i != j && !(used & (bit(i) | bit(j))))
        return false;
      return i == j || ((i < na || j < na) && !(adj[i] & bit0(j)));
    }
    void compLT(int x, int y) {
      x = findsign(x);
      y = findsign(y);
      less(x, y);
      less(y ^ 1, x ^ 1);
    }
    // From a perpendicular path a-i-j-b,
    // x(a,b)=(1-x(a,j))(1-x(b,i)). Also use x(a,j)=1-x(a,r)
    // for a perpendicular to i in a known triangle i,j,r.
    bool extra(int na) {
      int nn = n * (n - 1);
      for (int i = 0; i < nn / 2; i++)
        parent[i] = i * 2;
      for (int i = 0; i < n; i++) {
        for (U h = adj[i]; h; h &= h - 1) {
          int j = firstbit(h);
          for (U o = adj[i] & adj[j] & ~(bit0(j + 1) - 1); o; o &= o - 1) {
            int t = firstbit(o);
            for (U z = adj[i] & ~(bit0(j) | bit0(t)); z; z &= z - 1) {
              int b = firstbit(z);
              unite(xi(b, j), xi(b, t) ^ 1);
            }
          }
        }
      }
      e = 0;
      fill_n(first, nn, -1);
      for (int i = 0; i < n; i++) {
        for (U h = adj[i]; h; h &= h - 1) {
          int j = firstbit(h);
          U tri = adj[i] & adj[j];
          for (U a0 = adj[i] & ~bit0(j); a0; a0 &= a0 - 1) {
            int a = firstbit(a0);
            if (!diff(a, j))
              continue;
            if (!positive(a, j, na)) {
              bool ok = false;
              for (U q = tri; q; q &= q - 1)
                if (diff(a, firstbit(q))) {
                  ok = true;
                  break;
                }
              if (!ok)
                continue;
            }
            for (U b0 = adj[j] & ~bit0(i) & ~bit0(a); b0; b0 &= b0 - 1) {
              int b = firstbit(b0);
              if (diff(b, i))
                compLT(xi(a, b), xi(b, i) ^ 1);
            }
          }
        }
      }
      fill_n(vis, nn, 0);
      for (int v = 0; v < nn; v++)
        if (first[v] != -1 && !acyclic(v))
          return false;
      return true;
    }
    bool test(const Diagram &d, const vector<Candidate> &pool,
              const vector<int> &path, int extra = -1) {
      n = d.n;
      used = 0;
      e = 0;
      for (int i = 0; i < n; i++)
        adj[i] = sig[i] = d.adjacent[i];
      auto include = [&](const Pattern &P) {
        U mask = 0;
        for (unsigned a : P) {
          // This signature is the complete Alice neighbourhood.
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
          if (j < d.n)
            used |= bit(j);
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
      return path.size() < 2 || this->extra(d.n);
    }
  } geo;
  // Only small groups are needed. Any family of automorphisms suffices.
  using Perm = array<int, 15>;
  vector<vector<unsigned short>> maps;
  vector<int> sym[10], lex[10];
  bool noedge() const {
    if (d.n != 15)
      return false;
    for (int i = 0; i < 15; i++)
      if (pop(d.adjacent[i]) != 2)
        return false;
    return true;
  }
  void autos(int representative = 0) {
    bool special = noedge();
    int maxauto = 250000000 / n;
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
      if (!index.emplace(key(pool[i].p), i).second)
        throw runtime_error("duplicate mask triple");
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
        if (special &&
            transform(pool[representative].p) != pool[representative].p)
          return;
        vector<unsigned short> h(n);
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
  long long found = 0, rc = 0;
  void check(int j, int h = -1) {
    ++rc;
    branch.push_back(j);
    if (geo.test(d, pool, branch, h)) {
      found++;
      {
        witness.push_back(branch);
        if (h >= 0)
          witness.back().push_back(h);
      }
    }
    branch.pop_back();
  }
  vector<vector<int>> witness;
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
    vector<signed char> valid(a.size(), 0);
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
        if (valid[i] < 0) {
          g[i] = 0;
          continue;
        }
        int b = p(pool[a[i]].kill);
        if (b * k >= t && k >= 6 && k <= 6 && !valid[i]) {
          valid[i] = geo.test(d, pool, branch, a[i]) ? 1 : -1;
          if (valid[i] < 0) {
            g[i] = 0;
            continue;
          }
        }
        g[i] = b;
        if (b * k >= t) {
          maxp = max(maxp, b);
          cnt++;
          over += 1LL * (b * k - t) * (b * k - t);
        }
      }
      if (!cnt)
        return -1;
      if (over > 9000000000000LL)
        throw runtime_error("weight range");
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
  // Price adjustment heuristic used with four inputs left. Internally
  // scale by 1024 and then round each word to an integer in [1,31].
  int adjust(Mask w, int k, vector<int> &a, vector<Item> &tmp) {
    int n = w.size(), sum = 0;
    int ids[243], s = 0;
    for (int i = 0; i < 4; i++) {
      auto z = w.a[i];
      while (z) {
        ids[s++] = 64 * i + __builtin_ctzll(z);
        z &= z - 1;
      }
    }
    auto &g = cost[k];
    g.resize(a.size());
    long long best = 1LL << 62;
    int weight[243];
    for (int i = 0; i < n; i++)
      weight[ids[i]] = 8192;
    vector<pair<int, int>> bad;
    for (int round = 0; round < 9; round++) {
      Price p{};
      int t = 0;
      for (int i = 0; i < n; i++) {
        int r = ids[i];
        int u = min(31, max(1, (weight[r] + 512) / 1024));
        p.set(r, u);
        t += u;
      }
      bad.clear();
      long long over = 0;
      for (int i = 0; i < int(a.size()); i++) {
        int b = round ? p(pool[a[i]].kill) : 8 * (w & pool[a[i]].kill).size();
        g[i] = b;
        if (k * b >= t) {
          int h = k * b - t;
          over += h * h;
          bad.emplace_back(-h, a[i]);
        }
      }
      if (bad.empty())
        return -1;
      long long obj = bad.size() * 100LL + over * 7000 / (t * t);
      if (obj < best) {
        best = obj;
        sum = t;
        tmp.clear();
        for (int i = 0; i < int(a.size()); i++)
          if (g[i] > 0)
            tmp.push_back({a[i], g[i]});
      }
      if (bad.size() == 1 || round == 8)
        break;
      if (bad.size() > 40) {
        nth_element(bad.begin(), bad.begin() + 40, bad.end());
        bad.resize(40);
      }
      sort(bad.begin(), bad.end());
      for (auto [h, j] : bad) {
        int dot = 0;
        auto m = pool[j].kill & w;
        int cnt = m.size();
        if (cnt == n)
          continue;
        for (int l = 0; l < 4; l++) {
          auto z = m.a[l];
          while (z) {
            dot += weight[64 * l + __builtin_ctzll(z)];
            z &= z - 1;
          }
        }
        int delta = (dot - 8192 * n * 948 / (1000 * k)) * 21 / 20;
        if (delta <= 0)
          continue;
        int hi = delta / (n - cnt), sub = hi + delta / cnt;
        for (int l = 0; l < 4; l++) {
          auto z = m.a[l];
          while (z) {
            weight[64 * l + __builtin_ctzll(z)] -= sub;
            z &= z - 1;
          }
        }
        int mass = 0;
        for (int i = 0; i < n; i++)
          mass += (weight[ids[i]] = max(512, weight[ids[i]] + hi));
        if (mass > 8192 * n) {
          for (int i = 0; i < n; i++)
            weight[ids[i]] = int(8192LL * n * weight[ids[i]] / mass);
        }
      }
    }
    return sum;
  }
  // Sort by current word counts. A maximum member j covers at least
  // a third. A second member l must cover at least half the rest.
  // Test any final member by direct containment.
  void tail3(Mask w, vector<int> &a) {
    int n = w.size();
    auto &tmp = temp[3];

    // Compute sorted lists via linked buckets
    int cnt[244] = {}, maxc = 0;
    auto &x = cost[3];
    x.resize(a.size());
    for (int i = 0; i < int(a.size()); i++) {
      int j = a[i], c = (w & pool[j].kill).size();
      if (c == n) {
        check(j);
        x[i] = 0;
        continue;
      }
      maxc = max(maxc, c);
      x[i] = c;
      cnt[c]++;
    }
    if (3 * maxc < n)
      return;
    int lo = max(1, n - 2 * maxc);
    tmp.clear();
    int pos[244] = {}, m = 0;
    for (int i = maxc; i >= lo; i--) {
      pos[i] = m;
      m += cnt[i];
    }
    tmp.resize(m);
    for (int i = 0; i < int(a.size()); i++)
      if (x[i] >= lo)
        tmp[pos[x[i]]++] = {a[i], x[i]};
    for (int i = 0; i < m && 3 * tmp[i].profit >= n; i++) {
      int j = tmp[i].id, z = tmp[i].profit;
      auto lw = w - pool[j].kill;
      int rem = n - z;
      for (int h = i + 1; h < m && 2 * tmp[h].profit >= rem; h++) {
        int l = tmp[h].id;
        auto rw = lw - pool[l].kill;
        int need = rw.size();
        if (2 * need > rem)
          continue;
        if (need == 0) {
          if (compat(pool[j].p, pool[l].p))
            check(j, l);
          continue;
        }
        if (!compat(pool[j].p, pool[l].p))
          continue;
        int tt = -1;
        for (int r : orderW)
          if ((rw.a[r >> 6] >> (r & 63)) & 1) {
            tt = r;
            break;
          }
        int tb = tt >> 6;
        U bit = 1ull << (tt & 63);
        for (int t = i + 1; t < m && tmp[t].profit >= need; t++) {
          int r = tmp[t].id;
          if ((pool[r].kill.a[tb] & bit) && !(rw - pool[r].kill).size() &&
              compat(pool[j].p, pool[r].p) && compat(pool[l].p, pool[r].p)) {
            branch.push_back(j);
            check(l, r);
            branch.pop_back();
          }
        }
      }
    }
    return;
  }
  void cover(Mask w, int k) {
    ++visits[k];
    ++result.nodes;
    auto &a = todo[k];
    auto &tmp = temp[k];
    int n = w.size();
    if (!n)
      throw runtime_error("unchecked cover");
    if (k == 3)
      return tail3(w, a);

    int sum = n;
    int key = -1;
    if (k >= 4 && !edgeitems.empty()) {
      int fewest = 10000000;
      for (int i = 0; i < int(edgeitems.size()); i++)
        if ((edgeitems[i] & w).size()) {
          int c = 0;
          for (int t : a)
            if ((pool[t].kill & edgeitems[i]).size())
              c++;
          if (!c)
            return;
          if (c < fewest) {
            fewest = c;
            key = i;
          }
        }
      if (k <= 7 && fewest > 0)
        key = -1;
    }
    if (key != -1) {
      tmp.clear();
      sum = 1;
      // positive profit marks the edge. Zero-profit choices can still be needed
      // later.
      for (int j : a) {
        int profit = (pool[j].kill & edgeitems[key]).size() ? 1 : 0;
        // Any residual item suffices. Nonzero flag for symmetry.
        if (profit || (pool[j].kill & w).size())
          tmp.push_back({j, profit});
      }
    } else {

      if (a.size() > 20) {
        sum = k == 4 ? adjust(w, k, a, tmp) : optW(w, k, a, tmp);
        if (sum < 0)
          return;
      } else {
        int tot = 0;
        Mask hard{};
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

          t += 3 * (p.kill & hard).size();
          best = max(best, t);
          if (t > 0)
            tmp.push_back({j, t});
        }
        if (k * best < sum)
          return;
      }
    }
    auto &b = todo[k - 1];
    auto &flags = lex[k];
    bool use = k >= 4 && !sym[k].empty();
    auto &stable = sym[k - 1];
    stable.clear();
    vector<int> good;
    // Use only maps preserving the live gains and fixing the
    // earlier choices. Minimize the first maximum-gain index.
    if (use) {
      fill(flags.begin(), flags.end(), 0);
      for (auto [j, z] : tmp)
        flags[j] = z + 1;
      for (auto i : sym[k]) {
        auto &h = maps[i];
        bool ok = true;
        for (auto [j, z] : tmp)
          if (flags[h[j]] != z + 1) {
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

      if (k >= 5 && !geo.test(d, pool, branch, j))
        continue;
      stable.clear();
      if (k > 4)
        for (int i : good)
          if (maps[i][j] == j)
            stable.push_back(i);
      if (k == 7) {
        if (slot < 0)
          slot = take_next.fetch_add(1);
        if (slot != ordinal++)
          continue;
        slot = -1;
      }
      Mask left = w - pool[j].kill;
      if (!left.size()) {
        check(j);
        continue;
      }
      b.clear();
      auto &ok = friendsOf(j);
      // All others have gain <= z in these same weights.
      int cutoff = key == -1 ? max(1, sum - (k - 1) * z) : 0;
      for (auto [h, v] : tmp)
        if (v >= cutoff && (v < z || (v == z && h > j)) &&
            (ok[h / 64] >> (h & 63) & 1))
          b.push_back(h);
      if (k == 4) {
        int need = left.size();
        int m = 0;
        Mask uni;
        for (int i : b) {
          m = max(m, (pool[i].kill & left).size());
          for (int r = 0; r < 4; r++)
            uni.a[r] |= pool[i].kill.a[r];
        }
        if (3 * m < need || (left - uni).size())
          continue;
        if (!geo.test(d, pool, branch, j))
          continue;
      }
      branch.push_back(j);
      if (!b.empty())
        cover(left, k - 1);
      if (k == 7)
        fprintf(stderr, "done %d %d %d %lld %lld %lld %lld %lld\n", ordinal - 1,
                branch.front(), j, result.nodes, rc, found, visits[5],
                visits[4]);
      branch.pop_back();
    }
    return;
  }

  void compress() {
    Mask dead;
    vector<pair<int, int>> edges;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        if ((d.adjacent[i] & bit(j)) && i / 3 != j / 3) {
          edges.emplace_back(i, j);
          auto both = hit[bit(i)] & hit[bit(j)];
          for (int l = 0; l < 4; l++)
            dead.a[l] |= both.a[l];
        }
    if (edges.empty())
      return;
    int copies = min(4, int(dead.size() / edges.size()));
    if (copies < 1)
      throw runtime_error("copies");
    vector<Mask> items;
    Mask reuse = dead;
    for (auto [i, j] : edges) {
      Mask m;
      for (int u = 0; u < copies; u++) {
        int h = 0;
        while (!reuse.a[h])
          h++;
        auto x = reuse.a[h] & -reuse.a[h];
        reuse.a[h] ^= x;
        m.a[h] |= x;
      }
      items.push_back(m);
    }
    edgeitems = items;
    all = all - reuse;
    for (auto &c : pool) {
      unsigned shared = 0;
      for (int i = 0; i < 15; i++)
        for (auto m : c.p)
          if (m == d.adjacent[i])
            shared |= bit(i);
      c.kill = c.kill - dead;
      int n = 0;
      for (auto [i, j] : edges) {
        if (shared & (bit(i) | bit(j)))
          for (int l = 0; l < 4; l++)
            c.kill.a[l] |= items[n].a[l];
        n++;
      }
      c.count = c.kill.size();
    }
  }
  void begin() {
    seed(0, {});
    pool = std::move(shared);
    pool.insert(pool.end(), disjoint.begin(), disjoint.end());
    compress();
    order(pool);
    n = pool.size();
    len = (n + 63) / 64;

    if (!n)
      return;
    if (n > 30000)
      throw runtime_error("unexpected candidate count");
    incomp.resize(n);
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
    if (noedge()) {
      // A largest member must block >=31 words. Each of the two
      // possible counts gives one orbit under input and answer permutations.
      int large = 0, small = 0;
      for (auto &a : pool)
        if (a.count * K >= 243) {
          if (a.count == 50)
            large++;
          else if (a.count == 38)
            small++;
          else
            throw runtime_error("unexpected orbit");
        }
      if (large != 3645 || small != 4860)
        throw runtime_error("orbit count");
      for (int target : {50, 38}) {
        if (target * K < 243)
          continue;
        int j = 0;
        while (j < n && pool[j].count != target)
          j++;
        if (j >= n)
          throw runtime_error("orbit");
        maps.clear();
        sym[K].clear();
        autos(j);
        branch.push_back(j);
        sym[K - 1] = sym[K];
        todo[K - 1].clear();
        for (int i = j + 1; i < n; i++)
          if (compat(pool[j].p, pool[i].p))
            todo[K - 1].push_back(i);
        cover(all - pool[j].kill, K - 1);
        branch.pop_back();
      }
      return;
    }
    autos();
    for (int i = 0; i < n; i++)
      if (geo.test(d, pool, branch, i))
        todo[K].push_back(i);
    return cover(all, K);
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

#include <mutex>
int main(int argc, char **argv) {
  if (argc != 3)
    throw runtime_error("workers, diagram required");
  int workers = stoi(argv[1]), i = stoi(argv[2]);
  const auto diagrams = family();
  if (workers < 1 || workers > 64 || i <= 0 || i >= 7042 || diagrams[i].n != 15)
    throw runtime_error("range");
  int width = -1;
  mutex out;
  long long found = 0, rc = 0, nodes = 0;
  auto run = [&]() {
    vector<Mask> hit(1 << 15);
    Search m(diagrams[i], hit);
    auto z = m.run(false);
    if (!z.done || m.found != (long long)m.witness.size())
      throw runtime_error("incomplete");
    lock_guard<mutex> lock(out);
    if (width >= 0 && width != m.ordinal)
      throw runtime_error("order");
    width = m.ordinal;
    nodes += z.nodes - m.visits[7] - m.visits[8];
    found += m.found;
    rc += m.rc;
    for (auto line : m.witness) {
      vector<Pattern> ps;
      for (int j : line)
        ps.push_back(m.pool[j].p);
      sort(ps.begin(), ps.end());
      cout << "w " << i;
      for (auto t : ps)
        for (auto a : t)
          cout << " " << a;
      cout << endl;
    }
  };
  vector<thread> work;
  for (int l = 0; l < workers; l++)
    work.emplace_back(run);
  for (auto &w : work)
    w.join();
  if (width <= 0 || take_next.load() < width)
    throw runtime_error("partition");
  cout << "d " << i << " " << width << " " << nodes << " " << rc << " " << found
       << endl;
  cout << "end 1" << endl;
}