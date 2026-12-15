// A star has four selected plane slots and the receiving axis.
// Costs for one Alice group are encoded as pairs + 8 * triples.
#include "../../round61/count/systems.hpp"
#include <map>
#ifdef NDEBUG
#error "enable assertions"
#endif
using A = array<int, 4>;
using Board = array<A, 4>;
using Table = map<A, int>;

int charge(int n) {
  assert(0 <= n && n <= 3);
  return n * (n - 1) / 2 + 8 * (n == 3);
}
int perm(const Board &d) {
  auto pair = [&](int i, int j, int k) {
    return d[i][j] * d[i + 1][k] + d[i][k] * d[i + 1][j];
  };
  return pair(0, 0, 1) * pair(2, 2, 3) + pair(0, 2, 3) * pair(2, 0, 1) +
         pair(0, 0, 2) * pair(2, 1, 3) + pair(0, 1, 3) * pair(2, 0, 2) +
         pair(0, 0, 3) * pair(2, 1, 2) + pair(0, 1, 2) * pair(2, 0, 3);
}

struct Scores {
  A sizes;
  int D, C;
  Table stars, ordinary;
  // d counts answers hitting each plane slot. For each such slot choose
  // up to one of those answers to mark as also hitting the axis.
  void mark(Board &d, A &axis, A &cost, int base, int column) {
    if (column == 4) {
      int score = base - D * perm(d);
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < i; j++)
          score -= C * axis[i] * axis[j];
      stars[cost] = max(stars[cost], score);
      return;
    }
    mark(d, axis, cost, base, column + 1);
    for (int i = 0; i < 4; i++)
      if (d[i][column] && axis[i] < 3) {
        d[i][column]--;
        cost[i] += axis[i]++;
        mark(d, axis, cost, base, column + 1);
        cost[i] -= --axis[i];
        d[i][column]++;
      }
  }
  void star() {
    stars[A{}] = 0;
    vector<A> opts[5];
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++)
        for (int c = 0; c < 4; c++)
          for (int d = 0; d < 4; d++) {
            int n = a + b + c + d;
            if (!n || n > 4)
              continue;
            if (n <= 3 && max({a, b, c, d}) <= 2)
              opts[3].push_back({a, b, c, d});
            opts[4].push_back({a, b, c, d});
          }
    for (auto a : opts[sizes[0]])
      if (is_sorted(a.begin(), a.end()))
        for (auto b : opts[sizes[1]])
          for (auto c : opts[sizes[2]])
            for (auto e : opts[sizes[3]]) {
              Board d = {a, b, c, e};
              int base = D * perm(d);
              if (!base)
                continue;
              A cost = {}, axis = {};
              for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++) {
                  cost[i] += charge(d[i][j]);
                  for (int k = 0; k < i; k++)
                    base -= C * d[i][j] * d[k][j];
                }
              if (base > 0)
                mark(d, axis, cost, base, 0);
            }
  }

  // For an ordinary input, fix every mask of size two or three, then
  // append all multisets of singleton masks and empty rows in each group.
  struct Choice {
    int n, used, price, m[5], degree[5];
  };
  vector<Choice> opts[4];
  void fill(int i, Choice &v, int pos, int j0) {
    opts[i].push_back(v);
    if (pos == v.n)
      return;
    for (int j = j0; j < 5; ++j)
      if (v.degree[j] < v.n - 1) {
        int delta = charge(v.degree[j] + 1) - charge(v.degree[j]);
        v.m[pos] = 1 << j;
        v.price += delta;
        ++v.degree[j];
        fill(i, v, pos + 1, j);
        --v.degree[j];
        v.price -= delta;
        v.m[pos] = 0;
      }
  }
  void operator()(array<Group, 4> s) {
    for (auto g : s)
      for (int m : g.m)
        if (pc(m) > 3)
          return;
    A lengths = sizes;
    do {
      array<Choice, 4> choices{};
      bool ok = true;
      for (int i = 0; i < 4; i++) {
        auto &v = choices[i];
        v.n = lengths[i];
        v.used = s[i].n;
        if (v.used > v.n)
          ok = false;
        for (int j = 0; j < 5; j++) {
          v.m[j] = s[i].m[j];
          v.degree[j] = s[i].d[j];
          if (v.degree[j] >= v.n)
            ok = false;
          else
            v.price += charge(v.degree[j]);
        }
      }
      if (!ok)
        continue;
      A ord = {0, 1, 2, 3};
      for (int i = 0; i < 4; i++) {
        opts[i].clear();
        fill(i, choices[i], choices[i].used, 0);
      }
      sort(ord.begin(), ord.end(),
           [&](int i, int j) { return opts[i].size() < opts[j].size(); });
      // Map the groups back to the sorted length pattern.
      A label = {0, 1, 2, 3};
      stable_sort(label.begin(), label.end(),
                  [&](int i, int j) { return lengths[i] < lengths[j]; });
      A orig;
      for (int i = 0; i < 4; i++)
        orig[label[i]] = i;
      for (auto &a : opts[ord[0]])
        for (auto &b : opts[ord[1]]) {
          int H[32] = {};
          for (int i = 0; i < a.n; i++)
            for (int j = 0; j < b.n; j++)
              H[a.m[i] | b.m[j]]++;
          for (int k = 1; k < 32; k *= 2)
            for (int z = 0; z < 32; z++)
              if (!(z & k))
                H[z] += H[z | k];
          // H[z] now counts pairs covering at least z.
          for (auto &d : opts[ord[2]]) {
            int pre = 0, T[5];
            for (int j = 0; j < 5; j++) {
              pre += a.degree[j] * b.degree[j] +
                     (a.degree[j] + b.degree[j]) * d.degree[j];
              T[j] = a.degree[j] + b.degree[j] + d.degree[j];
            }
            int h[32] = {};
            for (int z = 0; z < 32; z++)
              for (int i = 0; i < d.n; i++)
                h[z] += H[31 ^ (z | d.m[i])];
            int vals[15] = {};
            for (auto &e : opts[ord[3]]) {
              int n = 0;
              for (int i = 0; i < e.n; i++)
                n += h[e.m[i]];
              int cr = pre;
              for (int j = 0; j < 5; j++)
                cr += T[j] * e.degree[j];
              assert(e.price < 15);
              vals[e.price] = max(vals[e.price], D * n - C * cr);
            }
            A key;
            key[orig[ord[0]]] = a.price;
            key[orig[ord[1]]] = b.price;
            key[orig[ord[2]]] = d.price;
            for (int i = 0; i < 15; i++)
              if (vals[i]) {
                key[orig[ord[3]]] = i;
                ordinary[key] = max(ordinary[key], vals[i]);
              }
          }
        }
    } while (next_permutation(lengths.begin(), lengths.end()));
  }
  void verify(int target) {
    int words = 1, cross = 0;
    A budget;
    for (int i = 0; i < 4; i++) {
      words *= sizes[i];
      budget[i] = sizes[i] * (sizes[i] - 1) / 2;
      for (int j = 0; j < i; j++)
        cross += sizes[i] * sizes[j];
    }
    star();
    int k = count(sizes.begin(), sizes.end(), 3);
    Table other;
    if (k < 4) {
      Systems<5> S;
      for (auto &g : S.representatives)
        S.run(*this, g);
      other[A{}] = 0;
      // Restore every ordering among groups of equal length.
      for (auto [key, v] : ordinary) {
        A p = {0, 1, 2, 3};
        do {
          A a;
          bool ok = true;
          for (int i = 0; i < 4; i++) {
            a[i] = key[p[i]];
            ok &= sizes[i] == sizes[p[i]];
          }
          if (ok)
            other[a] = max(other[a], v);
        } while (next_permutation(p.begin(), p.end()));
      }
    }
    Table start;
    start[A{}] = 0;
    for (int step = 0; step < 4; step++) {
      Table next;
      for (auto [x, v] : start)
        for (auto [z, w] : (step < k ? stars : other)) {
          bool ok = true;
          A a = x;
          for (int i = 0; i < 4; i++) {
            a[i] += z[i];
            ok &= a[i] < 16 && ((x[i] % 8) + (z[i] % 8)) <= budget[i];
          }
          if (ok)
            next[a] = max(next[a], v + w);
        }
      start.swap(next);
    }
    int res = 0;
    for (auto [x, v] : start)
      res = max(res, v);
    for (int i : sizes)
      cout << i;
    cout << " upper " << res << " < required " << D * words - C * cross << endl;
    assert(res == target && res < D * words - C * cross);
  }
  Scores(A m, int d, int c) : sizes(m), D(d), C(c) {}
};
int main() {
  Scores({3, 3, 3, 3}, 1, 0).verify(70);
  Scores({3, 3, 3, 4}, 1, 0).verify(102);
  Scores({3, 3, 4, 4}, 5, 2).verify(558);
}
