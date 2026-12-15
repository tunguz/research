// Regenerate the anchor formula both for proof generation and for proof checking.
#include "../../round65/paired/rup.hpp"
using Grid = vector<List>;
const Grid A = {{0, 1, 2}, {3, 4, 5, 6}, {7, 8, 9, 10}, {11, 12, 13, 14}};
const Grid B = {{0, 1}, {2, 3}, {4, 5}, {6, 7, 8, 9}};

struct Formula {
  int n = 0;
  Grid clauses;
  int var() { return ++n; }
  void add(List l) { clauses.push_back(l); }
  void lex(const List &l, const List &r) {
    assert(l.size() == r.size());
    int p = var();
    add({p});
    for (size_t i = 0; i < l.size(); ++i) {
      int q = var();
      add({-p, -l[i], r[i]});
      add({-p, l[i], r[i], q});
      add({-p, -l[i], -r[i], q});
      p = q;
    }
  }
  void rectangles(const Grid &e) {
    for (int i = 0; i < int(e.size()); ++i)
      for (int k = i+1; k < int(e.size()); ++k)
        for (int j = 0; j < int(e[0].size()); ++j)
          for (int l = j+1; l < int(e[0].size()); ++l)
            add({-e[i][j], -e[i][l], -e[k][j], -e[k][l]});
  }
  void side(const Grid &e, const Grid &g, const Grid &h, bool transpose, bool restricted) {
    for (const auto &r : e)
      for (const auto &u : h)
        if (u.size() == 4)
          add({-r[u[0]], -r[u[1]], -r[u[2]], -r[u[3]]});
    if (restricted) {
      auto strip = [&](const List &w) {
        List z;
        if (transpose) {
          for (int j = 0; j < int(e[0].size()); ++j)
            for (int i : w)
              z.push_back(e[i][j]);
        } else {
          for (int i : w)
            z.insert(z.end(), e[i].begin(), e[i].end());
        }
        return z;
      };
      for (const auto &w : g)
        for (size_t j = 1; j < w.size(); ++j)
          lex(e[w[j - 1]], e[w[j]]);
      for (int i = 1; i < 4; ++i)
        if (g[i].size() == g[i - 1].size())
          lex(strip(g[i - 1]), strip(g[i]));
    }
    for (int a : g[0])
      for (int b : g[1])
        for (int c : g[2])
          for (int d : g[3]) {
            List flags = {var(),var(),var(),var()};
            add(flags);
            for (int v = 0; v < 4; ++v)
              for (int j : h[v])
                add({-flags[v], e[a][j], e[b][j], e[c][j], e[d][j]});
          }
  }
  void build() {
    Grid e(15, List(10)), t(10, List(15));
    for (int i = 0; i < 15; ++i)
      for (int j = 0; j < 10; ++j)
        t[j][i] = e[i][j] = var();
    rectangles(e);
    side(e, A, B, false, true);
    side(t, B, A, true, true);
    // The anchor, added as row 15 below, hits all six marked slots.
    for (const auto &r : e)
      for (int i = 0; i < 6; ++i)
        for (int j = i+1; j < 6; ++j)
          add({-r[i], -r[j]});

    e.emplace_back();
    for (int i = 0; i < 10; ++i)
      e.back().push_back(var());
    for (int i = 0; i < 6; ++i)
      add({e[15][i]});
    Grid X = A, Y = B;
    X[0].push_back(15);
    for (int i = 0; i < 3; ++i) {
      List x, y;
      for (auto *z : {&x,&y}) {
        Y[i].push_back(e[0].size());
        for (auto &r : e) {
          r.push_back(var());
          z->push_back(r.back());
        }
      }
      lex(x,y);
    }
    t.assign(16, List(16));
    for (int i = 0; i < 16; ++i)
      for (int j = 0; j < 16; ++j)
        t[j][i] = e[i][j];
    rectangles(e);
    side(e, X, Y, false, false);
    side(t, Y, X, true, false);
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  Formula f;
  f.build();
  string task = argv[1];
  if (task == "generate") {
    for (const auto &c : f.clauses) {
      for (int l : c)
        cout << l << " ";
      cout << '\n';
    }
    return 0;
  }
  if (task != "verify")
    return 1;
  Checker proof(f.n);
  for (const auto &c : f.clauses)
    proof.install(c, true);
  return proof.check("three double hits");
}
