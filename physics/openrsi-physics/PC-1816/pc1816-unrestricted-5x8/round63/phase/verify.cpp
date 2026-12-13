#include "search.hpp"
using Grid = vector<List>;
struct Test : Solver {
  void lex(List a, List b) {
    int q = var();
    add({q});
    for (int i = 0; i < int(a.size()); i++) {
      int l = a[i], r = b[i];
      add({-q, -l, r});
      int t = var();
      add({-q, l, r, t});
      add({-q, -l, -r, t});
      q = t;
    }
  }
  void rules(Grid A, Grid B, Grid E, List u, bool transpose) {
    // An input lists its three plane rays first and its axis (if kept) last.
    // Assign the first outgoing trine labels in target order.
    List src(4, -1), cnt(4);
    for (int j = 0; j < int(u.size()); j++) {
      int i = u[j];
      src[j] = A[i][cnt[i]++];
      assert(cnt[i] <= 3);
    }
    for (int i = 0; i < 4; i++)
      for (int t = cnt[i] + 1; t < 3; t++)
        lex(E[A[i][t - 1]], E[A[i][t]]);
    // Sort the unused trine labels, then untouched input groups.
    int old = -1;
    for (int i = 0; i < 4; i++)
      if (A[i].size() == 3 && !cnt[i]) {
        if (old >= 0) {
          if (!transpose)
            lex(E[A[old][0]], E[A[i][0]]);
          else {
            List l, r;
            for (int j = 0; j < int(E[0].size()); j++)
              for (int k = 0; k < 3; k++) {
                l.push_back(E[A[old][k]][j]);
                r.push_back(E[A[i][k]][j]);
              }
            lex(l, r);
          }
        }
        old = i;
      }
    // Positive frame cancellation forbids exactly two trine hits.
    for (int y = 0; y < 4; y++) {
      auto &g = B[y];
      for (int i = 0; i < int(E.size()); i++) {
        auto &r = E[i];
        if (i == src[y]) {
          for (int k = 0; k < 3; k++)
            add({r[g[k]]});
          add({-r[g[3]]});
        } else
          for (int h = 0; h < 3; h++)
            for (int k = 0; k < h; k++)
              add({-r[g[h]], -r[g[k]]});
      }
    }
    // Every word needs a blocker.
    for (int a : A[0])
      for (int b : A[1])
        for (int c : A[2])
          for (int d : A[3]) {
            List block;
            for (auto &g : B) {
              int p = var();
              block.push_back(p);
              for (int j : g)
                add({-p, E[a][j], E[b][j], E[c][j], E[d][j]});
            }
            add(block);
          }
  }
  int run(List u, List v, int limit = 400000) {
    Grid A(4), B(4);
    int m = 0, n = 0;
    for (int i = 0; i < 4; i++) {
      for (int k = 0; k < 3 + (i < int(v.size())); k++)
        A[i].push_back(m++);
      for (int k = 0; k < 3 + (i < int(u.size())); k++)
        B[i].push_back(n++);
    }
    Grid E(m, List(n)), F(n, List(m));
    for (int i = 0; i < m; i++)
      for (int j = 0; j < n; j++)
        F[j][i] = E[i][j] = var();
    // Two same-side positions share at most one hit.
    for (int i = 0; i < m; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < n; k++)
          for (int l = 0; l < k; l++)
            add({-E[i][k], -E[i][l], -E[j][k], -E[j][l]});
    rules(A, B, E, u, false);
    rules(B, A, F, v, true);
    int res = solve(limit);
    for (int k : u)
      cout << k;
    cout << " / ";
    for (int k : v)
      cout << k;
    cout << " " << res << " " << conflicts << endl;
    return res;
  }
};

int main() {
  // Positive and negative controls for the implication engine.
  Solver q;
  int a = q.var(), b = q.var();
  q.add({-a, b});
  q.add({a, b});
  q.add({a, -b});
  Solver p = q;
  p.add({-a, -b});
  assert(q.solve(1000) == 1 && p.solve(1000) == 0);
  cout << "trine sources (Alice / Bob), status (0 means refuted), conflicts"
       << endl;
  for (List s : vector<List>{{},
                             {0},
                             {0, 1},
                             {0, 0},
                             {0, 0, 0},
                             {0, 0, 1},
                             {0, 1, 2},
                             {0, 0, 0, 1},
                             {0, 0, 1, 1},
                             {0, 0, 1, 2},
                             {0, 1, 2, 3}})
    assert(Test().run(s, {}) == 0);
  for (auto st : vector<pair<List, List>>{{{0}, {0}}, {{0}, {1}}, {{1}, {1}}})
    assert(Test().run(st.first, st.second) == 0);
  for (auto st : vector<pair<List, List>>{
           {{0, 1}, {0}},
           {{0, 0}, {0}},
           {{0, 0}, {2}},
           {{0, 1}, {1}},
           {{0, 1}, {2}},
           {{1, 1}, {0}},
           {{1, 1}, {2}},
           {{1, 2}, {0}},
           {{1, 2}, {2}},
       })
    assert(Test().run(st.first, st.second) == 0);
  cout << "PASS both directions and at least four forced replies from trines"
       << endl;
}
