#include "rup.hpp"
using Grid = vector<List>;
struct Formula {
  int n = 0;
  Grid clauses;
  int var() { return ++n; }
  void add(List c) { clauses.push_back(c); }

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
  void rules(Grid A, Grid B, Grid E, List u, bool transpose, int rec) {
    // An input lists its three plane rays first and its axis last.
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
      if (i >= rec && !cnt[i]) {
        if (old >= 0) {
          if (!transpose)
            lex(E[A[old][0]], E[A[i][0]]);
          else {
            List l, r;
            for (int j = 0; j < int(E[0].size()); j++)
              for (int k = 0; k < 4; k++) {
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
        // An axis-to-axis arrow remains possible only at free endpoints.
        if (i % 4 == 3 && i >= 4 * int(rec) && y >= int(u.size())) {
          for (int a = 0; a < 3; a++)
            add({-r[g[(a + 1) % 3]], -r[g[(a + 2) % 3]], r[g[a]]});
          add({-r[g[0]], -r[g[1]], -r[g[3]]});
        } else if (i == src[y]) {
          for (int k = 0; k < 3; k++)
            add({r[g[k]]});
          add({-r[g[3]]});
        } else
          for (int h = 0; h < 3; h++)
            for (int k = 0; k < h; k++)
              add({-r[g[h]], -r[g[k]]});
      }
    }
    // Common G on all forced pairs.
    for (int j = 0; j < (int)u.size(); j++)
      for (int k = 0; k < j; k++) {
        int a = E[src[j]][B[k][3]], b = E[src[k]][B[j][3]];
        add({-a, b});
        add({-b, a});
      }

    // The two rows are orthogonal in the shared Gram. If each hits
    // one plane slot, their nonzero plane projections have nonzero
    // inner product, including when the two slots coincide.
    for (int y = 0; y < (int)u.size(); y++) {
      auto p = src[y];
      for (int z = 0; z < (int)u.size(); z++)
        if (z != y) {
          auto &g = B[z];
          for (int i = 0; i < (int)E.size(); i++)
            if (i != p && i != src[z])
              for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++) {
                  add({-E[i][B[y][3]], -E[i][g[a]], -E[p][g[b]], -E[p][g[3]]});
                  add({-E[i][B[y][3]], -E[i][g[a]], -E[p][g[b]], -E[i][g[3]]});
                }
        }
    }
    // Every word needs a blocker. Without its source a receiving input
    // needs at least three of the four rows to hit its plane.
    for (int a : A[0])
      for (int b : A[1])
        for (int c : A[2])
          for (int d : A[3]) {
            List block;
            for (int y = 0; y < 4; y++) {
              auto &g = B[y];
              int p = var();
              block.push_back(p);
              if (y < int(u.size()) && src[y] != a && src[y] != b &&
                  src[y] != c && src[y] != d) {
                List w = {a, b, c, d};
                for (int i : w)
                  for (int k : w)
                    if (i < k) {
                      add({-p, E[i][g[0]], E[i][g[1]], E[i][g[2]], E[k][g[0]],
                           E[k][g[1]], E[k][g[2]]});
                    }
              }
              for (int j : g)
                add({-p, E[a][j], E[b][j], E[c][j], E[d][j]});
            }
            add(block);
          }
  }
  void build(List u, List v) {
    Grid A(4), B(4);
    int m = 0, n = 0;
    for (int i = 0; i < 4; i++) {
      for (int k = 0; k < 4; k++)
        A[i].push_back(m++);
      for (int k = 0; k < 4; k++)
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

    List pa, pb, ca(4), cb(4);
    for (int g : u)
      pa.push_back(A[g][ca[g]++]);
    for (int g : v)
      pb.push_back(B[g][cb[g]++]);
    for (int x = 0; x < (int)v.size(); x++)
      for (int y = 0; y < (int)u.size(); y++) {
        // determinant propagation
        if (u[y] != x && v[x] != y)
          for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
              add({-E[pa[y]][pb[x]], -E[A[x][i]][B[y][j]]});
      }
    for (auto &G : {E, F})
      for (auto &row : G)
        for (int i = 0; i < 16; i++) {
          List c;
          for (int j = 0; j < 16; j++)
            if (i != j)
              c.push_back(row[j]);
          add(c);
        }
    rules(A, B, E, u, false, v.size());
    rules(B, A, F, v, true, u.size());
    // Mixed paired source words
    List X, Y;
    for (int x = 0; x < (int)v.size(); x++)
      if (u[v[x]] == x) {
        X.push_back(x);
        Y.push_back(v[x]);
      }
    int N = X.size();
    for (int w = 0; w < (1 << N); w++) {
      List part;
      for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
          if (i != j) {
            int a = (w >> i & 1) ? pa[Y[i]] : A[X[i]][3];
            int b = (w >> j & 1) ? B[Y[j]][3] : pb[X[j]];
            part.push_back(E[a][b]);
          }
      if (N == 4)
        add(part);
      if (N == 3) {
        Grid lhs, rhs;
        for (int x = 0; x < 4; x++)
          if (find(X.begin(), X.end(), x) == X.end())
            for (int a : A[x]) {
              List lit;
              for (int j = 0; j < N; j++) {
                int b = (w >> j & 1) ? B[Y[j]][3] : pb[X[j]];
                lit.push_back(E[a][b]);
              }
              lhs.push_back(lit);
            }
        for (int y = 0; y < 4; y++)
          if (find(Y.begin(), Y.end(), y) == Y.end())
            for (int b : B[y]) {
              List lit;
              for (int i = 0; i < N; i++) {
                int a = (w >> i & 1) ? pa[Y[i]] : A[X[i]][3];
                lit.push_back(E[a][b]);
              }
              rhs.push_back(lit);
            }
        int z = 0;
        for (int a : A[6 - X[0] - X[1] - X[2]]) {
          int t = 0;
          for (int b : B[6 - Y[0] - Y[1] - Y[2]]) {
            List lit = part;
            for (int e : lhs[z])
              lit.push_back(e);
            for (int e : rhs[t])
              lit.push_back(e);
            lit.push_back(E[a][b]);
            add(lit);
            t++;
          }
          z++;
        }
      }
    }

    // The word of all four sources requires a cross hit on a receiving
    // axis. Paired input permutations put such a hit at source 1, axis 0.
    if (N == 4) {
      assert(u == v);
      add({E[pa[1]][B[0][3]]});
    }
  }
};

int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  if (argc != 3)
    return 1;
  const vector<string> profiles = {"01/01", "012/01", "012/012", "0012/023",
                                   "0123/0123"};
  string key = argv[1];
  if (find(profiles.begin(), profiles.end(), key) == profiles.end())
    return 1;
  List u, v;
  bool right = false;
  for (char c : key)
    if (c == '/')
      right = true;
    else
      (right ? v : u).push_back(c - '0');
  Formula f;
  f.build(u, v);
  string task = argv[2];
  if (task == "generate") {
    for (auto &c : f.clauses) {
      for (int l : c)
        cout << l << " ";
      cout << '\n';
    }
    return 0;
  }
  if (task != "verify")
    return 1;
  Checker proof(f.n);
  for (auto &c : f.clauses)
    proof.install(c, true);
  return proof.check(key);
}
