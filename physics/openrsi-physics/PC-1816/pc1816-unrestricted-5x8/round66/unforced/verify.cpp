// The solver checks the resolution steps used by its CDCL search.
#include "../../round64/unit/search.hpp"

using Grid = vector<List>;
using Mask = unsigned;
const Grid A = {{0, 1, 2}, {3, 4, 5, 6}, {7, 8, 9, 10}, {11, 12, 13, 14}};
const Grid B = {{0, 1}, {2, 3}, {4, 5}, {6, 7, 8, 9}};

struct Check : Solver {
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

  void side(const Grid &e, const Grid &g, const Grid &h, bool transpose) {
    for (const auto &r : e) {
      for (const auto &u : h) {
        if (transpose) { // Bob cannot hit three slots in one Alice input.
          for (int a : u)
            for (int b : u)
              for (int c : u)
                if (a < b && b < c)
                  add({-r[a], -r[b], -r[c]});
        } else if (u.size() == 4)
          add({-r[u[0]], -r[u[1]], -r[u[2]], -r[u[3]]});
      }
    }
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
    for (int i = 0; i < 4; ++i) {
      for (size_t j = 1; j < g[i].size(); ++j)
        lex(e[g[i][j - 1]], e[g[i][j]]);
      if (i && g[i].size() == g[i - 1].size())
        lex(strip(g[i - 1]), strip(g[i]));
    }
    for (int a : g[0])
      for (int b : g[1])
        for (int c : g[2])
          for (int d : g[3]) {
            List flags;
            for (const auto &u : h) {
              int p = var();
              flags.push_back(p);
              for (int j : u)
                add({-p, e[a][j], e[b][j], e[c][j], e[d][j]});
            }
            add(flags);
          }
  }

  void build() {
    Grid e(15, List(10)), t(10, List(15));
    for (int i = 0; i < 15; ++i)
      for (int j = 0; j < 10; ++j)
        t[j][i] = e[i][j] = var();
    for (int i = 0; i < 15; ++i)
      for (int k = 0; k < i; ++k)
        for (int j = 0; j < 10; ++j)
          for (int l = 0; l < j; ++l)
            add({-e[i][j], -e[i][l], -e[k][j], -e[k][l]});
    side(e, A, B, false);
    side(t, B, A, true);
    // The removed anchor hits Bob slots 0 through 5.
    for (const auto &r : e)
      for (int i = 0; i < 6; ++i)
        for (int j = 0; j < i; ++j)
          add({-r[i], -r[j]});
    for (int i = 0; i < 6; ++i)
      for (int a : A[0])
        for (int b : A[0])
          if (a < b)
            add({-e[a][i], -e[b][i]});

    // Orthogonality of two steered rays in the anchor plane.
    int D[6][6] = {};
    for (int i = 0; i < 6; ++i)
      for (int j = 0; j < i; ++j) {
        int p = D[i][j] = D[j][i] = var();
        for (const auto &g : A) {
          // Select one of the two witnesses at each covered slot.
          int m = g.size();
          for (int skip = -1; skip < m; ++skip) {
            int size = m - (skip >= 0);
            for (int bits = 0; bits < (1 << size); ++bits) {
              List c;
              if (skip < 0)
                c = {p};
              else
                c = {-p, e[g[skip]][i], e[g[skip]][j]};
              int pos = 0;
              for (int k = 0; k < m; ++k)
                if (k != skip)
                  c.push_back(-e[g[k]][(bits >> pos++) & 1 ? i : j]);
              add(c);
            }
          }
        }
      }
    for (int i = 0; i < 6; ++i)
      for (int j = 0; j < 6; ++j)
        for (int k = 0; k < j; ++k)
          if (j != i && k != i)
            add({-D[i][j], -D[i][k]});
  }
};

int main() {
  Check f;
  f.build();
  cout << f.n << " variables, " << f.clauses.size() << " clauses" << endl;
  int result = f.solve(2000000);
  cout << "conflicts " << f.conflicts << " result " << result << endl;
  if (result)
    return 1;
  cout << "PASS no three double hits against the indicated Bob lists" << endl;
}
