// Standalone checking of the remaining 8x8 extensions via the Round 64 CDCL
// core.
#include "../unit/search.hpp"
int main() {
  int tag, n, m;
  while (cin >> tag >> n >> m) {
    Solver s;
    s.n = n;
    for (int i = 0; i < m; i++) {
      List clause;
      for (;;) {
        int x;
        assert((cin >> x) && x >= -n && x <= n);
        if (!x)
          break;
        clause.push_back(x);
      }
      assert(!clause.empty());
      s.add(clause);
    }
    int result = s.solve(3000000);
    cout << "case " << tag << " status " << result << " conflicts "
         << s.conflicts << endl;
    assert(result == 0);
  }
}
