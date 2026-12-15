// Exact support checker. The search uses checked resolution and unit
// propagation.
#include "../../round64/unit/search.hpp"
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int n, m, cases = 0;
  long long total = 0;
  while (cin >> n >> m) {
    assert(n > 0 && m > 0);
    Solver s;
    s.mode = 2;
    for (int i = 0; i < n; i++)
      s.var();
    for (int i = 0; i < m; i++) {
      int j;
      List r;
      while (cin >> j && j) {
        assert(j >= -n && j <= n);
        r.push_back(j);
      }
      assert(cin && !r.empty());
      s.add(r);
    }
    int result = s.solve(500000);
    cout << "Profile " << ++cases << " conflicts " << s.conflicts << " result "
         << result << endl;
    assert(result == 0);
    total += s.conflicts;
  }
  assert(cin.eof() && cases == 14);
  cout << "PASS " << cases << " profiles with " << total << " conflicts"
       << endl;
}
