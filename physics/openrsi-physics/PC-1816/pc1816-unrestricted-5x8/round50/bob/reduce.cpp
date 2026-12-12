#include "canon.hpp"
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  set<Key> done;
  Graph g;
  while (cin >> g.a[0]) {
    for (int i = 1; i < 15; i++)
      if (!(cin >> g.a[i]))
        return 1;
    if (done.insert(g.canon()).second) {
      for (auto z : g.a)
        cout << z << ' ';
      cout << '\n';
    }
  }
}
