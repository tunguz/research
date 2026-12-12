// Check potential extra copies and distinct answers one at a time.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;
using U = uint32_t;
int wt(U x) { return __builtin_popcount(x); }
int ix(U x) { return __builtin_ctz(x); }
U low(U x) { return x & -x; }
struct Solver {
  int n = 0, d = 0;
  U A[5]{}, hits[15]{}, B[10]{}, solo = 0, all = 0, used = 0;
  U scratch[11][81]{};
  U words[81]{};
  int count = 0;
  void parse(const string &s) {
    istringstream in(s);
    in >> n;
    for (auto &v : A)
      in >> v;
    for (int i = 0; i < n; i++) {
      in >> hits[i];
      solo ^= hits[i];
      all |= hits[i];
    }
    U z;
    while (in >> z) {
      B[d++] = z;
      used |= z;
    }
  }
  void prep(int index) {
    U tmp[81];
    int k = 1;
    tmp[0] = 0;
    for (int j = 0; j < 5; j++)
      if (j != index) {
        int l = 3;
        for (U m = A[j]; m; m &= m - 1) {
          --l;
          for (int i = 0; i < k; i++)
            tmp[l * k + i] = tmp[i] | hits[ix(m)];
        }
        if (l)
          throw logic_error("triple");
        k *= 3;
      }
    count = 0;
    for (int i = 0; i < k; i++) {
      U t = tmp[i];
      bool done = false;
      for (int j = 0; j < d; j++)
        if (!(B[j] & ~t)) {
          done = true;
          break;
        }
      if (!done)
        words[count++] = t;
    }
  }
  bool cover(int depth, int k) {
    if (!k)
      return true;
    U *src = scratch[depth], *dst = scratch[depth + 1];
    U p = src[0];
    for (int i = 1; i < k; i++)
      if (wt(src[i]) < wt(p))
        p = src[i];
    for (U v = p; v; v = (v - 1) & p)
      if (wt(v) == 3) {
        int j = 0;
        for (int i = 0; i < k; i++) {
          U z = src[i];
          if (!(v & ~z))
            continue;
          z &= ~v;
          if (wt(z) < 3) {
            j = -1;
            break;
          }
          dst[j++] = z;
        }
        if (j >= 0 && cover(depth + 1, j))
          return true;
      }
    return false;
  }
  // 0 impossible, 1 already covered, 2 additional groups might suffice.
  int test(U v) {
    U *out = scratch[0];
    int k = 0;
    for (int i = 0; i < count; i++) {
      U m = words[i] | v;
      bool done = false;
      if (v & used)
        for (int j = 0; j < d; j++)
          if (!(B[j] & ~m)) {
            done = true;
            break;
          }
      if (done)
        continue;
      U z = m & ~used;
      if (wt(z) < 3)
        return 0;
      out[k++] = z;
    }
    if (!k)
      return 1;
    return cover(0, k) ? 2 : 0;
  }
  void process() {
    for (int i = 0; i < 5; i++) {
      if (i)
        cout << " ;";
      prep(i);
      U yes = 0, no = 0;
      for (int j = 0; j < n; j++)
        if (!(A[i] >> j & 1)) {
          int t = test(hits[j]);
          if (t == 1)
            yes |= 1u << j;
          if (t == 2)
            no |= 1u << j;
        }
      cout << ' ' << yes << ' ' << no;
      // For a fresh answer choose at most two singleton positions
      // that do not hit the same retained row. Append unused capacity.
      U h = all + 1;
      for (U m = solo;; m &= m - 1) {
        for (U q = m & (m - 1);; q &= q - 1) {
          U v = low(m) | low(q);
          if (find(hits, hits + n, v) == hits + n) {
            int t = test(v | ((1u << (2 - wt(v))) - 1) * h);
            if (t)
              cout << ' ' << (t == 2 ? -1 - int(v) : int(v));
          }
          if (!q)
            break;
        }
        if (!m)
          break;
      }
    }
    cout << '\n';
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  string s;
  while (getline(cin, s)) {
    Solver z;
    z.parse(s);
    z.process();
  }
}
