// Relabel ordinary triples and private pairs separately. The X slot stays
// pinned.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using U = unsigned;
using V = vector<U>;
using G = vector<V>;
int idx(U m) { return __builtin_ctz(m); }
struct Canon {
  int k;
  G g;
  G norm() {
    vector<int> c(16, 0);
    c[9] = 1;
    for (int i = 10; i < 16; i++)
      c[i] = 2;
    // A few rounds of invariant signatures suffice for reducing labelling
    // multiplicities.
    for (int step = 0; step < 3; step++) {
      vector<vector<vector<int>>> tag(16);
      for (int i = 0; i < 16; i++) {
        int j = i / 3 * 3,
            a = i < 9    ? c[j + (i + 1) % 3]
                : i == 9 ? c[9]
                         : c[i ^ 1],
            b = i < 9 ? c[j + (i + 2) % 3] : c[9];
        tag[i].push_back({c[i], min(a, b), max(a, b)});
      }
      for (auto &h : g) {
        vector<int> d;
        for (auto v : h) {
          int a = 0, b = 0;
          for (U z = v & 65535; z; z &= z - 1)
            a = b, b = c[idx(z)] + 1;
          d.push_back(min(a, b) + 20 * max(a, b) + (v & 65536));
        }
        auto code = d;
        sort(code.begin(), code.end());
        for (int i = 0; i < (int)h.size(); i++)
          for (U z = h[i] & 65535; z; z &= z - 1) {
            auto &t = tag[idx(z)];
            t.push_back({d[i]});
            t.back().insert(t.back().end(), code.begin(), code.end());
          }
      }
      vector<int> order(16), next(16);
      for (int i = 0; i < 16; i++) {
        order[i] = i;
        sort(tag[i].begin() + 1, tag[i].end());
      }
      sort(order.begin(), order.end(),
           [&](int i, int j) { return tag[i] < tag[j]; });
      int l = 0;
      for (int i = 0; i < 16; i++) {
        if (i && tag[order[i]] != tag[order[i - 1]])
          l++;
        next[order[i]] = l;
      }
      if (next == c)
        break;
      c = next;
    }
    U relabel[16]{};
    relabel[9] = 512;
    for (int side = 0; side < 2; side++) {
      vector<vector<pair<int, int>>> blocks;
      int start = side ? 10 : 0, len = side ? 2 : 3,
          end = side ? 10 + 2 * (5 - k / 3) : k;
      for (int i = start; i < end; i += len) {
        vector<pair<int, int>> row;
        for (int j = i; j < i + len; j++)
          row.push_back({c[j], j});
        sort(row.begin(), row.end());
        blocks.push_back(row);
      }
      sort(blocks.begin(), blocks.end());
      int p = start;
      for (auto &h : blocks)
        for (auto [a, i] : h)
          relabel[i] = 1u << p++;
    }
    G h = g;
    for (auto &a : h) {
      for (auto &b : a) {
        U m = b & 65536;
        for (U z = b & 65535; z; z &= z - 1)
          m |= relabel[idx(z)];
        b = m;
      }
      sort(a.begin(), a.end());
    }
    sort(h.begin(), h.end());
    return h;
  }
};
int main(int argc, char **argv) {
  int k = 3 * stoi(argv[1]);
  set<G> out;
  for (string line; getline(cin, line);) {
    istringstream in(line);
    U x;
    Canon c;
    c.k = k;
    V a;
    while (in >> x) {
      if (x)
        a.push_back(x);
      else {
        c.g.push_back(a);
        a.clear();
      }
    }
    out.insert(c.norm());
  }
  for (auto &h : out) {
    for (auto &v : h) {
      for (auto z : v)
        cout << z << ' ';
      cout << "0 ";
    }
    cout << '\n';
  }
}
