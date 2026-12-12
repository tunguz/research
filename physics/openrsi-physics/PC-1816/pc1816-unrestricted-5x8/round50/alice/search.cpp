// Degree-two projections for two repeated Alice directions.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
int wt(U x) { return __builtin_popcount(x); }
int idx(U x) { return __builtin_ctz(x); }
struct Solver {
  // a and b are selected multiplicities. c counts their common triples.
  int a, b, c, n;
  int X = 0, Y = 0, need[7]{};
  uint64_t labels = 0, graphs = 0, nodes = 0, dead = 0, good = 0;
  string w;
  vector<int> shape;
  U adj[15]{}, home[5]{}, chosen[10]{}, masks[10][250]{}, cycles[5]{};
  int nc = 0;
  // PX[0] uses all x triples. PX[i+1] omits the triple at position i.
  U PX[6]{}, PY = 0;
  bool collision(U mask) {
    U used = 0;
    for (U z = mask; z; z &= z - 1) {
      U h = adj[idx(z)];
      if (used & h)
        return true;
      used |= h;
    }
    return false;
  }
  bool matching(U mask, U *zero) {
    for (U z = mask; z; z &= z - 1)
      if (wt(mask & zero[idx(z)]) > 1)
        return false;
    return true;
  }
  // A blocking pair gives a G-orthogonality. Check all forced pairs
  // against unique nonzero terms, rectangles and the private planes.
  void emit(int d) {
    ++dead;
    U zero[15]{};
    for (int i = 0; i < n; i++)
      for (int j = 0; j <= i; j++) {
        U together = adj[i] | adj[j];
        bool force = false, nonzero = false;
        for (int k = 0; k < d; k++) {
          U p = chosen[k] & ~together;
          force |= (!p);
          nonzero |= (wt(p) == 1);
        }
        if (force && nonzero)
          return;
        if (force) {
          zero[i] |= 1u << j;
          zero[j] |= 1u << i;
        }
      }
    for (int i = 0; i < n; i++) {
      for (int j = 0; j < i; j++)
        if (wt(zero[i] & zero[j]) >= 2)
          return;
    }
    if (!matching(PY, zero))
      return;
    int allowed = 0;
    for (int i = 0; i < 6; i++)
      if (PX[i] && matching(PX[i], zero))
        allowed |= 1 << i;
    if (!allowed)
      return;
    ++good;
    cout << allowed << ' ';
    cout << w;
    for (int i = 0; i < n; i++)
      cout << ' ' << adj[i];
    cout << " :";
    for (int k = 0; k < d; k++)
      cout << ' ' << chosen[k];
    cout << '\n';
  }
  void search(int d, int k) {
    ++nodes;
    if (k == 0) {
      emit(d);
      return;
    }
    U *src = masks[d], *dst = masks[d + 1];
    U pivot = src[0];
    for (int i = 1; i < k; i++)
      if (wt(src[i]) < wt(pivot))
        pivot = src[i];
    for (U v = pivot; v; v = (v - 1) & pivot) {
      if (wt(v) < 3)
        continue;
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
      if (j < 0)
        continue;
      chosen[d] = v;
      search(d + 1, j);
    }
  }
  void run() {
    ++labels;
    int x = int(w.find('5')), y = int(w.find('6'));
    U common = (1u << x) | (1u << y);
    for (int i = 0; i < 5; i++) {
      home[i] = 0;
      for (int j = 0; j < n; j++)
        if (w[j] == '0' + i || (j == x && (X >> i & 1)) ||
            (j == y && (Y >> i & 1)))
          home[i] |= 1u << j;
      if (wt(home[i]) != 3)
        throw logic_error("slots");
    }
    // Choosing one repeated ray everywhere.
    for (int t = 0; t < 2; t++)
      if ((t ? a : b) - c <= 1) {
        U removed = 0;
        for (int i = 0; i < 5; i++)
          if ((t ? Y : X) >> i & 1)
            removed |= home[i] & ~common;
        removed |= 1u << (t ? y : x);
        bool cycle = false;
        for (int i = 0; i < nc; i++)
          if (!(cycles[i] & removed))
            cycle = true;
        if (!cycle)
          return;
      }
    PY = 0;
    for (int i = 0; i < 5; i++)
      if (Y >> i & 1)
        PY |= home[i] & ~(1u << y);
    if (collision(PY))
      return;
    bool ok = false;
    for (int k = 0; k < 6; k++) {
      PX[k] = 0;
      if (k && !(a == 3 && b == 2 && ((X & ~Y) >> (k - 1) & 1)))
        continue;
      for (int i = 0; i < 5; i++)
        if (i != k - 1 && (X >> i & 1))
          PX[k] |= home[i] & ~(1u << x);
      if (collision(PX[k]))
        PX[k] = 0;
      else
        ok = true;
    }
    if (!ok)
      return;
    ++graphs;
    int count = 0;
    U *src = masks[0];
    // The two bits record which repeated choices occur in this word.
    // Choose them throughout their union of inputs before taking ordinary
    // slots.
    for (int status = 3; status >= 0; --status) {
      int taken = (status & 1 ? X : 0) | (status & 2 ? Y : 0);
      U base = (status & 1 ? adj[x] : 0) | (status & 2 ? adj[y] : 0);
      int k = 1;
      src[count] = base;
      for (int j = 0; j < 5; j++)
        if (!(taken >> j & 1)) {
          U H = home[j] & ~common;
          int l = wt(H);
          for (U p = H; p; p &= p - 1) {
            --l;
            U g = adj[idx(p)];
            for (int i = 0; i < k; i++)
              src[count + l * k + i] = src[count + i] | g;
          }
          k *= wt(H);
        }
      count += k;
    }
    sort(src, src + count,
         [](U u, U v) { return wt(u) != wt(v) ? wt(u) < wt(v) : u < v; });
    int keep = 0;
    for (int i = 0; i < count; i++) {
      U t = src[i];
      if (wt(t) < 3)
        return;
      bool old = false;
      for (int j = 0; j < keep; j++)
        if (!(src[j] & ~t)) {
          old = true;
          break;
        }
      if (!old)
        src[keep++] = t;
    }
    search(0, keep);
  }
  static string canon(string w, bool cycle) {
    string best = w;
    for (int i = 0; i < 2; i++, reverse(w.begin(), w.end())) {
      for (int j = 0; j < (cycle ? (int)w.size() : 1); j++)
        best = min(best, w.substr(j) + w.substr(0, j));
    }
    return best;
  }
  void paint(int pos, string left, const vector<string> &perms,
             const string &prev) {
    if (pos == (int)shape.size()) {
      run();
      return;
    }
    int len = shape[pos];
    bool cy = len > 0;
    int l = abs(len);
    set<string> seen;
    auto rec = [&](auto &self, string z) -> void {
      if ((int)z.size() == l) {
        if (z != canon(z, cy) || seen.count(z))
          return;
        if (pos && shape[pos - 1] == len && z < prev)
          return;
        vector<string> next;
        for (auto &p : perms) {
          string t = z;
          for (char &v : t)
            v = p[v - '0'];
          t = canon(t, cy);
          seen.insert(t);
          if (t == z)
            next.push_back(p);
        }
        w += z;
        paint(pos + 1, left, next, z);
        w.resize(w.size() - z.size());
        return;
      }
      for (int j = 0; j < 7; j++)
        if (left[j]) {
          if (cy && !z.empty() && z[0] > '0' + j)
            continue;
          --left[j];
          self(self, z + char('0' + j));
          ++left[j];
        }
    };
    rec(rec, "");
  }
  void shapes(int rem, int start, int exceptional) {
    if (!rem) {
      if (exceptional > 0)
        return;
      int j = 0, k = 0;
      nc = 0;
      for (int l : shape) {
        int len = abs(l);
        if (l > 0 && l % 3 == 2)
          cycles[nc++] = ((1u << len) - 1) << j;
        for (int i = 0; i < len; i++)
          adj[j++] =
              (1u << (k + i)) | (1u << (k + (l < 0 ? i + 1 : (i + 1) % len)));
        k += len + (l < 0);
      }
      string left;
      for (int z : need)
        left += char(z);
      vector<string> perms;
      string p = "01234";
      do {
        int x = 0, y = 0;
        for (int i = 0; i < 5; i++) {
          if (X >> i & 1)
            x |= 1 << (p[i] - '0');
          if (Y >> i & 1)
            y |= 1 << (p[i] - '0');
        }
        if (x == X && y == Y)
          perms.push_back(p + "56");
        if (x == Y && y == X)
          perms.push_back(p + "65");
      } while (next_permutation(p.begin(), p.end()));
      paint(0, left, perms, "");
      return;
    }
    for (int i = start; i <= 2 * rem + 1; i++) {
      int l = (i & 1) ? i / 2 : -i / 2;
      if (l > 0 && l < 3)
        continue;
      shape.push_back(l);
      shapes(rem - abs(l), i, exceptional - (l > 0 && l % 3 == 2));
      shape.pop_back();
    }
  }
  void start() {
    X = (1 << a) - 1;
    Y = ((1 << b) - 1) << (a - c);
    for (int i = 0; i < 5; i++)
      need[i] = 3 - (X >> i & 1) - (Y >> i & 1);
    need[5] = need[6] = 1;
    n = 17 - a - b;
    shapes(n, 2, max({5 - a - b, int(a - c <= 1), int(b - c <= 1)}));
    cerr << labels << " " << graphs << " " << nodes << " " << dead << " "
         << good << "\n";
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  Solver s;
  s.a = stoi(argv[1]);
  s.b = stoi(argv[2]);
  s.c = stoi(argv[3]);
  if (s.a < 2 || s.a > 3 || s.b < 2 || s.b > s.a || s.c < 0 || s.c > 1 ||
      s.a + s.b - s.c > 5)
    return 2;
  s.start();
}
