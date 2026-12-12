// Two repeated directions with distinct-direction degree at most two.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
inline int wt(U m) { return __builtin_popcount(m); }
inline U low(U m) { return m & -m; }
inline int idx(U m) { return __builtin_ctz(m); }
uint64_t nodes = 0, covers = 0, leaves = 0, cases = 0, games = 0, words = 0;
// Hits on all companions of one repeated Bob position in true triples.
struct Plane {
  U seen = 0;
  int n = 0;
  bool conflict = false;
  bool add(U p, U q) {
    conflict |= bool((seen & (p | q)) | (p & q));
    seen |= p | q;
    ++n;
    return n < 2 || !conflict;
  }
};
struct Solver {
  int role, offset, parts; // 0=BB, 1=AB, 2..4=AA overlap 2..0.
  string word;
  vector<int> shape;
  U adj[12]{}, col[24]{}, all;
  U sets[25][81]{}, chosen[25]{};
  U x = 0, y = 0, dup = 0;
  bool contains(int i, char c) {
    if (c == 'x')
      return i < 2;
    if (c == 'y')
      return i >= role - 2 && i < role;
    return c == '0' + i;
  }
  void build() {
    int h = 0, j = 0;
    all = 0;
    fill(col, col + 24, 0);
    for (int s : shape) {
      int l = abs(s);
      for (int i = 0; i < l; i++, j++) {
        int p = h + i, q = h + (s < 0 ? i + 1 : (i + 1) % l);
        adj[j] = (1u << p) | (1u << q);
        all |= adj[j];
        col[p] |= 1u << j;
        col[q] |= 1u << j;
      }
      h += l + (s < 0);
    }
  }
  void emit(int d) {
    ++covers;
    int a = 0, b = 0;
    for (int i = 0; i < d; i++) {
      a += !!(x & chosen[i]);
      b += !!(y & chosen[i]);
    }
    if ((x && a < 2) || (y && b < 2))
      return;
    ++leaves;

    for (int l : shape)
      cout << l << ',';
    cout << ' ' << word << ' ' << x << ' ' << y;
    for (int i = 0; i < d; i++)
      cout << ' ' << chosen[i];
    cout << '\n';
  }
  // Use real repeated directions as reusable bits. Unmarked positions are
  // consumed once.
  void search(int d, int k, Plane px, Plane py, bool both) {
    ++nodes;
    if (!k) {
      emit(d);
      return;
    }
    if (d >= 24)
      throw range_error("more groups than private columns");
    U *src = sets[d], *dst = sets[d + 1];
    U pivot = 0;
    int best = 99;
    for (int i = 0; i < k; i++) {
      U t = src[i];
      int score = wt(t) + wt(dup & t) * 12;
      if (score < best) {
        pivot = t;
        best = score;
        if (score == 3)
          break;
      }
    }
    auto branch = [&](U t, bool true3) {
      Plane p = px, q = py;
      U flags = t & dup;
      if (true3 && flags) {
        if (flags == dup && x && y && both)
          return;
        if (flags & x)
          if (!p.add(col[idx(t ^ x)], col[idx((t ^ x) & ((t ^ x) - 1))]))
            return;
        if (flags & y)
          if (!q.add(col[idx(t ^ y)], col[idx((t ^ y) & ((t ^ y) - 1))]))
            return;
      }
      U keep = ~(t & ~dup);
      int j = 0;
      for (int i = 0; i < k; i++) {
        U z = src[i];
        if (!(t & ~z))
          continue;
        z &= keep;
        if (wt(z) < 3)
          return;
        dst[j++] = z;
      }
      chosen[d] = t;
      search(d + 1, j, p, q, both || (true3 && x && y && flags == dup));
    };
    for (U a = pivot; a; a &= a - 1)
      for (U b = a & (a - 1); b; b &= b - 1)
        for (U c = b & (b - 1); c; c &= c - 1)
          branch(low(a) | low(b) | low(c), true);
    if (x && y && !(dup & ~pivot))
      for (U a = pivot & ~dup; a; a &= a - 1)
        for (U b = a & (a - 1); b; b &= b - 1)
          branch(low(a) | low(b) | dup, false);
  }
  // Construct the 81 Alice words once per coloured graph.
  void run() {
    ++words;
    if (int(words % parts) != offset)
      return;
    U active = all;
    if (role == 1) {
      // The four ordinary directions in the first two Alice inputs are
      // coplanar.
      U priv = 0;
      for (int j = 0; j < int(word.size()); j++)
        if (word[j] == '0' || word[j] == '1')
          priv |= 1u << j;
      for (U t = active; t; t &= t - 1)
        if (wt(col[idx(t)] & priv) > 1)
          active &= ~low(t);
    }
    U *src = sets[0];
    int count = 1;
    src[0] = 0;
    for (int j = 0; j < 4; j++) {
      U option[3]{};
      int h = 0;
      for (int k = 0; k < int(word.size()); k++)
        if (contains(j, word[k]))
          option[h++] = adj[k] & active;
      if (h != 3)
        throw range_error("word");
      for (int i = 0; i < count; i++)
        for (int k = 2; k >= 0; k--)
          src[i + k * count] = src[i] | option[k];
      count *= 3;
    }
    sort(src, src + count,
         [](U x, U y) { return wt(x) != wt(y) ? wt(x) < wt(y) : x < y; });
    count = unique(src, src + count) - src;
    if (wt(src[0]) < 3)
      return;
    ++games;
    auto setup = [&](U X, U Y) {
      ++cases;
      x = X;
      y = Y;
      dup = x | y;
      search(0, count, {}, {}, false);
    };
    if (role >= 2)
      setup(0, 0);
    if (role == 1)
      for (U t = active; t; t &= t - 1)
        setup(0, low(t));
    if (role == 0)
      for (U t = active; t; t &= t - 1)
        for (U u = t & (t - 1); u; u &= u - 1)
          setup(low(t), low(u));
  }
  static string canonical(string w, bool cycle) {
    string best = w;
    for (int i = 0; i < 2; i++, reverse(w.begin(), w.end())) {
      for (int j = 0; j < (cycle ? (int)w.size() : 1); j++)
        best = min(best, w.substr(j) + w.substr(0, j));
    }
    return best;
  }
  // Quotient by component symmetries and group permutations preserving earlier
  // components.
  void color(int pos, string left, vector<string> perms, string prev) {
    if (pos == (int)shape.size()) {
      run();
      return;
    }
    int len = shape[pos];
    bool cycle = len > 0;
    int l = abs(len);
    set<string> seen;
    auto rec = [&](auto &self, string w) -> void {
      if ((int)w.size() == l) {
        if (w != canonical(w, cycle) || seen.count(w))
          return;
        if (pos > 0 && shape[pos - 1] == len && w < prev)
          return;
        vector<string> next;
        for (auto p : perms) {
          string v = w;
          for (char &c : v)
            if (c < 'x')
              c = p[c - '0'];
          v = canonical(v, cycle);
          seen.insert(v);
          if (v == w)
            next.push_back(p);
        }
        word += w;
        color(pos + 1, left, next, w);
        word.resize(word.size() - w.size());
        return;
      }
      for (int j = 0; j < 6; j++)
        if (left[j]) {
          --left[j];
          self(self, w + char(j < 4 ? '0' + j : 'x' + j - 4));
          ++left[j];
        }
    };
    rec(rec, "");
  }
  // l is a cycle of half-length l, -l a path with l Alice positions.
  void shapes(int rem, int start) {
    if (!rem) {
      build();
      string left(6, 0), p = "0123";
      left[4] = role > 0;
      left[5] = role > 1;
      for (int i = 0; i < 4; i++)
        left[i] = 3 - left[4] * contains(i, 'x') - left[5] * contains(i, 'y');
      vector<string> perms;
      do {
        bool ok = true;
        for (int i = 0; i < 4; i++)
          for (int j = 0; j < 2; j++)
            if (left[4 + j] &&
                contains(i, 'x' + j) != contains(p[i] - '0', 'x' + j))
              ok = false;
        if (ok)
          perms.push_back(p);
      } while (next_permutation(p.begin(), p.end()));
      color(0, left, perms, "");
      return;
    }
    for (int i = start; i <= rem * 2 + 1; i++) {
      int len = (i & 1) ? i / 2 : -i / 2;
      if (len > 0 && len < 3)
        continue;
      shape.push_back(len);
      shapes(rem - abs(len), i);
      shape.pop_back();
    }
  }
  void start() {
    shapes(12 - (role > 0) - (role > 1), 2);
    cerr << role << ' ' << words << ' ' << games << ' ' << cases << ' ' << nodes
         << ' ' << covers << ' ' << leaves << '\n';
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  Solver s;
  s.role = stoi(argv[1]);
  s.offset = stoi(argv[2]);
  s.parts = stoi(argv[3]);
  if (s.role < 0 || s.role > 4 || s.offset < 0 || s.offset >= s.parts)
    return 2;
  s.start();
}
