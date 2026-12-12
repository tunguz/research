// Adapted from Round 47 copies/five/whole.cpp. Here the private-plane
// tests must wait until the omitted copies are known.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
inline int wt(U x) { return __builtin_popcount(x); }
uint64_t nodes = 0, dead = 0, cases = 0, words = 0;
struct Solver {
  int m, r; // One ray occurs in r retained Alice triples.
  string word;
  vector<int> shape; // cycle sizes on Alice (>0), path sizes (<0)
  U adj[19]{};
  U sets[17][730]{};
  U chosen[17]{};
  // Positions on each path include a Bob leaf at either end.
  void build() {
    int j = 0, h = 0;
    for (int len : shape) {
      int l = abs(len);
      for (int i = 0; i < l; i++) {
        int e = h + (len < 0 ? i + 1 : (i + 1) % l);
        adj[j++] = (1u << (h + i)) | (1u << e);
      }
      h += l + (len < 0);
    }
    if (h > 31)
      throw range_error("too many slots");
  }
  void emit(int depth) {
    ++dead;
    for (int l : shape)
      cout << l << ',';
    cout << ' ' << word;
    for (int i = 0; i < depth; i++)
      cout << ' ' << chosen[i];
    cout << '\n';
  }
  // Every subset of the pivot of size at least three is a candidate
  // whole Bob measurement. Removed positions cannot be reused.
  void search(int d, int k) {
    ++nodes;
    if (!k) {
      emit(d);
      return;
    }
    if (d >= 8)
      throw logic_error("degree bound");
    U *src = sets[d], *dst = sets[d + 1];
    U pivot = src[0];
    for (int i = 1; i < k; i++)
      if (wt(src[i]) < wt(pivot))
        pivot = src[i];
    for (U t = pivot; t; t = (t - 1) & pivot) {
      if (wt(t) < 3)
        continue;
      U keep = ~t;
      int j = 0;
      for (int i = 0; i < k; i++) {
        U q = src[i];
        if ((q & t) == t)
          continue;
        q &= keep;
        if (wt(q) < 3) {
          j = -1;
          break;
        }
        dst[j++] = q;
      }
      if (j < 0)
        continue;
      chosen[d] = t;
      search(d + 1, j);
    }
  }
  void run() {
    ++words;
    int count = 1;
    U *src = sets[0];
    src[0] = 0;
    for (int j = 0; j < m; j++) {
      U opt[3]{};
      int k = 0;
      for (int i = 0; i < int(word.size()); i++) {
        if (word[i] == '0' + j || (j < r && word[i] == 'x'))
          opt[k++] = adj[i];
      }
      if (k != 3)
        throw range_error("wrong input");
      for (int i = 0; i < count; i++)
        for (int h = 2; h >= 0; --h)
          src[i + h * count] = src[i] | opt[h];
      count *= 3;
    }
    sort(src, src + count,
         [](U a, U b) { return wt(a) != wt(b) ? wt(a) < wt(b) : a < b; });
    count = unique(src, src + count) - src;
    ++cases;
    search(0, count);
  }
  // Generate cyclic or linear words with canonical input names.
  static string canonical(string w, bool cycle) {
    string best = w;
    for (int i = 0; i < 2; i++, reverse(w.begin(), w.end())) {
      for (int j = 0; j < (cycle ? (int)w.size() : 1); j++)
        best = min(best, w.substr(j) + w.substr(0, j));
    }
    return best;
  }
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
        if (pos > 1 && shape[pos - 1] == len && w < prev)
          return;
        vector<string> next;
        for (auto p : perms) {
          string v = w;
          for (char &c : v)
            if (c != 'x')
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
      for (int j = (pos == 0 ? r : 0); j <= m; j++)
        if (left[j] && (j != m || pos)) {
          --left[j];
          self(self, w + char(j == m ? 'x' : '0' + j));
          ++left[j];
        }
    };
    rec(rec, "");
  }
  // Partition the remaining Alice positions. Each unit of need
  // requires an additional exceptional cycle.
  void shapes(int rem, int start, int need) {
    if (!rem) {
      if (need > 0)
        return;
      build();
      string left, p;
      for (int i = 0; i < m; i++) {
        left += char(i < r ? 2 : 3);
        p += char('0' + i);
      }
      left += char(!!r);
      vector<string> perms;
      do {
        if (r && !all_of(p.begin(), p.begin() + r,
                         [&](char c) { return c < '0' + r; }))
          continue;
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
      shapes(rem - abs(len), i, need - (len > 0 && len % 3 == 2));
      shape.pop_back();
    }
  }
  void start(int need) {
    // A marked long cycle survives selection of the common ray.
    for (int l = 5; l <= 3 * (m - r); l += 3) {
      shape = {l};
      shapes(3 * m - r + !!r - l, 2, need - 1);
    }
    cerr << words << " " << cases << " " << nodes << " " << dead << "\n";
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  Solver s;
  s.m = 5;
  s.r = stoi(argv[1]);
  if (s.r != 2 && s.r != 3)
    return 2;
  s.start(4 - s.r);
}
