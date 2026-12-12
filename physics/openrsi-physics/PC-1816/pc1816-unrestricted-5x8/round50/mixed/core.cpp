// First projection. Cover the words selecting X in all true triples.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
inline int wt(U x) { return __builtin_popcount(x); }
inline U one(U x) { return x & -x; }
uint64_t nodes = 0, dead = 0, cases = 0, words = 0;
struct Solver {
  int m = 3, n = 12;
  int shard = 0, mod = 1;
  string word;
  U try_repeat;      // All candidate positions of the reusable Bob direction.
  vector<int> shape; // cycle sizes on Alice (>0), path sizes (<0)
  U adj[19]{};
  U sets[17][730]{};
  U chosen[17]{};
  void build() {
    int j = 0, h = 0;
    try_repeat = 0;
    for (int len : shape) {
      int l = abs(len);
      for (int i = 0; i < l; i++) {
        int e = h + (len < 0 ? i + 1 : (i + 1) % l);
        adj[j++] = (1u << (h + i)) | (1u << e);
      }
      try_repeat |= ((1u << (l + (len < 0))) - 1) << h;
      h += l + (len < 0);
    }
    if (h > 31)
      throw range_error("too many slots");
  }

  uint64_t ok = 0;
  set<vector<vector<U>>> keys;
  void emit(int depth, U dup) {
    ++dead;
    U use = 0;
    for (int i = 0; i < depth; i++)
      use |= chosen[i];
    U pp[10]{}, qq[32]{};
    for (int i = 0; i < 3 * m + 1; i++)
      for (int j = 0; j < i; j++) {
        for (int g = 0; g < depth; g++)
          if (!(chosen[g] & ~(adj[i] | adj[j]))) {
            pp[i] |= 1u << j;
            pp[j] |= 1u << i;
            break;
          }
      }
    for (int g = 0; g < depth; g++)
      if (wt(chosen[g]) == 3)
        for (U e = chosen[g]; e; e &= e - 1)
          qq[__builtin_ctz(e)] |= chosen[g] ^ one(e);
    for (int i = 0; i < 3 * m + 1; i++) {
      for (int j = 0; j < i; j++)
        if (wt(pp[i] & pp[j]) >= 2)
          return;
      U eq = 0;
      for (int g = 0; g < depth; g++) {
        U m = chosen[g] & ~adj[i];
        if (wt(m) == 1)
          eq |= m;
      }
      for (U e = use; e; e &= e - 1) {
        int j = __builtin_ctz(e);
        if (wt(pp[i] & ends[j]) >= 2 || wt(adj[i] & qq[j]) >= 2)
          eq |= one(e);
      }
      if (!eq)
        continue;
      if (wt(eq) > 1)
        return;
      int j = __builtin_ctz(eq);
      if ((adj[i] & eq) || (pp[i] & ~ends[j]) || (qq[j] & ~adj[i]))
        return;
    }
    ++ok;
    U reorder[10]{}, index[3]{};
    for (int i = 0; i < 3 * m + 1; i++) {
      int k = word[i] - '0';
      reorder[i] = k == m ? 512u : (1u << (k * 3 + index[k]++));
    }
    vector<vector<U>> out;
    for (int g = 0; g < depth; g++) {
      vector<U> h;
      for (U e = chosen[g]; e; e &= e - 1) {
        U mask = (one(e) & dup) ? 1024 : 0;
        for (U v = ends[__builtin_ctz(e)]; v; v &= v - 1)
          mask |= reorder[__builtin_ctz(v)];
        h.push_back(mask);
      }
      sort(h.begin(), h.end());
      out.push_back(h);
    }
    sort(out.begin(), out.end());
    keys.insert(out);
  }

  U ends[32]{};
  // Prioritize words avoiding the repeated Bob position. The marked
  // bit may appear in several triples. All other bits occur at most once.
  // 'taken' marks Alice positions hitting a private slot already used.
  bool valid(int d, U t) {
    int X = word.find(char('0' + m));
    int count[3]{};
    for (int i = 0; i < 3 * m + 1; i++)
      if (i != X) {
        U h = adj[i] | adj[X];
        bool zero = !(t & ~h), single = wt(t & ~h) == 1;
        for (int j = 0; j < d; j++) {
          zero |= !(chosen[j] & ~h);
          single |= wt(chosen[j] & ~h) == 1;
        }
        if (zero && single)
          return false;
        if (zero)
          ++count[word[i] - '0'];
      }
    if ((count[0] == 3) + (count[1] == 3) + (count[2] == 3) > m - 2)
      return false;
    for (int i = 0; i < 3 * m + 1; i++)
      for (int j = 0; j < i; j++) {
        U h = adj[i] | adj[j];
        U r = t & ~h;
        if (wt(r) > 1)
          continue;
        for (int l = 0; l < d; l++)
          if (r ? !(chosen[l] & ~h) : wt(chosen[l] & ~h) == 1)
            return false;
      }
    return true;
  }
  void search(int d, int k, U dup, U taken = 0) {
    ++nodes;
    if (!k) {
      emit(d, dup);
      return;
    }
    if (d >= n)
      throw logic_error("impossible number of groups");
    U *src = sets[d], *dst = sets[d + 1];
    U pivot = src[0];
    for (int i = 1; i < k; i++) {
      U q = src[i];
      if ((q & dup) < (pivot & dup) ||
          ((q & dup) == (pivot & dup) && wt(q) < wt(pivot)))
        pivot = q;
      if (!(pivot & dup) && wt(pivot) == 3)
        break;
    }

    for (U t = pivot; t; t = (t - 1) & pivot) {
      if (wt(t) < 3)
        continue;

      U next = taken;
      if ((t & dup) && wt(t) == 3) {
        U p = t ^ dup, e = ends[__builtin_ctz(p)],
          f = ends[__builtin_ctz(p & (p - 1))];
        if (((e | f) & taken) || ((e & f) && taken) || (taken & (1u << 31)))
          continue;
        next |= e | f;
        if (e & f)
          next |= 1u << 31;
      }
      if (!valid(d, t))
        continue;
      U keep = ~t | dup;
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
      search(d + 1, j, dup, next);
    }
  }
  void run() {
    if ((words++) % mod != shard)
      return;
    for (auto &v : ends)
      v = 0;
    for (int i = 0; i < 3 * m + 1; i++)
      for (U p = adj[i]; p; p &= p - 1)
        ends[__builtin_ctz(p)] |= 1u << i;
    int count = 1;
    U *src = sets[0];
    src[0] = adj[word.find(char('0' + m))];
    for (int j = 0; j < m; j++) {
      U opt[3]{};
      int k = 0;
      for (int i = 0; i < int(word.size()); i++) {
        if (word[i] == '0' + j)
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
    {
      search(0, count, 0, 0);
      for (U z = try_repeat; z; z &= z - 1) {
        ++cases;
        search(0, count, one(z), 0);
      }
    }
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
        if (pos > 0 && shape[pos - 1] == len && w < prev)
          return;
        vector<string> next;
        for (auto p : perms) {
          string v = w;
          for (char &c : v)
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
      for (int j = 0; j <= m; j++)
        if (left[j]) {
          if (w.size() && cycle && ('0' + j) < w[0])
            continue;
          if ((int)w.size() == l - 1 && w.size() && ('0' + j) < w[0])
            continue;
          --left[j];
          self(self, w + char('0' + j));
          ++left[j];
        }
    };
    rec(rec, "");
  }
  void shapes(int rem, int start) {
    if (!rem) {

      build();
      string left, p;
      for (int i = 0; i < m; i++) {
        left += char(3);
        p += char('0' + i);
      }
      vector<string> perms;
      do {
        perms.push_back(p);
      } while (next_permutation(p.begin(), p.end()));
      for (auto &x : perms)
        x += char('0' + m);
      left += char(1);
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
    shapes(3 * m + 1, 2);
    for (auto &out : keys) {
      for (auto &g : out) {
        for (auto z : g)
          cout << z << ' ';
        cout << "0 ";
      }
      cout << '\n';
    }
    cerr << words << " " << cases << " " << nodes << " " << dead << " " << ok
         << "\n";
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  Solver s;
  s.shard = stoi(argv[1]);
  s.mod = stoi(argv[2]);
  s.m = stoi(argv[3]);
  s.start();
}
