// Project onto all fifteen selected positions with two marked Bob rays.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
inline int wt(U m) { return __builtin_popcount(m); }
inline U low(U m) { return m & -m; }
inline int idx(U m) { return __builtin_ctz(m); }
constexpr U X = 1u << 30, Y = 1u << 31, H = X | Y;
using Key = array<U, 15>;
uint64_t words = 0, nodes = 0, found = 0, added = 0, late = 0, dead = 0,
         joined = 0;
struct Solver {
  static constexpr int m = 5, n = 8;
  int mod = 1, shard = 0;
  string word, profile, marks;
  vector<int> shape;
  U a[5][3]{}, sets[10][244]{}, chosen[9]{}, conflict[32]{};
  U first, leaves;
  int sz[5]{}, count[5]{}, steps = 0, who[5]{}, order[5]{}, need[2]{};
  set<Key> survivors;
  void build() {
    fill(sz, sz + 5, 0);
    fill(conflict, conflict + 32, 0);
    int h = 0, j = 0, b = 0;
    leaves = 0;
    for (int l : shape) {
      if (l > 0 && l % 3 == 2)
        ++b;
      if (l < 0) {
        leaves |= (1u << h) | (1u << (h - l));
      }
      for (int i = 0; i < abs(l); i++) {
        U z = (1u << (h + i)) | (1u << (h + (l < 0 ? i + 1 : (i + 1) % l)));
        U q = low(z), r = z ^ q;
        conflict[idx(q)] |= r;
        conflict[idx(r)] |= q;
        int k = word[j++] - '0';
        a[k][sz[k]++] = z;
      }
      h += abs(l) + (l < 0);
    }
    if (h + steps > 30)
      throw range_error("slots");
    first = 1u << h;
    for (int k = 0; k < 2; k++) {
      int d = count[1 - k] + count[2];
      int target = 3 - b - d;
      need[k] = target <= 0 ? 0 : target + (count[k] < 2);
    }
  }
  void emit() {
    ++dead;
    Key k;
    for (int i = 0; i < 5; i++) {
      if (sz[i] != 3)
        throw range_error("size");
      for (int j = 0; j < 3; j++)
        k[3 * i + j] = a[i][j];
    }
    survivors.insert(k);
  }
  int product(U *w, int omit = -1, int avoid = -1) {
    int c = 1;
    w[0] = 0;
    U ban = avoid == 0 ? X : avoid == 1 ? Y : 0;
    for (int i = 0; i < m; i++)
      if (i != omit) {
        int n = 0;
        U sel[3];
        for (int j = 0; j < sz[i]; j++)
          if (!(a[i][j] & ban))
            sel[n++] = a[i][j];
        for (int l = n - 1; l >= 0; l--)
          for (int j = 0; j < c; j++)
            w[j + l * c] = w[j] | sel[l];
        c *= n;
      }
    return c;
  }
  bool hit(U v, int d) {
    for (int i = 0; i < d; i++)
      if (!(chosen[i] & ~v))
        return true;
    return false;
  }
  // Joint words need pairs, allowing just one singleton for a common triple.
  bool both(int d, int k, bool one) {
    ++joined;
    if (!k)
      return true;
    if (d >= n)
      return false;
    U *s = sets[d], *t = sets[d + 1], p = s[0];
    for (int i = 1; i < k; i++)
      if (wt(s[i]) < wt(p))
        p = s[i];
    for (U q = p; q; q &= q - 1) {
      for (U z = q & (q - 1);; z &= z - 1) {
        if (!z && one)
          break;
        U r = low(q) | low(z);
        int l = 0;
        for (int i = 0; i < k; i++) {
          U h = s[i] & ~r;
          if (!(r & ~s[i]))
            continue;
          if (wt(h) < (1 + (one || !z))) {
            l = -1;
            break;
          }
          t[l++] = h;
        }
        if (l >= 0 && both(d + 1, l, one || !z))
          return true;
        if (!z)
          break;
      }
    }
    return false;
  }
  void joint(int d, U used) {
    U w[243];
    int k = product(w), l = 0;
    for (int i = 0; i < k; i++)
      if ((w[i] & H) == H && !hit(w[i], d)) {
        U t = w[i] & ~(used | H);
        if (!t)
          return;
        sets[d][l++] = t;
      }
    if (both(d, l, false))
      emit();
  }
  bool clash(U s) {
    for (U v = s; v; v &= v - 1)
      if (conflict[idx(v)] & s)
        return true;
    return false;
  }
  // kind -1 uses no mark. Other stages allow the indicated mark plus a pair.
  void cover(int d, int k, int step, int kind, U avail, U used, U priv) {
    if (kind < 0)
      ++nodes;
    else
      ++late;
    if (!k) {
      if (kind < 0)
        ++found;
      extend(d, step, kind, avail, used, priv);
      return;
    }
    if (d >= n)
      return;
    int reserve = kind < 0 ? need[0] + need[1]
                           : max(0, need[kind] - wt(priv) / 2) +
                                 (kind == 0 ? need[1] : 0);
    if (n - d < reserve)
      return;
    U *s = sets[d], *t = sets[d + 1], p = s[0];
    int base = 2 + (kind < 0);
    for (int i = 1; i < k && wt(p) > base; i++)
      if (wt(s[i]) < wt(p))
        p = s[i];
    for (U u = p; u; u &= u - 1)
      for (U v = u & (u - 1); v; v &= v - 1) {
        for (U w = v & (v - 1);; w &= w - 1) {
          U r = low(u) | low(v) | low(w), next = priv;
          if (!w) {
            if (kind < 0 || (kind == 0 && n - d <= need[1]))
              break;
            next |= r;
            if (priv && clash(next))
              break;
          } else if (n - d <= reserve)
            continue;
          int l = 0;
          for (int i = 0; i < k; i++) {
            if (!(r & ~s[i]))
              continue;
            U h = s[i] & ~r;
            if (wt(h) < base || (next && wt(h) == 2 && clash(next | h))) {
              l = -1;
              break;
            }
            t[l++] = h;
          }
          if (l >= 0) {
            chosen[d] = r | (w ? 0 : kind ? Y : X);
            cover(d + 1, l, step, kind, avail, used | r, next);
          }
          if (!w)
            break;
        }
      }
  }
  // One new Alice answer. Branch on either a leaf or a fresh ordinary position.
  void extend(int d, int step, int kind, U avail, U used, U priv) {
    ++added;
    int newkind = step >= steps ? 2 : who[step];
    if (kind != newkind) {
      if (kind >= 0 && wt(priv) < 2 * need[kind])
        return;
      if (newkind > 0 && kind < 0 && need[0])
        return;
      if (newkind > 1 && kind < 1 && need[1])
        return;
      priv = 0;
    }
    if (step == steps) {
      joint(d, used);
      return;
    }
    int i = order[step];
    if (newkind == 2) {
      a[i][sz[i]++] = H;
      joint(d, used);
      --sz[i];
      return;
    }
    U mark = newkind ? Y : X;
    U options = avail | (first << step);
    int s = sz[i];
    if (step && who[step - 1] == newkind && order[step - 1] == i)
      options &= ~((a[i][s - 1] ^ mark) - 1);
    U w[81];
    int k = product(w, i, 1 - newkind), c = 0;
    for (int h = 0; h < k; h++) {
      U v = w[h] | mark;
      if (hit(v, d))
        continue;
      w[c++] = v;
      int free = wt(v & ~(used | H));
      if (free >= 2 && d < n)
        continue;
      U keep = (free && d < n) ? ~(used | v) : 0;
      for (int l = 0; l < d; l++) {
        U miss = chosen[l] & ~v;
        if (wt(miss) == 1)
          keep |= miss;
      }
      options &= keep;
      if (!options)
        return;
    }
    sz[i]++;
    for (; options; options &= options - 1) {
      U e = low(options);
      a[i][s] = mark | e;
      int j = 0;
      for (int h = 0; h < c; h++) {
        U v = w[h] | e;
        if ((used & e) && hit(v, d))
          continue;
        U r = v & ~(used | H);
        if (wt(r) < 2 || (priv && wt(r) == 2 && clash(priv | r))) {
          j = -1;
          break;
        }
        sets[d][j++] = r;
      }
      if (j >= 0) {
        U next = avail & ~e;
        if (newkind == 0 && e >= first) {
          // This singleton may be used by a later Y-row, but no other X-row.
          if (step + 1 == count[0])
            next |= e;
        }
        if (newkind == 0 && step + 1 == count[0])
          for (int l = 0; l < step; l++) {
            int g = order[l];
            for (int z = 0; z < sz[g]; z++) {
              U q = a[g][z] ^ mark;
              if ((a[g][z] & mark) && q >= first)
                next |= q;
            }
          }
        cover(d, j, step + 1, newkind, next, used, priv);
      }
    }
    sz[i]--;
  }
  void run() {
    if (words++ % mod != shard)
      return;
    build();
    int k = product(sets[0]);
    cover(0, k, 0, -1, leaves, 0, 0);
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
      for (int j = 0; j < m; j++)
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
      int b = 0;
      for (int l : shape)
        if (l > 0 && l % 3 == 2)
          b++;
      if (b < 3 - steps)
        return;
      string left, p;
      for (int i = 0; i < m; i++) {
        left += char(profile[i] - '0');
        p += char('0' + i);
      }
      vector<string> perms;
      do {
        bool ok = true;
        for (int i = 0; i < m; i++)
          if (marks[i] != marks[p[i] - '0'])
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
  void setup(string s) {
    marks = s;
    for (int i = 0; i < 5; i++)
      profile += char('3' - (s[i] - '0') % 3 - (s[i] - '0') / 3 % 3 -
                      (s[i] - '0') / 9);
    for (int k = 0; k < 3; k++)
      for (int i = 0; i < 5; i++)
        for (int p = 0; p < (s[i] - '0') /
                                (k == 0   ? 1
                                 : k == 1 ? 3
                                          : 9) %
                                3;
             p++) {
          order[steps] = i;
          who[steps++] = k;
          count[k]++;
        }
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  if (argc != 4)
    return 2;
  string profile = argv[3];
  const set<string> allowed = {"40000", "90000", ":0000", "31000", "91000",
                               "41000", "61000", "31100", "50000"};
  if (!allowed.count(profile))
    return 2;
  Solver s;
  s.shard = stoi(argv[1]);
  s.mod = stoi(argv[2]);
  s.setup(profile);
  s.shapes(15 - s.steps, 2);
  cerr << s.profile << " " << s.marks << " " << words << " " << nodes << " "
       << found << " " << added << " " << late << " " << joined << " " << dead
       << " " << s.survivors.size() << "\n";
  for (const auto &k : s.survivors) {
    for (auto x : k)
      cout << x << ' ';
    cout << '\n';
  }
}
