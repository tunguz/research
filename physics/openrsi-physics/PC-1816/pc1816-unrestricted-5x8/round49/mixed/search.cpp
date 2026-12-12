// Two distinct high-degree vertices X and Y, one on each side.
// Enumerate words avoiding both, then add Y-neighbours, then X.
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
uint64_t words = 0, nodes = 0, found = 0, added = 0, late = 0, dead = 0;
struct Solver {
  static constexpr int m = 5, n = 8;
  int shard = 0, mod = 1, least = 2;
  vector<int> shape;
  string word, profile;
  U a[5][3]{}, sets[10][244]{}, chosen[9]{}, conflict[31]{};
  int sz[5]{}, need[15]{}, neigh = 0;
  int nc = 0;
  U cycles = 0;
  U xperp = 0, leaves = 0, fresh = 0, hub = 0;
  void build() {
    int h = 0, j = 0, b = 0;
    leaves = 0;
    cycles = 0;
    for (int l : shape) {
      if (l > 0 && l % 3 == 2) {
        ++b;
        cycles |= ((1u << l) - 1u) << h;
      }
      if (l < 0)
        leaves |= (1u << h) | (1u << (h - l));
      for (int i = 0; i < abs(l); i++) {
        U z = (1u << (h + i)) | (1u << (h + (l < 0 ? i + 1 : (i + 1) % l)));
        int k = word[j++] - '0';
        a[k][sz[k]++] = z;
      }
      h += abs(l) + (l < 0);
    }
    if (h + neigh >= 31)
      throw range_error("mask length");
    fresh = 1u << h;
    hub = fresh << neigh;
    nc = b;
    least = (b == 1);
  }

  U occ, markable, AW[81];
  U partner[32]{}, extra[16]{};
  uint64_t nkeys = 0;
  U mask[32]{};
  void end(int d, int z, U X) {
    ++nkeys;
    cout << profile;
    for (int i = 0; i < d + z; i++) {
      for (U t = i < d ? chosen[i] : extra[i - d]; t; t &= t - 1)
        cout << " " << (mask[__builtin_ctz(t)] | (one(t) & X ? 1 : 0));
      if (i >= d)
        cout << " 1";
      cout << " 0";
    }
    cout << '\n';
  }
  void complete(int d, int z, U free, U X, U ban) {
    ++late;
    U oneleft = 0, both = 0;
    for (int i = 0; i < d + z; i++) {
      U rem = i < d ? chosen[i] & ~X : extra[i - d];
      if (!rem)
        return;
      if (wt(rem) == 1) {
        if (oneleft)
          return;
        oneleft = rem;
      }
      if (wt(rem) == 2)
        both |= partner[__builtin_ctz(rem)] & rem;
    }
    if (oneleft && both)
      return;
    U want = 0;
    int best = 100;
    for (U w : AW) {
      if (done(w | X, d))
        continue;
      bool blocked = false;
      for (int i = 0; i < z; i++)
        if (!(extra[i] & ~w))
          blocked = true;
      if (blocked)
        continue;
      int nways = 0;
      if (d + z < 12) {
        int s = wt(free & w);
        nways = (1 << s) - 1 - (oneleft ? s : 0);
      }
      for (int i = 0; i < d; i++)
        if (!(chosen[i] & ~(w | X | markable)) && !(chosen[i] & ban & ~(w | X)))
          if (wt(chosen[i] & w & ~X) >= 1 + !!oneleft)
            ++nways;
      if (!nways)
        return;
      if (nways < best)
        want = w, best = nways;
    }
    if (!want) {
      end(d, z, X);
      return;
    }
    for (int i = 0; i < d; i++) {
      U add = chosen[i] & ~(X | want);
      if (!add || add & (~markable | ban))
        continue;
      U more = 0;
      for (U t = add; t; t &= t - 1)
        more |= partner[__builtin_ctz(t)];
      if (more & add)
        continue;
      complete(d, z, free, X | add, ban | more);
    }
    if (d + z < 12)
      for (U rem = free & want, t = rem; t; t = (t - 1) & rem) {
        if (oneleft && wt(t) == 1)
          continue;
        extra[z] = t;
        complete(d, z + 1, free & ~t, X, ban);
      }
  }
  void emit(int d, U used) {
    ++dead;
    if (neigh == 2 && nc == 1) {
      U pool = hub;
      int size = 0;
      for (int k = 0; k < 15; k++) {
        U old = pool;
        size = 0;
        for (int i = 0; i < 5; i++)
          for (int j = 0; j < sz[i]; j++)
            if (a[i][j] & pool)
              pool |= a[i][j], ++size;
        if (old == pool)
          break;
      }
      if (size != wt(pool) || size % 3 != 2)
        return;
    }
    fill(mask, mask + 32, 0);
    mask[__builtin_ctz(hub)] = 1u << 15;
    int pos = 1;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < sz[i]; j++) {
        for (U t = a[i][j]; t; t &= t - 1)
          mask[__builtin_ctz(t)] |= 1u << pos;
        pos++;
      }

    U unique = 0;
    occ = 0;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < sz[i]; j++) {
        U v = a[i][j];
        occ |= v;
        unique ^= v;
      }
    markable = unique & ~hub;
    if (neigh && (!(profile[1] == '1' && profile[0] == '1')) &&
        profile[0] != '0')
      markable |= hub;
    fill(partner, partner + 32, 0);
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < sz[i]; j++) {
        U v = a[i][j];
        partner[__builtin_ctz(v)] |= v ^ one(v);
        partner[__builtin_ctz(v & (v - 1))] |= one(v);
      }
    if (product(AW, 0) != 81)
      throw range_error("81");
    complete(d, 0, occ & ~used, 0, 0);
  }
  int product(U *dest, int omit = -1) {
    dest[0] = 0;
    int c = 1;
    for (int i = 0; i < m; i++)
      if (i != omit) {
        for (int j = 0; j < c; j++)
          for (int s = sz[i] - 1; s >= 0; --s)
            dest[j + s * c] = dest[j] | a[i][s];
        c *= sz[i];
      }
    return c;
  }
  bool done(U w, int d) {
    for (int i = 0; i < d; i++)
      if (!(chosen[i] & ~w))
        return true;
    return false;
  }
  bool pass(int d, U t, int step) {
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < sz[i]; j++)
        if ((a[i][j] & t))
          for (int p = 0; p < 5; p++)
            for (int q = 0; q < sz[p]; q++)
              if (a[p][q] != a[i][j]) {
                U u = a[i][j] | a[p][q], z = t & ~u;
                if (wt(z) > 1)
                  continue;
                for (int b = 0; b < d; b++)
                  if (!z ? wt(chosen[b] & ~u) == 1 : !(chosen[b] & ~u))
                    return false;
              }
    return true;
  }
  void cover(int d, int k, int step, U avail, U used) {
    ++nodes;
    if (!k) {
      extend(d, step, avail, used);
      return;
    }
    if (d >= n)
      return;
    U *src = sets[d], *dst = sets[d + 1], p = src[0];
    for (int i = 1; i < k && wt(p) > 3; i++)
      if (wt(src[i]) < wt(p))
        p = src[i];
    if (nc == 1 && !(used & hub) && !(p & hub) && d == 7)
      return;
    for (U t = p; t; t = (t - 1) & p) {
      if (wt(t) < 3)
        continue;
      if (nc == 1 && ((t & (hub | cycles)) && wt(t) > 3))
        continue;
      int j = 0;
      for (int i = 0; i < k; i++) {
        U r = src[i] & ~t;
        if (!(t & ~src[i]))
          continue;
        if (wt(r) < 3) {
          j = -1;
          break;
        }
        dst[j++] = r;
      }
      if (j < 0 || !pass(d, t, step))
        continue;
      chosen[d] = t;
      cover(d + 1, j, step, avail, used | t);
    }
  }
  void extend(int d, int step, U avail, U used) {
    ++added;
    if (step == neigh) {
      emit(d, used);
      return;
    }
    int i = need[step];
    U options = avail | (fresh << step);
    U w[81];
    int k = product(w, i), count = 0;
    for (int j = 0; j < k; j++) {
      U v = w[j] | hub;
      if (done(v, d))
        continue;
      w[count++] = v;
      int free = wt(v & ~used);
      if (free >= 3 && d < n)
        continue;
      U keep = (free >= 2 && d < n) ? (~(used | v)) : 0;
      for (int b = 0; b < d; b++) {
        U miss = chosen[b] & ~v;
        if (wt(miss) == 1)
          keep |= miss;
      }
      options &= keep;
      if (!options)
        return;
    }
    int slot = sz[i]++;
    if (slot > profile[i] - '0' && (a[i][slot - 1] ^ hub) < fresh)
      options &= ~((a[i][slot - 1] ^ hub) - 1);
    for (; options; options &= options - 1) {
      U e = one(options);
      a[i][slot] = e | hub;
      int j = 0;
      for (int h = 0; h < count; h++) {
        U v = w[h] | e;
        if ((e & used) && done(v, d))
          continue;
        U r = v & ~used;
        if (wt(r) < 3) {
          j = -1;
          break;
        }
        sets[d][j++] = r;
      }
      if (j >= 0)
        cover(d, j, step + 1, avail & ~e, used);
    }
    --sz[i];
  }
  void run() {
    if ((words++) % mod != shard)
      return;
    go();
  }
  void go() {
    fill(sz, sz + 5, 0);
    build();
    fill(conflict, conflict + 31, 0);
    U required = 0;
    for (int i = 0; i < m; i++) {
      U both = ~0u;
      for (int j = 0; j < sz[i]; j++) {
        U v = a[i][j];
        both &= v;
        conflict[__builtin_ctz(v)] |= v ^ one(v);
        conflict[__builtin_ctz(v & (v - 1))] |= one(v);
      }
      if (i > 0 && (profile[1] == '1' || profile[0] == '0') && sz[i] == 2 &&
          both)
        return;
      if (sz[i] < 3)
        required |= both;
    }
    xperp = required;
    int k = product(sets[0]);
    cover(0, k, 0, leaves, 0);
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
      int ncy = 0;
      for (int l : shape)
        ncy += (l > 0 && l % 3 == 2);
      if (ncy < 1 + (neigh < 2))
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
          if (profile[i] != profile[p[i] - '0'] || p[0] != '0')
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
    profile = s;
    neigh = 0;
    for (int i = 0; i < m; i++)
      for (int j = profile[i] - '0'; j < 3 - (i == 0); j++)
        need[neigh++] = i;
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  Solver s;
  if (argc != 4)
    return 2;
  s.shard = stoi(argv[1]);
  s.mod = stoi(argv[2]);
  s.setup(argv[3]);
  s.shapes(14 - s.neigh, 2);
  cerr << s.profile << " " << words << " " << nodes << " " << found << " "
       << added << " " << late << " " << dead << " " << s.nkeys << "\n";
}
