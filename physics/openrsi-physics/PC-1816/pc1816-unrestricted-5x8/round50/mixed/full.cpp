
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = unsigned;
inline int wt(U x) { return __builtin_popcount(x); }
inline int idx(U x) { return __builtin_ctz(x); }
inline U bit(U x) { return x & -x; }
using V = vector<U>;
uint64_t records = 0, candidates = 0, pairtests = 0, crosspossible = 0,
         success = 0, mult = 0;
// Bits 0 through 3m-1 are ordinary positions, bit 9 is X.
// Bits 10 through 9+2r represent the private positions.
// The first projection tags Y with bit 10. Output here uses bit 16.
struct Core {
  U masks[32]{}, hits[20]{}, privateb = 0, eligible = 0, Y = 0, used = 0;
  V group, words;
  int m = 3, limit = 14, n, must = 0, sy = 0;
  V spare;
  bool ready(string line) {
    U a = 0, z;
    int count = 0;
    map<U, U> known;
    istringstream in(line);
    while (in >> z) {
      if (!z) {
        group.push_back(a);
        a = 0;
        continue;
      }
      U v = 0;
      if (z & 1024) {
        if (Y)
          v = Y;
        else
          v = Y = 1u << count++;
      } else
        v = 1u << count++;
      masks[idx(v)] = z & 1023;
      if (wt(z & 1023) == 1)
        eligible |= v;
      for (U u = z & 1023; u; u &= u - 1)
        hits[idx(u)] |= v;
      a |= v;
    }
    n = group.size();
    used = (1u << count) - 1;
    for (auto h : group)
      if ((h & Y) && wt(h) == 3)
        sy++, privateb |= h & ~Y;
    words.push_back(0);
    spare.push_back(0);
    for (int i = 0; i < m; i++) {
      int c = words.size();
      for (int j = 0; j < c; j++) {
        for (int k = 1; k <= 2; k++) {
          words.push_back(words[j] | hits[3 * i + k]);
          spare.push_back(spare[j] + 2 - wt(hits[3 * i + k]));
        }
        words[j] |= hits[3 * i];
        spare[j] += 2 - wt(hits[3 * i]);
      }
    }
    return true;
  }
  bool blocked(U m) {
    for (U h : group)
      if (!(h & ~m))
        return true;
    return false;
  }
  bool single(U m) {
    for (U h : group)
      if (wt(h & ~m) == 1)
        return true;
    return false;
  }
  V options;
  int relation[250][250]{};
  int pair(U u, U v) {
    if (u & v)
      return 0;
    U m = u | v;
    bool zero = blocked(m);
    for (int i = 0; i < (int)words.size(); i++) {
      U r = m | words[i];
      if (blocked(r))
        continue;
      int need = 3 - !!(r & Y);
      if ((int)spare[i] + 4 - wt(m) < need)
        return 0;
      if (!spare[i] && (!(r & Y) || (m & Y)))
        zero = true;
    }
    if (zero && single(m))
      return 0;
    return 1 + zero;
  }

  static constexpr U mark = 1u << 21;
  U priv = 15u << 10;
  U missing[16][130], rows[16][13], yslots[16]{}, off[22]{}, ns[16]{},
      joint[16][20]{}, zer[16][20]{};
  int size[16]{};
  uint64_t nodes = 0, leaves = 0;
  bool geom(int d) {
    int privcross = 0;
    for (int i = 0; i < limit; i++) {
      U z = zer[d][i];
      if (z & joint[d][i])
        return false;
      if (wt(z & priv) >= 2 && (i >= 10 || ++privcross > 1))
        return false;
      if (wt(z) > 1)
        for (int j = 0; j < i; j++)
          if (wt(z & zer[d][j]) > 1)
            return false;
    }
    return true;
  }
  void emit(int d) {
    leaves++;

    for (U h : group) {
      for (U t = h; t; t &= t - 1) {
        U b = bit(t), v = (b & Y) ? (1u << 16) : 0;
        for (int i = 0; i < limit; i++)
          if (b & hits[i])
            v |= 1u << i;
        cout << v << ' ';
      }
      cout << "0 ";
    }
    for (int j = 0; j < d; j++) {
      if (yslots[j])
        cout << (yslots[j] | 65536u | ((Y & hits[9]) ? 512u : 0)) << ' ';
      for (U k = 0; k < ns[j]; k++)
        cout << rows[j][k] << ' ';
      cout << "0 ";
    }
    cout << '\n';
  }

  // Each new ordinary column must hit the pivot. Choose its complete
  // mask on the active ordinary and private rows. X is restored later.
  bool find(int d, U one, U two, U private_seen, U y, int nt) {
    ++nodes;
    int k = size[d];
    if (!k) {
      emit(d);
      return false;
    }
    if (n + d >= 14)
      throw logic_error("too many input groups");
    U pivot = 0;
    int best = 100;
    for (int j = 0; j < k; j++) {
      U t = missing[d][j];
      int c = wt(t & one) + wt(t & two) + (!!(t & mark));
      if (c < 3)
        return false;
      if (c < best)
        best = c, pivot = t;
    }
    U L[100];
    int N = 0;
    for (U a = pivot & one; a; a &= a - 1) {
      U p = bit(a);
      L[N++] = p;
      for (U b = one & ~(p | (pivot & (p - 1))); b; b &= b - 1) {
        U q = bit(b);
        if (p & priv && q & priv)
          continue;
        if (hits[idx(p)] & hits[idx(q)])
          continue;
        if ((off[idx(p)] | ((y & p) ? y : 0)) & q)
          continue;
        L[N++] = p | q;
      }
    }
    for (int use = (pivot & mark) ? 1 : 0; use >= 0; use--) {
      for (int arity = 3 - use; arity <= best - !!(pivot & mark); arity++) {
        if (arity == 2 && nt > 0 && private_seen & (1u << 30))
          continue;
        auto rec = [&](auto &self, int next, int rem, U left, U twice,
                       U taken) -> bool {
          if (!rem) {
            int l = 0;
            for (int j = 0; j < k; j++) {
              U m = missing[d][j];
              bool ok = !use || !!(m & mark);
              for (int s = 0; s < arity; s++)
                if (!(m & rows[d][s]))
                  ok = false;
              if (!ok) {
                if (wt(m & left) + wt(m & twice) + !!(m & mark) < 3)
                  return false;
                missing[d + 1][l++] = m;
              }
            }
            size[d + 1] = l;
            ns[d] = arity;
            yslots[d] = use ? y : 0;
            {
              for (int i = 0; i < limit; i++)
                zer[d + 1][i] = zer[d][i], joint[d + 1][i] = joint[d][i];
              U line[20]{}, full = (1u << (arity + use)) - 1;
              for (int j = 0; j < arity; j++)
                for (U z = rows[d][j]; z; z &= z - 1)
                  line[idx(z)] |= 1u << j;
              if (use)
                for (U z = y; z; z &= z - 1)
                  line[idx(z)] |= 1u << arity;
              for (int i = 0; i < limit; i++)
                if (i != 9)
                  for (int j = 0; j < i; j++)
                    if (j != 9) {
                      int r = wt(full & ~(line[i] | line[j]));
                      if (!r)
                        zer[d + 1][i] |= 1u << j, zer[d + 1][j] |= 1u << i;
                      if (r == 1)
                        joint[d + 1][i] |= 1u << j, joint[d + 1][j] |= 1u << i;
                    }
              if (!geom(d + 1))
                return false;
            }
            for (int j = 0; j < arity; j++)
              for (U z = rows[d][j]; z; z &= z - 1)
                off[idx(z)] |= rows[d][j];
            bool solve = find(d + 1, left, twice, private_seen | taken, y,
                              nt + (arity == 2));
            for (int j = 0; j < arity; j++)
              for (U z = rows[d][j]; z; z &= z - 1)
                off[idx(z)] &= ~rows[d][j];
            return solve;
          }
          for (int i = next; i < N; i++) {
            U h = L[i];
            if (h & ~left)
              continue;
            if (arity == 2 && h & (private_seen | taken) && nt > 0)
              continue;
            rows[d][arity - rem] = h;
            U more = (arity == 2 ? h : 0);
            if (arity == 2 && h & taken)
              more |= 1u << 30;
            if (self(self, i + (wt(h) == 2), rem - 1, left & ~(h & ~twice),
                     twice & ~h, taken | more))
              return true;
          }
          return false;
        };
        if (rec(rec, 0, arity, one, two, 0))
          return true;
      }
    }
    return false;
  }

  bool check(U a, U b, U c, U d) {
    hits[10] = a;
    hits[11] = b;
    hits[12] = c;
    hits[13] = d;
    U one = 0, two = 0, seen = 0, y = 0;
    for (int i = 0; i < limit; i++)
      if (i < 3 * m || i >= 10) {
        if (wt(hits[i]) <= 1)
          one |= 1u << i;
        if (hits[i] == 0)
          two |= 1u << i;
        if (hits[i] & privateb)
          seen |= 1u << i;
        if (wt(hits[i] & privateb) > 1)
          seen |= 1u << 30;
        if (hits[i] & Y)
          y |= 1u << i;
      }
    int count = 0;
    for (int i = 0; i < (m == 3 ? 27 : 9); i++) {
      U w = 1u << (i % 3);
      w |= 1u << (3 + i / 3 % 3);
      U base = hits[i % 3] | hits[3 + i / 3 % 3];
      if (m == 3)
        w |= 1u << (6 + i / 9 % 3), base |= hits[6 + i / 9 % 3];
      if (blocked(base))
        continue;
      for (int j = 10; j < 12; j++)
        for (int k = 12; k < 14; k++)
          for (int l = 14; l < (m == 3 ? 15 : 16); l++) {
            U word = w | (1u << j) | (1u << k) | (m == 3 ? 0u : 1u << l);
            if (blocked(base | hits[j] | hits[k] | (m == 3 ? 0 : hits[l])))
              continue;
            U h = (word & one) | (word & y ? mark : 0);
            int q = 0;
            while (q < count && (missing[0][q] & ~h))
              q++;
            if (q < count)
              continue;
            for (q = 0; q < count;)
              if (!(h & ~missing[0][q]))
                missing[0][q] = missing[0][--count];
              else
                q++;
            missing[0][count++] = h;
          }
    }
    size[0] = count;
    fill(zer[0], zer[0] + 20, 0);
    fill(joint[0], joint[0] + 20, 0);
    for (int i = 0; i < limit; i++)
      for (int j = 0; j < i; j++) {
        U h = hits[i] | hits[j];
        if (blocked(h))
          zer[0][i] |= 1u << j, zer[0][j] |= 1u << i;
        if (single(h))
          joint[0][i] |= 1u << j, joint[0][j] |= 1u << i;
      }
    for (int j = 0; j < count; j++)
      if (wt(missing[0][j]) == 2 && !(missing[0][j] & mark)) {
        U h = missing[0][j];
        for (U t = h; t; t &= t - 1)
          zer[0][idx(t)] |= h ^ bit(t);
      }
    if (!geom(0))
      return false;
    // If no recorded group carries Y, branch on all possible contacts
    // of Y among the still available ordinary and private rows.
    if (!Y) {
      U save[130];
      copy(missing[0], missing[0] + count, save);
      for (U a = one;; a &= a - 1) {
        U p = bit(a);
        U rest = a & (a - 1);
        for (U b = rest;; b &= b - 1) {
          U q = bit(b);
          if (!(p & priv && q & priv) &&
              (!q || !(hits[idx(p)] & hits[idx(q)]))) {
            U z = p | q;
            for (int j = 0; j < count; j++)
              missing[0][j] = save[j] | ((save[j] & z) ? mark : 0);
            find(0, one & ~(z & ~two), two & ~z, 0, z, 0);
          }
          if (!b)
            break;
        }
        if (!a)
          break;
      }
      return false;
    }
    return find(0, one, two, seen, y, sy);
  }

  bool viable3(U a, U b, U c) {
    U base = a | b | c;
    if ((a & b) || (a & c) || (b & c))
      return false;
    for (int i = 0; i < 9; i++) {
      U t = base | words[i];
      if (blocked(t))
        continue;
      if (6 - wt(base) + spare[i] + !!(t & Y) < 3)
        return false;
    }
    return true;
  }
  void third() {
    int N = options.size();
    vector<V> P;
    for (int i = 0; i < N; i++)
      for (int j = i; j < N; j++)
        if (!(options[i] & options[j]))
          P.push_back({options[i], options[j]});
    sort(P.begin(), P.end());
    for (int i = 0; i < (int)P.size(); i++) {
      U a = P[i][0], b = P[i][1];
      for (int j = i; j < (int)P.size(); j++) {
        U c = P[j][0], d = P[j][1];
        if ((a | b) & (c | d))
          continue;
        V good;
        for (U e : options) {

          if (viable3(a, c, e) && viable3(a, d, e) && viable3(b, c, e) &&
              viable3(b, d, e))
            good.push_back(e);
        }
        for (int k = 0; k < (int)good.size(); k++) {
          int q = k;
          for (int z = q; z < (int)good.size(); z++) {
            if (good[k] & good[z])
              continue;
            if (V{good[k], good[z]} < P[j])
              continue;
            hits[14] = good[k];
            hits[15] = good[z];
            check(a, b, c, d);
            success++;
          }
        }
      }
    }
  }

  bool possible() {
    ++candidates;
    for (U v = eligible; v; v &= v - 1) {
      U p = bit(v);
      options.push_back(p);
      for (U t = v & (v - 1); t; t &= t - 1) {
        U q = bit(t);
        if (!(masks[idx(p)] & masks[idx(q)]) &&
            !(sy >= 2 && p & privateb && q & privateb))
          options.push_back(p | q);
      }
    }
    options.push_back(0);
    if (m == 2) {
      third();
      return false;
    }
    int N = options.size();
    for (int i = 0; i < N; i++) {
      for (int j = 0; j <= i; j++) {
        int z = pair(options[i], options[j]);
        relation[i][j] = relation[j][i] = z;
      }
    }

    for (int i = 0; i < N; i++) {
      U a = options[i];
      for (int j = i; j < N; j++) {
        U b = options[j];
        if (a & b)
          continue;
        V p;
        for (int k = i; k < N; k++)
          if (relation[i][k] && relation[j][k] &&
              (relation[i][k] + relation[j][k] < 4))
            p.push_back(k);
        for (int u = 0; u < (int)p.size(); u++) {
          int k = p[u];
          U c = options[k];
          for (int h = u; h < (int)p.size(); h++) {
            int l = p[h];
            U d = options[l];
            if (c & d)
              continue;
            if ((relation[i][k] + relation[i][l] == 4 ||
                 relation[j][k] + relation[j][l] == 4))
              continue;
            if (relation[i][k] + relation[i][l] + relation[j][k] +
                    relation[j][l] ==
                8)
              continue;
            if (check(a, b, c, d))
              return true;
            success++;
          }
        }
      }
    }
    return false;
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  string s;
  while (getline(cin, s)) {
    Core c;
    c.m = stoi(argv[1]);
    if (c.m == 2)
      c.limit = 16, c.priv = 63u << 10;
    c.ready(s);
    records++;
    c.possible();
    mult += c.nodes;
    crosspossible += c.leaves;
  }
  cerr << records << " " << candidates << " " << crosspossible << " " << success
       << " " << mult << "\n";
}
