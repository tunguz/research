#include "canon.hpp"
set<Key> alive;
struct Extra : Graph {
  U both, taken, freecols, used;
  vector<U> B;
  void parse(string line) {
    istringstream in(line);
    taken = both = used = 0;
    for (auto &u : a) {
      if (!(in >> u))
        throw runtime_error("row");
      both |= taken & u;
      taken |= u;
    }
    freecols = taken & ~(both | H);
    char sep;
    if (!(in >> sep) || sep != ':')
      throw runtime_error("separator");
    U v;
    while (in >> v) {
      used |= v;
      B.push_back(v);
    }
  }
  bool match(int i, U y) {
    for (int j = 3 * i; j < 3 * i + 3; j++) {
      U other = 0;
      for (int k = 0; k < 15; k++)
        if (k != j)
          other |= a[k];
      if ((other & H) != H)
        continue;
      if (!(a[j] & H) && wt(other & y) < wt(other & a[j]))
        return false;
      swap(a[j], y);
      bool ok = alive.count(canon());
      swap(a[j], y);
      if (!ok)
        return false;
    }
    return true;
  }
  // Necessary whole-group conditions with one more Alice direction.
  bool admissible(U y) {
    U priv[2] = {}, forced[16] = {};
    int common = 0;
    U z[16] = {}, p[16] = {};
    for (U t : B) {
      if (wt(t) == 3) {
        if ((t & H) == H && ++common > 1)
          return false;
        if (t & X)
          priv[0] |= t ^ X;
        if (t & Y)
          priv[1] |= t ^ Y;
      }
      for (int i = 0; i < 16; i++) {
        U v = i == 15 ? y : a[i];
        U r = t & ~v;
        if (wt(r) == 1) {
          if (forced[i] && forced[i] != r)
            return false;
          forced[i] = r;
        }
        for (int j = 0; j < i; j++) {
          U miss = r & ~a[j];
          if (!miss)
            z[i] |= 1 << j;
          else if (wt(miss) == 1)
            p[i] |= 1 << j;
        }
        if (z[i] & p[i])
          return false;
      }
    }
    for (U b : priv)
      if (wt(b) > 2) {
        if (wt(y & b) > 1)
          return false;
        for (U v : a)
          if (wt(v & b) > 1)
            return false;
      }
    return true;
  }
  // Exact additional groups for one candidate. Retain the two marks.
  bool possible(vector<U> &w, int left, U y, U forced) {
    if (w.empty())
      return true;
    if (!left)
      return false;
    U pick = w.front();
    for (U z : w)
      if (wt(z) < wt(pick))
        pick = z;
    for (U t = pick; t; t = (t - 1) & pick) {
      if (wt(t) < 3)
        continue;
      U f = forced;
      if (wt(t & ~y) == 1) {
        if (f && f != (t & ~y))
          continue;
        f = t & ~y;
      }
      vector<U> more;
      bool ok = true;
      for (U z : w)
        if (t & ~z) {
          U v = z & (~t | H);
          if (wt(v) < 3) {
            ok = false;
            break;
          }
          more.push_back(v);
        }
      if (ok) {
        B.push_back(t);
        bool good = admissible(y) && possible(more, left - 1, y, f);
        B.pop_back();
        if (good)
          return true;
      }
    }
    return false;
  }
  bool accepts(const vector<U> &w, U y) {
    U f = 0;
    for (U h : B)
      if (wt(h & ~y) == 1) {
        if (f && f != (h & ~y))
          return false;
        f = h & ~y;
      }
    vector<U> rem;
    for (U x : w) {
      U z = x | y;
      bool hit = false;
      for (U h : B)
        if (!(h & ~z)) {
          hit = true;
          break;
        }
      if (!hit)
        rem.push_back(z & (~used | H));
    }
    return admissible(y) && possible(rem, 8 - B.size(), y, f);
  }
  void run(string line) {
    parse(line);
    cout << line;
    U fresh = (~taken) & ~H;
    if (wt(fresh) < 2)
      throw runtime_error("no fresh");
    for (int i = 0; i < 5; i++) {
      cout << " ;";
      vector<U> w{0};
      for (int j = 0; j < 5; j++)
        if (j != i) {
          vector<U> t;
          for (U q : w)
            for (int k = j * 3; k < 3 * j + 3; k++)
              t.push_back(q | a[k]);
          w.swap(t);
        }
      for (U q = freecols;; q &= q - 1) {
        for (U r = q & (q - 1);; r &= r - 1) {
          U y = low(q) | low(r);
          bool ok = true, more = false;
          for (auto v : a)
            if (wt(v & y) == 2)
              ok = false;
          if (ok)
            for (auto v : w) {
              U z = v | y;
              bool hit = false;
              for (U h : B)
                if (!(h & ~z)) {
                  hit = true;
                  break;
                }
              if (!hit) {
                more = true;
                if (B.size() == 8 || wt(z & (~used | H)) < 1 + wt(y)) {
                  ok = false;
                  break;
                }
              }
            }
          U p = y;
          for (U v = fresh; wt(p) < 2; v &= v - 1)
            p |= low(v);
          if (ok && match(i, p) && accepts(w, p))
            cout << ' ' << (more ? "-" : "+") << p;
          if (!r)
            break;
        }
        if (!q)
          break;
      }
    }
    cout << '\n';
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  ifstream all(argv[1]);
  string line;
  if (!all)
    return 2;
  while (getline(all, line)) {
    Extra e;
    e.parse(line);
    alive.insert(e.canon());
    for (auto &v : e.a)
      if ((v & H) == X || (v & H) == Y)
        v ^= H;
    alive.insert(e.canon());
  }
  while (getline(cin, line)) {
    Extra e;
    e.run(line);
  }
}
