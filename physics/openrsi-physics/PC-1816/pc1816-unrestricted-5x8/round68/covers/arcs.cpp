// Conic occupancy and ordered covers. No coordinates or angular tolerances.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

static int size_of(int s) { return __builtin_popcount(unsigned(s)); }
static int low(int s) { return s & -s; }

template<int N> class Check {
  static constexpr int end = 1 << N, all = end - 1;
  static constexpr int limit = N <= 9 ? 8 : 5;
  using Set = bitset<end>;
  using Arcs = bitset<N*(N-1)*(N-2)*(N-3)/24>;
  vector<int> choices;
  vector<Set> next = vector<Set>(end);
  vector<Arcs> omitted = vector<Arcs>(end);
  vector<Set> witnesses;
  array<int, limit> picked{};
  uint64_t calls = 0;
  uint64_t leaves = 0;

  static int rotate(int s) { return ((s << 1) & all) | (s >> (N-1)); }

  // The pair difference may have either sign on shared coordinates.
  // There must be at least six cyclic sign changes after dropping zeros.
  static bool alternating(int a, int b) {
    if (size_of(a | b) < 6) return false;
    int common = a & b;
    for (int x = common;; x = (x-1) & common) {
      int t = (a & ~b) | x, d = 0;
      for (int u = a | b; u; u -= low(u)) {
        int i = low(u), j = u == i ? low(a | b) : low(u-i);
        d += bool(t & i) != bool(t & j);
      }
      if (d >= 6) return true;
      if (!x) break;
    }
    return false;
  }

  static bool misses_arc(int mask, int cuts) {
    for (int u = cuts; u; u -= low(u)) {
      int bit = low(u);
      if (mask & bit) continue;
      do { bit = rotate(bit); } while (!(bit & (mask | cuts)));
      if (!(bit & mask)) return true;
    }
    return false;
  }

  void search(int k, const Set &available, const Arcs &live,
              int used, int absent, int twice) {
    ++calls;
    if (k >= 5 && used == all && twice == all) {
      ++leaves;
      if (live.none()) throw runtime_error("no covering partition");
    }
    if (k == limit || available.none()) return;
    // At the last input any still successful partition must be spoiled.
    Set todo = available;
    if (k+1 == limit) {
      for (size_t t=0; t<witnesses.size(); ++t) if (live[t]) {
        todo &= witnesses[t];
        if (todo.none()) return;
      }
    }
    for (int i = (k ? picked[k-1]+1 : 1); i<end; ++i) if (todo[i]) {
      if (!k) {
        int x = rotate(i);
        while (x > i) x = rotate(x);
        if (x < i) continue;
      }
      bool good = true;
      for (int a=0; good && a<k; ++a)
        for (int b=0; good && b<a; ++b) {
          int u = i | picked[a] | picked[b];
          if (size_of(u) < 7) good = false;
          if (limit == 5)
            for (int c=0; c<b; ++c)
              if (size_of(u | picked[c]) < 8) good = false;
        }
      if (!good) continue;
      picked[k] = i;
      search(k+1, available & next[i], live & ~omitted[i],
             used | i, absent | (all ^ i), twice | (absent & ~i));
    }
  }

 public:
  void run() {
    Set available;
    for (int i=1; i<end; ++i) if (3<=size_of(i) && size_of(i)<=5) {
      choices.push_back(i);
      available.set(i);
    }
    for (int i : choices)
      for (int j : choices)
        if (j > i && alternating(i, j)) next[i].set(j);
    for (int cuts=1; cuts<end; ++cuts) if (size_of(cuts)==4) {
      Set spoils;
      for (int i : choices) if (misses_arc(i, cuts)) {
        omitted[i].set(witnesses.size());
        spoils.set(i);
      }
      witnesses.push_back(spoils);
    }
    Arcs live;
    live.set();
    if (live.size() != witnesses.size()) throw runtime_error("cut count");
    search(0, available, live, 0, 0, 0);
    cout << "PASS " << N << " rays, up to " << limit << " inputs, "
         << calls << " calls, " << leaves << " eligible families visited" << endl;
  }
};
int main() {
  Check<8>().run();
  Check<9>().run();
  Check<10>().run();
  Check<11>().run();
}
