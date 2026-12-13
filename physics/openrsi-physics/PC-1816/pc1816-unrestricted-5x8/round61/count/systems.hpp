// Enumerate the masks with at least two hits in one Bob measurement.
// Adapted from Round 52 to include smaller same-input pair quotas.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
inline int pc(int x) { return __builtin_popcount(unsigned(x)); }
using Vec = vector<int>;
struct Group {
  int n = 0;
  int m[6] = {}; // masks
  int d[6] = {}; // slot degrees within this group
};

template <int K> struct Systems {
  static_assert(K >= 3 && K <= 5);
  static constexpr int size = 1 << K;
  vector<Vec> permutations, representatives;
  int pairs[size] = {};

  // Require a lexicographically least sorted sequence of masks at each prefix.
  void enumerate(Vec &masks, int start, int used) {
    for (auto &p : permutations) {
      Vec image;
      for (int x : masks)
        image.push_back(p[x]);
      sort(image.begin(), image.end());
      if (image < masks)
        return;
    }
    representatives.push_back(masks);
    for (int a = start; a < size; a++)
      if (pc(a) >= 2 && pc(a) < K && !(pairs[a] & used)) {
        masks.push_back(a);
        enumerate(masks, a + 1, used | pairs[a]);
        masks.pop_back();
      }
  }
  Systems() {
    Vec p(K);
    iota(p.begin(), p.end(), 0);
    do {
      Vec r(size);
      for (int a = 1; a < size; a++)
        r[a] = r[a & (a - 1)] | (1 << p[__builtin_ctz(a)]);
      permutations.push_back(r);
    } while (next_permutation(p.begin(), p.end()));
    for (int a = 1; a < size; a++) {
      int bit = 0;
      for (int i = 0; i < K; i++)
        for (int j = 0; j < i; j++)
          pairs[a] |= ((a >> i) & (a >> j) & 1) << bit++;
    }
    Vec v;
    enumerate(v, 1, 0);
  }

  template <class Check> void run(Check &check, const Vec &masks) const {
    vector<Vec> aut;
    for (auto &p : permutations) {
      Vec b;
      for (int x : masks) {
        auto it = find(masks.begin(), masks.end(), p[x]);
        if (it == masks.end())
          break;
        b.push_back(int(it - masks.begin()));
      }
      if (b.size() == masks.size())
        aut.push_back(b);
    }
    Vec colors(masks.size());
    array<Group, 4> groups{};
    auto dfs = [&](auto &&self, int i, int next) -> void {
      if (i == int(masks.size())) {
        for (auto &p : aut) {
          int id[4] = {-1, -1, -1, -1}, n = 0;
          for (int j = 0; j < i; j++) {
            int a = colors[p[j]];
            if (id[a] < 0)
              id[a] = n++;
            if (id[a] < colors[j])
              return;
            if (id[a] > colors[j])
              break;
          }
        }
        check(groups);
        return;
      }
      int x = masks[i];
      for (int j = 0; j <= next && j < 4; j++) {
        Group &g = groups[j];
        if (g.n >= K)
          continue;
        bool valid = true;
        for (int h = 0; h < K; h++)
          if ((x >> h & 1) && g.d[h] == 4)
            valid = false;
        if (!valid)
          continue;
        for (int h = 0; h < K; h++)
          g.d[h] += x >> h & 1;
        g.m[g.n++] = x;
        colors[i] = j;
        self(self, i + 1, max(next, j + 1));
        g.m[--g.n] = 0;
        for (int h = 0; h < K; h++)
          g.d[h] -= x >> h & 1;
      }
    };
    dfs(dfs, 0, 0);
  }
};
