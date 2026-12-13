#pragma once
#include "systems.hpp"
#include <map>

// Key = score, long doubles, long triples, short pairs, long-long and
// short-long cross totals. The labeled detail gives pairs and triples in
// each long list, its cross total with the short list and the three
// separate long-long cross totals.
using Key = array<int, 6>;
using Detail = array<int, 12>;
using Table = map<Key, set<Detail>>;

struct Join {
  Price r;
  int target, ordinary_max;
  long long candidates = 0;
  vector<Key> ordinary;
  const Table &specials;
  const Table &others;
  array<const set<Detail> *, 4> path{};

  bool detailed(int t, Detail budget,
                const array<const set<Detail> *, 4> &choices) const {
    if (t == 4)
      return true;
    for (auto &d : *choices[t]) {
      Detail rest = budget;
      bool ok = true;
      for (int j = 0; j < 12; j++) {
        rest[j] -= d[j];
        if (rest[j] < 0) {
          ok = false;
          break;
        }
      }
      if (ok && detailed(t + 1, rest, choices))
        return true;
    }
    return false;
  }
  void search(int t, int first, Key total) {
    if (t == 4) {
      if (total[0] + r.w2 * total[1] + r.w3 * total[2] + r.v2 * total[3] +
              r.C * total[4] + r.Cs * total[5] <
          192 * r.D)
        return;
      candidates++;
      auto choices = path;
      sort(choices.begin(), choices.end(),
           [](auto a, auto b) { return a->size() < b->size(); });
      if (detailed(0, {6, 6, 6, 1, 1, 1, 12, 12, 12, 16, 16, 16}, choices))
        throw runtime_error("compatible profiles");
      return;
    }
    for (int i = first; i < (int)ordinary.size(); i++) {
      auto &k = ordinary[i];
      Key z;
      for (int j = 0; j < 6; j++)
        z[j] = total[j] + k[j];
      if (z[0] + (3 - t) * ordinary_max < target)
        break;
      if (z[1] + 3 * z[2] > 18 || z[2] > 3 || z[3] > 3 || z[4] > 48 ||
          z[5] > 36)
        continue;
      path[t] = &others.at(k);
      search(t + 1, i, z);
    }
  }
  void run() {
    for (auto &e : others)
      ordinary.push_back(e.first);
    reverse(ordinary.begin(), ordinary.end());
    for (auto &e : specials) {
      path[0] = &e.second;
      search(1, 0, e.first);
    }
  }
};
