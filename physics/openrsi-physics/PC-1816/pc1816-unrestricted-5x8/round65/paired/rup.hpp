// Check reverse unit propagation independently of the SAT solver.
// No inference depends on the solver's SAT/UNSAT status.
#include <algorithm>
#include <cassert>
#include <charconv>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions.
#endif
using namespace std;
using List = vector<int>;

struct Checker {
  int n;
  List values, trail;
  size_t head = 0;
  vector<List> watch, clauses;
  // Original sorted clause -> multiplicity and index of its live copy.
  map<List, pair<int, int>> index;
  bool conflict = false;
  explicit Checker(int n) : n(n), values(n + 1), watch(2 * n + 2) {}
  int id(int l) const { return 2 * abs(l) + (l < 0); }
  int value(int l) const { return l > 0 ? values[l] : -values[-l]; }
  void set_true(int l) {
    assert(!value(l));
    values[abs(l)] = l > 0 ? 1 : -1;
    trail.push_back(l);
  }
  // Return false only on a fully falsified clause.
  bool propagate() {
    while (head < trail.size()) {
      int l = -trail[head++];
      auto &w = watch[id(l)];
      for (size_t k = 0; k < w.size();) {
        auto &c = clauses[w[k]];
        if (c.empty()) {
          w[k] = w.back();
          w.pop_back();
          continue;
        }
        if (c[0] == l)
          swap(c[0], c[1]);
        assert(c[1] == l);
        if (value(c[0]) > 0) {
          k++;
          continue;
        }
        size_t i = 2;
        while (i < c.size() && value(c[i]) < 0)
          i++;
        if (i < c.size()) {
          swap(c[1], c[i]);
          watch[id(c[1])].push_back(w[k]);
          w[k] = w.back();
          w.pop_back();
          continue;
        }
        if (value(c[0]) < 0)
          return false;
        set_true(c[0]);
        k++;
      }
    }
    return true;
  }
  bool rup(const List &c) {
    size_t mark = trail.size();
    assert(head == mark);
    bool fail = false;
    for (int l : c) {
      if (value(l) > 0) {
        fail = true;
        break;
      }
      if (!value(l))
        set_true(-l);
    }
    if (!fail)
      fail = !propagate();
    while (trail.size() > mark) {
      values[abs(trail.back())] = 0;
      trail.pop_back();
    }
    head = mark;
    return fail;
  }

  void install(List c, bool original) {
    if (conflict)
      return;
    for (int l : c)
      assert(l && l >= -n && l <= n);
    sort(c.begin(), c.end());
    c.erase(unique(c.begin(), c.end()), c.end());
    if (any_of(c.begin(), c.end(), [&](int l) { return value(l) > 0; }))
      return;
    auto &slot = index[c];
    if (slot.first++ > 0)
      return;
    // Permanent unit implications remain valid even after deletions.
    c.erase(remove_if(c.begin(), c.end(), [&](int l) { return value(l) < 0; }),
            c.end());
    if (!original && !rup(c)) {
      cerr << "Rejected proof step" << endl;
      exit(1);
    }
    if (c.empty()) {
      conflict = true;
      return;
    }
    slot.second = clauses.size();
    if (c.size() == 1) {
      set_true(c[0]);
      if (!propagate())
        conflict = true;
    } else {
      watch[id(c[0])].push_back(slot.second);
      watch[id(c[1])].push_back(slot.second);
    }
    clauses.push_back(std::move(c));
  }

  void erase(List c) {
    sort(c.begin(), c.end());
    c.erase(unique(c.begin(), c.end()), c.end());
    auto it = index.find(c);
    if (it != index.end() && !--it->second.first) {
      List().swap(clauses[it->second.second]);
      index.erase(it);
    }
  }

  int check(const string &key) {
    string s;
    int line = 0;
    while (getline(cin, s)) {
      if (conflict)
        continue;
      line++;
      const char *p = s.data();
      const char *end = p + s.size();
      bool deletion = p < end && *p == 'd';
      if (deletion)
        p++;
      List c;
      while (true) {
        while (p < end && *p == ' ')
          p++;
        int l = 0;
        auto result = from_chars(p, end, l);
        if (result.ec != errc() || l < -n || l > n)
          return 1;
        p = result.ptr;
        if (!l)
          break;
        c.push_back(l);
      }
      if (p != end)
        return 1;
      if (deletion)
        erase(std::move(c));
      else
        install(std::move(c), false);
    }
    if (!conflict) {
      cerr << "Missing root conflict" << endl;
      return 1;
    }
    cout << "PASS " << key << " after " << line << " proof lines" << endl;
    return 0;
  }
};
