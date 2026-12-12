// Reverse unit propagation. Input is the original clauses, followed by
// additions ("a literals") and optional deletions ("d clause IDs").
#include <algorithm>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Clause = vector<int>;
int n;
vector<Clause> clauses(1); // 1-based IDs, empty entry marks a deletion
vector<vector<int>> watching;
vector<int> units;
vector<int> values, trail;

void require(bool condition) {
  if (!condition)
    throw runtime_error("invalid RUP certificate");
}

// Return false if both signs are assigned.
bool assign_lit(int lit) {
  if (values[n + lit])
    return values[n + lit] > 0;
  values[n + lit] = 1;
  values[n - lit] = -1;
  trail.push_back(lit);
  return true;
}
bool conflict(const Clause &lemma) {
  for (int t : trail)
    values[n + t] = values[n - t] = 0;
  trail.clear();
  for (int t : lemma)
    if (!assign_lit(-t))
      return true;
  for (int id : units)
    if (!clauses[id].empty() && !assign_lit(clauses[id][0]))
      return true;
  for (size_t i = 0; i < trail.size(); ++i) {
    int dead = -trail[i];
    auto &list = watching[n + dead];
    for (size_t k = 0; k < list.size();) {
      int id = list[k];
      Clause &c = clauses[id];
      if (!c.empty()) {
        // Keep the two watched literals at indices 0 and 1.
        require(c.size() >= 2);
        if (c[1] != dead)
          swap(c[0], c[1]);
        require(c[1] == dead);
        if (values[n + c[0]] > 0) {
          k++;
          continue;
        }
        size_t t = 2;
        while (t < c.size() && values[n + c[t]] < 0)
          t++;
        if (t == c.size()) {
          // Every literal except c[0] is false.
          if (!assign_lit(c[0]))
            return true;
          k++;
          continue;
        }
        swap(c[1], c[t]);
        watching[n + c[1]].push_back(id);
      }
      list[k] = list.back();
      list.pop_back();
    }
  }
  return false;
}
void append(Clause c) {
  int id = clauses.size();
  if (c.size() == 1)
    units.push_back(id);
  else
    for (int i = 0; i < 2; i++)
      watching[n + c[i]].push_back(id);
  clauses.push_back(std::move(c));
}
int main() {
  int m;
  require(bool(cin >> n >> m) && n > 0 && n < 1000000 && m > 0);
  values.resize(2 * n + 1);
  watching.resize(2 * n + 1);
  string line;
  getline(cin, line);
  int additions = 0;
  bool proved = false;
  while (getline(cin, line)) {
    istringstream s(line);
    char op = 'b';
    if (int(clauses.size()) > m) {
      require(bool(s >> op) && (op == 'a' || op == 'd'));
    }
    int t;
    Clause c;
    while ((s >> ws) && !s.eof()) {
      require(bool(s >> t));
      if (op == 'd') {
        require(t > 0 && size_t(t) < clauses.size());
        clauses[t].clear();
      } else {
        require(-n <= t && t <= n && t != 0);
        c.push_back(t);
      }
    }
    if (op == 'd')
      continue;
    require(!proved);
    if (op == 'a') {
      require(conflict(c));
      additions++;
      if (c.empty()) {
        proved = true;
        continue;
      }
    }
    require(!c.empty());
    append(std::move(c));
  }
  require(proved);
  cout << "PASS 4x4 RUP additions " << additions
       << " including the empty clause" << endl;
}
