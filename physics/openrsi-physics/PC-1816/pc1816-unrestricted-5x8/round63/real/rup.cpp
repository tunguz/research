// Certify every added clause by reverse unit propagation. No deletion or RAT.
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void check(bool b) {
  if (!b) throw runtime_error("invalid input or failed RUP");
}
using Clause = vector<int>;
struct Proof {
  int n;
  vector<Clause> clauses, watch;
  vector<int> units, trail;
  vector<char> val;
  explicit Proof(int n) : n(n), watch(2*n), val(2*n) {}
  Clause read() {
    Clause c;
    int x;
    while (true) {
      check(bool(cin >> x) && x >= -n && x <= n);
      if (!x) return c;
      c.push_back(2*(abs(x)-1) + (x < 0));
    }
  }
  void insert(Clause c) {
    check(!c.empty());
    if (c.size()==1) { units.push_back(c[0]); return; }
    watch[c[0]].push_back(clauses.size());
    watch[c[1]].push_back(clauses.size());
    clauses.push_back(std::move(c));
  }
  bool settrue(int x) {
    if (val[x^1]) return false;
    if (!val[x]) { val[x]=1; trail.push_back(x); }
    return true;
  }
  bool conflict(const Clause& added) {
    for (int x:trail) val[x]=0;
    trail.clear();
    for (int x:added) if (!settrue(x^1)) return true;
    for (int x:units) if (!settrue(x)) return true;
    for (size_t i=0; i<trail.size(); ++i) {
      int f=trail[i]^1;
      auto &w=watch[f];
      for (size_t k=0;k<w.size();) {
        Clause &c=clauses[w[k]];
        if (c[0]==f) swap(c[0],c[1]);
        check(c[1]==f);
        if (val[c[0]]) { k++; continue; }
        size_t j=2;
        while (j<c.size() && val[c[j]^1]) j++;
        if (j<c.size()) {
          swap(c[1],c[j]);
          watch[c[1]].push_back(w[k]);
          w[k]=w.back();
          w.pop_back();
        } else {
          if (!settrue(c[0])) return true;
          k++;
        }
      }
    }
    return false;
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int tasks=0,total=0;
  string name;
  while (true) {
    check(bool(cin>>name));
    if (name=="end") break;
    int n,m,r;
    check(bool(cin>>n>>m>>r) && n>0 && n<10000 && m>0 && r>0 && r<1000000);
    Proof p(n);
    for (int i=0;i<m;i++) p.insert(p.read());
    for (int i=0;i<r;i++) {
      auto c=p.read();
      if (!p.conflict(c)) {
        cerr<<"failed task "<<tasks<<" ("<<name<<"), clause "<<i<<endl;
        return 1;
      }
      check(c.empty()==(i==r-1));
      if (!c.empty()) p.insert(std::move(c));
    }
    tasks++;
    total+=r;
  }
  check(tasks==35 && !(cin>>name));
  cout<<"PASS "<<tasks<<" infeasible support tests, "<<total<<" RUP clauses\n";
}
