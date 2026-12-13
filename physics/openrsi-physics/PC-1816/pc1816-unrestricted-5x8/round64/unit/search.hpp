// Clauses use signed variable numbers. Learned clauses are obtained by
// resolving falsified clauses against unit reasons in reverse trail order.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Enable assertions"
#endif
using namespace std;
using List = vector<int>;
struct Solver {
  int mode=2;
  int originals=0; int n = 0, head = 0, conflicts = 0;
  vector<List> clauses, watch;
  List trail, cut, val, lev, reason, seen, phase;
  vector<uint64_t> activity;
  uint64_t step = 1ULL << 20;
  int var() { return ++n; }
  static int id(int l) { return 2 * abs(l) + (l < 0); }
  int value(int l) const { return l < 0 ? -val[-l] : val[l]; }
  void enqueue(int l, int r) {
    assert(value(l) == 0);
    int v = abs(l);
    val[v] = phase[v] = l < 0 ? -1 : 1;
    lev[v] = cut.size();
    reason[v] = r;
    trail.push_back(l);
  }
  void add(List c) { clauses.push_back(c); }
  void attach(int j) {
    List &c = clauses[j];
    assert(!c.empty());
    if (c.size() >= 2) {
      watch[id(c[0])].push_back(j);
      watch[id(c[1])].push_back(j);
    }
  }
  // Consume all propagated assignments up to the first contradiction.
  int propagate() {
    while (head < int(trail.size())) {
      int l = -trail[head++];
      List &w = watch[id(l)];
      for (int k = 0; k < int(w.size());) {
        int r = w[k];
        List &c = clauses[r];
        if (c[0] == l)
          swap(c[0], c[1]);
        assert(c[1] == l);
        if (value(c[0]) == 1) {
          k++;
          continue;
        }
        int i = 2;
        while (i < int(c.size()) && value(c[i]) < 0)
          i++;
        if (i < int(c.size())) {
          swap(c[1], c[i]);
          watch[id(c[1])].push_back(r);
          w[k] = w.back();
          w.pop_back();
          continue;
        }
        if (value(c[0]) < 0)
          return r;
        enqueue(c[0], r);
        k++;
      }
    }
    return -1;
  }
  void back(int k) {
    if (k < int(cut.size())) {
      while (int(trail.size()) > cut[k]) {
        val[abs(trail.back())] = 0;
        trail.pop_back();
      }
      cut.resize(k);
      head = trail.size();
    }
  }
  void learn(int r) {
    int pos = trail.size(), need = 0, pivot = 0, dl = cut.size(), target = 0;
    List c(1); // c[0] will be the final implication.
    while (true) {
      assert(r >= 0);
      bool found = !pivot;
      for (int l : clauses[r]) {
        if (l == pivot) {
          found = true;
          continue;
        }
        int v = abs(l);
        assert(value(l) < 0);
        if (seen[v] || !lev[v])
          continue;
        seen[v] = 1;
        activity[v] += step;
        if (lev[v] == dl)
          need++;
        else {
          c.push_back(l);
          if (lev[v] > target) {
            swap(c[1], c.back());
            target = lev[v];
          }
        }
      }
      assert(found && need > 0);
      do {
        assert(pos > 0);
        pivot = trail[--pos];
      } while (!seen[abs(pivot)]);
      seen[abs(pivot)] = 0;
      if (--need == 0) {
        c[0] = -pivot;
        break;
      }
      r = reason[abs(pivot)];
    }
    if (mode){
    // Shrink the clause by valid resolutions in reverse depth order.
    vector<int> compact(1,c[0]);
    target = 0;
    for(int i=1;i<(int)c.size();i++){
      int l=c[i];
      int r=reason[abs(l)];
      bool keep=r<0;
      if (!keep){
       bool has=false;
       for(int z:clauses[r]){
         if(z==-l) has=true;
         else {
           assert(value(z)<0);
           if(lev[abs(z)] && !seen[abs(z)])keep=true;
         }
       }
       assert(has);
      }
      if(keep) {
       compact.push_back(l);
       if (lev[abs(l)]>target){
         swap(compact[1],compact.back());target=lev[abs(l)];
       }
      }
    }
    for (int l : c)
      seen[abs(l)] = 0;
    c.swap(compact);
    }else for(int l:c)seen[abs(l)]=0;
    back(target);
    int j = clauses.size();
    add(c);
    attach(j);
    enqueue(c[0], j);
    step += step / 19;
    if (step > (1ULL << 48)) {
      step >>= 20;
      for (auto &x : activity)
        x >>= 20;
    }
  }
  // 0 = UNSAT, 1 = SAT, 2 = diagnostic cutoff.
  int solve(int limit) {
    watch.resize(2 * n + 2);
    lev = val = reason = seen = List(n + 1);
    phase = List(n + 1, -1);
    activity.resize(n + 1);
    for (int j = 0; j < int(clauses.size()); j++) {
      auto &c = clauses[j];
      attach(j);
      if (c.size() == 1) {
        if (value(c[0]) < 0)
          return 0;
        if (!value(c[0]))
          enqueue(c[0], j);
      }
    }
    originals=clauses.size();
    for (;;) {
      int r = propagate();
      if (r >= 0) {
        if (cut.empty())
          return 0;
        if (++conflicts > limit)
          return 2;
        learn(r);
        if (conflicts % (mode==2?300:mode?500:400) == 0) back(0);
        if (mode==2 && conflicts % 5000==0){
          back(0);
          vector<char> keep(clauses.size(),0);
          for(int l:trail)if(reason[abs(l)]>=0)keep[reason[abs(l)]]=1;
          for(int j=originals;j<(int)clauses.size();j++)
            if(!keep[j]&&clauses[j].size()>7&&j<int(clauses.size())-3000)clauses[j].clear();
          for(auto &w:watch){
            size_t nleft=0;
            for(int j:w)if(!clauses[j].empty())w[nleft++]=j;
            w.resize(nleft);
          }
        }
        continue;
      }
      // Scores are only a variable-order heuristic.
      int i = 0;
      for (int k = 1; k <= n; k++)
        if (!val[k] && (!i || activity[k] > activity[i]))
          i = k;
      if (!i)
        return 1;
      cut.push_back(trail.size());
      enqueue(i * phase[i], -1);
    }
  }
};
