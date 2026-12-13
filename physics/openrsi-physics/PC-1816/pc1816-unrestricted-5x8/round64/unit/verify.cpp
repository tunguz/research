#include "search.hpp"
using Grid = vector<List>;
struct Test : Solver {
  void lex(List a, List b) {
    int q = var();
    add({q});
    for (int i = 0; i < int(a.size()); i++) {
      int l = a[i], r = b[i];
      add({-q, -l, r});
      int t = var();
      add({-q, l, r, t});
      add({-q, -l, -r, t});
      q = t;
    }
  }
  void rules(Grid A, Grid B, Grid E, List u, bool transpose) {
    // An input lists its three plane rays first and its axis (if kept) last.
    // Assign the first outgoing trine labels in target order.
    List src(4, -1), cnt(4);
    for (int j = 0; j < int(u.size()); j++) {
      int i = u[j];
      src[j] = A[i][cnt[i]++];
      assert(cnt[i] <= 3);
    }
    for (int i = 0; i < 4; i++)
      for (int t = cnt[i] + 1; t < 3; t++)
        lex(E[A[i][t - 1]], E[A[i][t]]);
    // Sort the unused trine labels, then untouched input groups.
    int old = -1;
    for (int i = 0; i < 4; i++)
      if (mode && A[i].size() == 3 && !cnt[i]) {
        if (old >= 0) {
          if (!transpose)
            lex(E[A[old][0]], E[A[i][0]]);
          else {
            List l, r;
            for (int j = 0; j < int(E[0].size()); j++)
              for (int k = 0; k < 3; k++) {
                l.push_back(E[A[old][k]][j]);
                r.push_back(E[A[i][k]][j]);
              }
            lex(l, r);
          }
        }
        old = i;
      }
    // Positive frame cancellation forbids exactly two trine hits.
    for (int y = 0; y < 4; y++) {
      auto &g = B[y];
      for (int i = 0; i < int(E.size()); i++) {
        auto &r = E[i];
        if(mode==3 && i%4==3 && y>=int(u.size())) {
          for(int a=0;a<3;a++)
            add({-r[g[(a+1)%3]],-r[g[(a+2)%3]],r[g[a]]});
          add({-r[g[0]],-r[g[1]],-r[g[3]]});
        } else if (i == src[y]) {
          for (int k = 0; k < 3; k++)
            add({r[g[k]]});
          add({-r[g[3]]});
        } else
          for (int h = 0; h < 3; h++)
            for (int k = 0; k < h; k++)
              add({-r[g[h]], -r[g[k]]});
      }
    }
    // Common G on all forced pairs.
    if (mode) for (int j=0;j<(int)u.size();j++)for(int k=0;k<j;k++){
      int a=E[src[j]][B[k][3]], b=E[src[k]][B[j][3]];
      add({-a,b});add({-b,a});
    }

    // Propagate Gram cancellation through adjacent trine columns.
    if (mode==2) for (int y=0;y<(int)u.size();y++){
      auto p=src[y];
      for(int z=0;z<(int)u.size();z++)if(z!=y){
       auto &g=B[z];
       for(int i=0;i<(int)E.size();i++)if(i!=p && i!=src[z])
         for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
            add({-E[i][B[y][3]],-E[i][g[a]],-E[p][g[b]],-E[p][g[3]]});
            add({-E[i][B[y][3]],-E[i][g[a]],-E[p][g[b]],-E[i][g[3]]});
         }
      }
    }
    // Every word needs a blocker.
    for (int a : A[0])
      for (int b : A[1])
        for (int c : A[2])
          for (int d : A[3]) {
            List block;
            for(int y=0;y<4;y++) {auto &g=B[y];
              int p = var();
              block.push_back(p);
              if(mode==2 && src[y]!=a&&src[y]!=b&&src[y]!=c&&src[y]!=d){
               List w={a,b,c,d};
               for(int i:w)for(int k:w)if(i<k){
                add({-p,E[i][g[0]],E[i][g[1]],E[i][g[2]],E[k][g[0]],E[k][g[1]],E[k][g[2]]});
               }
              }
              for (int j : g)
                add({-p, E[a][j], E[b][j], E[c][j], E[d][j]});
            }
            add(block);
          }
  }
  int run(List u, List v, int limit = 400000) {
    Grid A(4), B(4);
    int m = 0, n = 0;
    for (int i = 0; i < 4; i++) {
      for (int k = 0; k < 3 + (mode==3 || i < int(v.size())); k++)
        A[i].push_back(m++);
      for (int k = 0; k < 3 + (mode==3 || i < int(u.size())); k++)
        B[i].push_back(n++);
    }
    Grid E(m, List(n)), F(n, List(m));
    for (int i = 0; i < m; i++)
      for (int j = 0; j < n; j++)
        F[j][i] = E[i][j] = var();
    // Two same-side positions share at most one hit.
    for (int i = 0; i < m; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < n; k++)
          for (int l = 0; l < k; l++)
            add({-E[i][k], -E[i][l], -E[j][k], -E[j][l]});

    List pa, pb, ca(4), cb(4);
    for(int g:u) pa.push_back(A[g][ca[g]++]);
    for(int g:v) pb.push_back(B[g][cb[g]++]);
    for(int x=0;x<(int)v.size();x++)for(int y=0;y<(int)u.size();y++){
      // determinant propagation
      if(mode && u[y]!=x && v[x]!=y)
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
          add({-E[pa[y]][pb[x]],-E[A[x][i]][B[y][j]]});
    }
    if(mode==3) for(auto G:{E,F}) for(auto row:G) for(int i=0;i<16;i++){
      List c;for(int j=0;j<16;j++)if(i!=j)c.push_back(row[j]);add(c);
    }
    rules(A, B, E, u, false);
    rules(B, A, F, v, true);
    int res = solve(limit);
    for (int k : u)
      cout << k;
    cout << " / ";
    for (int k : v)
      cout << k;
    cout << " " << res << " " << conflicts << endl;
    return res;
  }
};



int main(int argc,char **argv) {
  if(argc!=5)return 1;
  Test t;
  List u,v;
  for(char c:string(argv[1]))u.push_back(c-'0');
  for(char c:string(argv[2]))v.push_back(c-'0');
  t.mode=atoi(argv[3]);
  return t.run(u,v,atoi(argv[4]));
}
