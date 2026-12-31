// Full convolution, no elimination code.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
void need(bool ok){ if(!ok) throw runtime_error("invalid input"); }
int num(istream& f){ int n; need(bool(f>>n)); return n; }
array<int,17*17*17> base;
array<int,33*33*17*17> hi;
// Weight 32 determines r. Split h,g,e from b,a,d,Z.
// Within each group mixed radices make multiplication addition.
// Order the second group by degree so each first-group key has a fixed block.
int layout() {
    array<int,33> size{};
    int n=0;
    for(int w=0;w<=32;++w){
        for(int z=0;2*z<=w;++z)
        for(int d=0;2*d+2*z<=w;++d)
        for(int b=0;b<=w-2*d-2*z;++b){
            int a=w-b-2*d-2*z;
            hi[b+33*(a+33*(d+17*z))]=n++;
        }
        size[w]=n;
    }
    n=0;
    for(int j=0;j<int(base.size());++j){
        int w=2*(j%17+j/17%17+j/289);
        if(w<=32){ base[j]=n; n+=size[32-w]; }
    }
    return n;
}
struct Term{ int l,h,c; };
Term term(U m,int c,int w){
    int p[8];
    for(auto &x:p){ x=m%64; m>>=6; }
    need(!m && w==2*(p[0]+p[1]+p[2]+p[5]+p[7])+p[3]+p[4]+p[6]);
    return {p[0]+17*(p[1]+17*p[2]),p[3]+33*(p[4]+33*(p[5]+17*p[7])),c};
}
int idx(Term u){ return base.at(u.l)+hi.at(u.h); }
int main(int argc,char**argv){
    need(argc==4);
    const int q=stoi(argv[1]), n=q?8:7;
    ifstream in(argv[2]),co(argv[3]);
    const int weights[]={2,2,2,1,1,2,1,2};
    for(istream* s:{&in,&co}){
        need(num(*s)==n);
        for(int j=0;j<n;++j) need(num(*s)==weights[j]);
    }
    need(num(co)==(q?16:8) && num(co)==32);
    vector<int64_t> acc(layout(),0);
    const int deg[]={4,4,6,8,8,10,10,14,16,20,22,26,28,32,34};
    long long pairs=0;
    for(int j=q?0:1;j<15;++j){
        // The two unused rows have zero cofactors. No pressure
        // or generator data at orders 32 and 34 are needed.
        if(deg[j]>=32){
            need(num(co)==j-(q?0:1) && num(co)==32-deg[j] && num(co)==0);
            continue;
        }
        int w=num(in),ng=num(in);
        need(w==deg[j]&&ng>0&&ng<1000000);
        need(num(co)==j-(q?0:1)&&num(co)==32-w);
        int nc=num(co);
        need(nc>=0&&nc<1000000&&(w<32||nc==0));
        auto get=[&](istream& s,int wt){
            U m; need(bool(s>>m)&& !(m>>(6*n)));
            int c=num(s); need(c==1||c==2);
            return term(m,c,wt);
        };
        vector<Term> g;
        for(int k=0;k<ng;++k) g.push_back(get(in,w));
        for(int k=0;k<nc;++k){
            auto t=get(co,32-w);
            for(auto u:g)
                acc.at(base[t.l+u.l]+hi[t.h+u.h])+=t.c*u.c;
        }
        pairs+=1LL*ng*nc;
    }
    need(num(in)==-32);
    int count=num(in);
    need(count>0 && count<1000000);
    map<U,int> query;
    for(int j=0;j<count;++j){
        U m;
        need(bool(in>>m) && !(m>>(6*n)));
        int c=num(in);
        need((c==1||c==2) && query.emplace(m,c).second);
        acc.at(idx(term(m,c,32)))-=c;
    }
    string extra; need(!(in>>extra)&&!(co>>extra));
    if(q) need(query==map<U,int>{{16ULL<<42,1}});
    else{
        // At i=b²+e and c=2r the formula for T4 reduces to
        // e²+2h²+dr²+er²+r⁴ over F_3.
        const U h=1,e=1ULL<<12,d=1ULL<<30,r=1ULL<<36;
        map<U,int> t4{{2*e,1},{2*h,2},{d+2*r,1},{e+2*r,1},{4*r,1}};
        map<U,int> f{{0,1}};
        for(int k=0;k<8;++k){
            map<U,int> a;
            for(auto [m,c]:f)for(auto [v,x]:t4)a[m+v]=(a[m+v]+c*x)%3;
            f.swap(a);
        }
        for(auto it=f.begin();it!=f.end();)if(!it->second)it=f.erase(it);else ++it;
        need(query==f);
    }
    long long bad=0;
    for(auto v:acc) bad+=v%3!=0;
    cout<<pairs<<" products, "<<bad<<" nonzero discrepancies for q="<<q<<endl;
    return bad!=0;
}
