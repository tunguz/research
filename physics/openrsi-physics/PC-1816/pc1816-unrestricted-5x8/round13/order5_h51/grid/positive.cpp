// Discover compatible word pairs by LP. Only the integer residual test below
// can remove an edge from the graph used for the rigorous clique upper bound.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using std::array;
using std::vector;
using I = int64_t;
using W = __int128_t;
constexpr I D=I(1)<<40, YS=I(1)<<23;
constexpr int K=9, MAXCOL=512;
using V=array<double,K>;
struct Atom { array<I,K> c; I err; V v; };
static W magnitude(W x) {return x<0?-x:x;}
static Atom read_atom(std::istream &s) {
    Atom a;
    for(int i=0;i<K;i++){
        if(!(s>>a.c[i]) || magnitude(a.c[i])>D+1) throw std::runtime_error("invalid support");
        a.v[i]=double(a.c[i])/D;
    }
    if(!(s>>a.err) || a.err<0 || a.err>D) throw std::runtime_error("invalid radius");
    return a;
}

// Select a well-conditioned basis for correcting all nine equality residuals.
static bool correction(const vector<Atom>& atoms,const vector<int>& ids,array<int,K>& sel,
                       array<array<I,K>,K> &Y,I &ynorm) {
    const int n=ids.size();
    V work[MAXCOL];
    for(int j=0;j<n;j++)work[j]=atoms[ids[j]].v;
    for(int k=0;k<K;k++){
        double best=0;int idx=0;
        for(int j=0;j<n;j++){
            double s=0;for(double x:work[j])s+=x*x;
            if(s>best){best=s;idx=j;}
        }
        if(best<1e-15)return false;
        sel[k]=ids[idx];V q=work[idx];for(double& x:q)x/=std::sqrt(best);
        for(int j=0;j<n;j++){
            double a=0;for(int i=0;i<K;i++)a+=q[i]*work[j][i];
            for(int i=0;i<K;i++)work[j][i]-=a*q[i];
        }
    }
    double mat[K][2*K]={};
    for(int i=0;i<K;i++){
        for(int j=0;j<K;j++)mat[i][j]=atoms[sel[j]].v[i];
        mat[i][K+i]=1;
    }
    for(int k=0;k<K;k++){
        int p=k;for(int i=k+1;i<K;i++)if(std::abs(mat[i][k])>std::abs(mat[p][k]))p=i;
        if(std::abs(mat[p][k])<1e-10)return false;
        if(p!=k)for(int j=0;j<2*K;j++)std::swap(mat[p][j],mat[k][j]);
        double a=mat[k][k];for(double &x:mat[k])x/=a;
        for(int i=0;i<K;i++)if(i!=k){a=mat[i][k];for(int j=0;j<2*K;j++)mat[i][j]-=a*mat[k][j];}
    }
    ynorm=0;
    for(int i=0;i<K;i++){
        I row=0;
        for(int j=0;j<K;j++){
            double y=mat[i][K+j];
            if(!(std::abs(y)<1e7))return false;
            Y[i][j]=std::llround(y*YS);row+=std::abs(Y[i][j]);
        }
        ynorm=std::max(ynorm,row);
        W err=0;
        for(int j=0;j<K;j++){
            const auto &a=atoms[sel[j]];
            W val=(i==j)?W(YS)*D:0;
            for(int k=0;k<K;k++)val-=W(Y[i][k])*a.c[k];
            err+=magnitude(val)+W(row)*a.err;
        }
        if(2*err>=W(YS)*D)return false;
    }
    return true;
}

static bool certify(const vector<Atom>& atoms,const Atom& state,const vector<int>& ids) {
    int n=ids.size();
    if(n<K || n+K+1>MAXCOL)return false;
    array<int,K> reserve;array<array<I,K>,K> Y;I ynorm=0;
    if(!correction(atoms,ids,reserve,Y,ynorm))return false;
    constexpr I slack=I(1)<<20; // 2^-20 per reserved column
    double tab[K+1][MAXCOL]={};
    int base[K],end=n+K;
    for(int i=0;i<K;i++){
        double b=state.v[i];
        for(int a:reserve)b-=double(slack)/D*atoms[a].v[i];
        double sign=b<0?-1:1;
        for(int j=0;j<n;j++)tab[i][j]=sign*atoms[ids[j]].v[i];
        tab[i][n+i]=1;tab[i][end]=sign*b;base[i]=n+i;
        for(int j=0;j<n;j++)tab[K][j]-=tab[i][j];
    }
    for(int step=0;step<140;step++){
        int enter=-1;double low=-1e-11;
        for(int j=0;j<end;j++)if(tab[K][j]<low){
            enter=j;low=tab[K][j];if(step>70)break;
        }
        if(enter<0)break;
        int leave=-1;double best=1e100;
        for(int i=0;i<K;i++)if(tab[i][enter]>1e-10){
            double t=std::max(0.0,tab[i][end])/tab[i][enter];
            if(t<best-1e-12 || (std::abs(t-best)<=1e-12 && (leave<0||base[i]<base[leave]))){leave=i;best=t;}
        }
        if(leave<0)return false;
        double a=tab[leave][enter];for(int j=0;j<=end;j++)tab[leave][j]/=a;
        for(int i=0;i<=K;i++)if(i!=leave){
            a=tab[i][enter];if(a!=0)for(int j=0;j<=end;j++)tab[i][j]-=a*tab[leave][j];
        }
        base[leave]=enter;
    }
    // Rational weights, unscaled columns in c/D ± err/D. The only
    // floating inputs to this proof are converted to checked integers.
    array<W,K> residual; for(int i=0;i<K;i++)residual[i]=W(state.c[i])*D;
    W error=W(state.err)*D;
    auto add=[&](int j,I weight){
        for(int i=0;i<K;i++)residual[i]-=W(weight)*atoms[j].c[i];
        error+=W(weight)*atoms[j].err;
    };
    for(int j:reserve)add(j,slack);
    for(int i=0;i<K;i++){
        if(base[i]>=n)continue;
        double x=tab[i][end];if(!(x>=-1e-8 && x<=2))return false;
        add(ids[base[i]],std::max<I>(0,std::llround(x*D)));
    }
    W r=0;for(W x:residual)r=std::max(r,magnitude(x));
    W resceil=(r+error+D-1)/D;
    return 2*resceil*ynorm < W(slack)*YS;
}

static int rotate(int word) {int head=word/243,t=word%243;return head*243+(t%3)*81+t/3;}
static int line_index(int a,int b) {if(a>b)std::swap(a,b);return a*(35-a)/2+b-a-1;}
static constexpr int N=729, B=92;
using Graph=array<array<unsigned char,B>,N>;
static bool edge(const Graph& graph,int a,int b){return (graph[a][b/8]>>(b%8))&1;}
static void setedge(Graph& g,int a,int b){g[a][b/8]|=1<<(b%8);g[b][a/8]|=1<<(a%8);}

int main(int argc,char** argv) {
    if(argc!=5){std::cerr<<"positive geometry graph-proposal upper-output diagonal|full\n";return 2;}
    std::ifstream input(argv[1]);int m;
    if(!(input>>m) || m<4 || m>65)throw std::runtime_error("invalid plane mesh");
    std::string mode=argv[4];
    if(mode!="full" && mode!="diagonal")throw std::runtime_error("invalid state mode");
    bool symmetric=mode=="diagonal";
    Atom state=read_atom(input);
    if(symmetric)for(int j=3;j<9;j++)if(state.c[j]!=0)throw std::runtime_error("off-diagonal state");
    vector<Atom> atoms;for(int i=0;i<153+18*m;i++)atoms.push_back(read_atom(input));
    Graph proposal{},upper{};std::ifstream graph(argv[2],std::ios::binary);
    graph.read((char*)proposal.data(),sizeof(proposal));if(!graph)throw std::runtime_error("missing proposed graph");
    int words[N][6];for(int j=0;j<N;j++){
        int v=j;for(int k=5;k>=0;k--){words[j][k]=3*k+v%3;v/=3;}
    }
    int positive=0,left=0,viable=0,tried=0; vector<int> missing;
    for(int a=0;a<N;a++)for(int b=a;b<N;b++){
        vector<std::pair<int,int>> orbit{{a,b}};
        if(symmetric){
            int x=a,y=b;bool earlier=false;
            for(int k=1;k<5;k++){x=rotate(x);y=rotate(y);auto p=std::make_pair(std::min(x,y),std::max(x,y));
                if(p<orbit[0]){earlier=true;break;}if(p==orbit[0])break;orbit.push_back(p);}
            if(earlier)continue;
        }
        bool ok=false;
        if(a==b || !edge(proposal,a,b)){
            bool line[153]={};vector<int> common;
            for(int x:words[a])for(int y:words[b]){
                if(x==y)common.push_back(x);else line[line_index(x,y)]=true;
            }
            for(int mesh : {8,m}){
                vector<int> ids;
                for(int i=0;i<153;i++)if(line[i])ids.push_back(i);
                for(int r:common)for(int j=0;j<std::min(mesh,m);j++)ids.push_back(153+r*m+j);
                if(certify(atoms,state,ids)){ok=true;break;}
            }
            tried++;
        }
        for(auto [x,y]:orbit){
            if(x==y){if(ok)viable++;else missing.push_back(x);continue;}
            if(ok)positive++;
            else {setedge(upper,x,y);left++;}
        }
    }
    std::ofstream out(argv[3],std::ios::binary);out.write((char*)upper.data(),sizeof(upper));
    if(!out)throw std::runtime_error("upper graph write failed");
    std::cout<<"{\"certified_compatible_pairs\":"<<positive<<",\"upper_edges\":"<<left
             <<",\"certified_viable_words\":"<<viable<<",\"lp_pair_orbits_tried\":"<<tried<<",\"unverified_words\":[";
    for(size_t i=0;i<missing.size();i++)std::cout<<(i?",":"")<<missing[i];
    std::cout<<"]}\n";
}
