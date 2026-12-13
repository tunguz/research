// Integer local bounds in both orientations of a common amplitude table.
#include "../../round62/count/systems.hpp"
using Row = array<int,4>;

// (constant, V, k, d, D, capped private count, nine transpose prices).
constexpr int facets[][15] = {
    {-208,152,1936,0,0,0, 0,0,0,0,0,0,0,0,0},
    {900,92,0,0,512,0, -46,37,104,-225,-63,-379,-46,-462,-175},
    {334,142,1135,622,0,-123, -480,-567,-46,-1425,-711,-914,222,-278,433},
    {721,125,1008,975,0,-138, -517,-612,-492,-1642,-654,-1050,-583,-392,671},
    {1107,73,0,128,517,0, -52,-92,111,-58,-106,58,-76,-380,-174}
};
constexpr int shapes[] = {0x0003,0x0016,0x0035,0x003c,0x012c,0x013c,0x016a,0x035a,0x116a};
constexpr int NF = sizeof(facets)/sizeof(*facets);
using Prices = array<int,NF>;
void require(bool condition) {
    if (!condition) throw runtime_error("verification failed");
}
int norm(Row r) {
    int best=65536;
    Row p={1,2,4,8};
    do {
        Row a={};
        for (int j=0;j<4;j++) for (int k=0;k<4;k++)
            if (r[j]>>k&1) a[j]|=p[k];
        sort(a.begin(),a.end());
        int z=0;
        for(int m:a) z=z*16+m;
        best=min(best,z);
    }while(next_permutation(p.begin(),p.end()));
    return best;
}

struct Block {
    Row masks={}, degrees={};
    int within=0;
    Prices price={};
    void update() {
        Row transpose={};
        int hits=0,doubles=0;
        within=0;
        for (int j=0;j<4;j++) {
            within+=degrees[j]==2;
            doubles+=pc(masks[j])==2;
            hits+=degrees[j];
            for (int k=0;k<4;k++) if (masks[j]>>k&1) transpose[k]|=1<<j;
        }
        int a=norm(masks), b=norm(transpose);
        int k=(doubles+within>0),d=(hits>4||doubles>1||within>1);
        for(int f=0;f<NF;f++) {
            auto &p=facets[f];
            int z=k*p[2]+d*p[3]+(within+doubles)*p[4];
            for(int j=0;j<9;j++) if(min(a,b)==shapes[j])
                z+=((a<b)-(a>b))*p[6+j];
            price[f]=z;
        }
    }
};

struct Enumeration {
    vector<Block> options[4];
    long long tables=0;
    Prices worst;
    Enumeration(){worst.fill(1000000);}
    void fill(int i,Block b,int n,int start) {
        b.update();
        options[i].push_back(b);
        if (n==4) return;
        for(int j=start;j<4;j++) if(b.degrees[j]<2) {
            Block c=b;
            c.masks[n]=1<<j;
            c.degrees[j]++;
            fill(i,c,n+1,j);
        }
    }
    void operator()(array<Group,4> g) {
        for(auto &s:g) {
            for(int v:s.m) if(pc(v)>2)return;
            for(int v:s.d) if(v>2)return;
        }
        sort(g.begin(),g.end(),[](auto &a,auto &b){return a.n<b.n;});
        for(int i=0;i<4;i++){
            Block b;
            copy_n(g[i].m,4,b.masks.begin());
            copy_n(g[i].d,4,b.degrees.begin());
            options[i].clear();
            fill(i,b,g[i].n,0);
        }
        for(const Block &a:options[0]) for(const Block &b:options[1]){
            // T[s] counts choices covering s, U[s] disjoint singleton choices with union s.
            int T[16]={},U[16]={};
            for(int x:a.masks)for(int y:b.masks){
                T[x|y]++;
                if(pc(x)==1&&pc(y)==1&&x!=y)U[x|y]++;
            }
            for(int k=1;k<16;k*=2)for(int j=0;j<16;j++)if(!(j&k))T[j]+=T[j|k];
            for(const Block &c:options[2]){
                int N[16]={},P[16]={};
                for(int x:c.masks)for(int y=0;y<16;y++){
                    N[y]+=T[15^(x|y)];
                    if(pc(x)==1&&pc(y)==1&&x!=y)P[y]+=U[15^(x|y)];
                }
                for(const Block &d:options[3]){
                    int V=-a.within-b.within-c.within-d.within;
                    bool eligible=true;
                    for(int j=0;j<4;j++){
                        int h=a.degrees[j]+b.degrees[j]+c.degrees[j]+d.degrees[j];
                        if(h<2)eligible=false;
                        V+=h*(h-1)/2;
                    }
                    if(!eligible)continue;
                    int B=0, priv=0;
                    for(int x:d.masks){
                        B+=N[x];
                        priv+=P[x];
                    }
                    if(!B)continue;
                    tables++;
                    for(int f=0;f<NF;f++){
                        auto &p=facets[f];
                        int rhs=p[0]+V*p[1]+p[5]*min(priv,6)+
                                a.price[f]+b.price[f]+c.price[f]+d.price[f];
                        worst[f]=min(worst[f],rhs-100*B);
                    }
                }
            }
        }
    }
};

int main() {
    Systems<4> sys;
    Enumeration e;
    for (const auto &s:sys.representatives)sys.run(e,s);
    cout<<e.tables<<" eligible local tables"<<endl;
    require(e.tables>0);
    // k,d,D upper bounds for the five contradictions.
    constexpr int limits[][3]={{6,16,48},{16,16,25},{7,5,48},{8,3,48},{16,5,26}};
    for(int f=0;f<NF;f++) {
        auto &p=facets[f];
        auto &x=limits[f];
        require(e.worst[f]>=0&&p[1]>=0&&p[2]>=0&&p[3]>=0&&p[4]>=0&&p[5]<=0);
        int bound=8*p[0]+192*p[1]+2*(p[2]*x[0]+p[3]*x[1]+p[4]*x[2])+12*p[5];
        cout<<"Case "<<f+1<<", least slack "<<e.worst[f]<<", upper bound "<<bound<<" < 51200"<<endl;
        require(bound<51200);
    }
    cout<<"PASS simultaneous double-hit bounds"<<endl;
}
