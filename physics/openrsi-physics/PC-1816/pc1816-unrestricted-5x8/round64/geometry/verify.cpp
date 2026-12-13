// Enumerate local masks and test the two integer inequalities. Adapted from Round 63.
#include "../../round62/count/systems.hpp"
using Row = array<int,4>;

// scale, V, -P coefficient, penalties for t=0,1,2, paired decrease, charges
constexpr int facets[][16]={
    {74,78,178,1914,2934,4572,0, 213,49,54,-1386,-972,-864,-574,-490,-60},
    {30,14,99,1456,1932,2560,526, 48,-20,-166,-502,-420,-270,-162,-170,68}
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
    int invalid=0;
    bool elbow=false;
    void update() {
        Row transpose={};
        int doubles=0;
        within=0;
        for (int j=0;j<4;j++) {
            within+=degrees[j]==2;
            doubles+=pc(masks[j])==2;
            for (int k=0;k<4;k++) if (masks[j]>>k&1) transpose[k]|=1<<j;
        }
        int a=norm(masks), b=norm(transpose);
        elbow=a==0x13;
        invalid=0;
        // z=4 allows no exception. All hits of a double block outside
        // the exceptional central column must lie in one opposing row.
        for(int z=0;z<=4;z++){
            int n=0;
            for(int x:masks)n+=!!(x&~(1<<z));
            if(n>1 && (doubles||within||(z<4&&degrees[z])))invalid|=1<<z;
        }
        for(int f=0;f<NF;f++){
            price[f]=0;
            for(int j=0;j<9;j++)if(min(a,b)==shapes[j])
                price[f]=((a<b)-(a>b))*facets[f][7+j];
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
                    const Block *blocks[]={&a,&b,&c,&d};
                    int same=3,paired=3;
                    for(int z=0;z<=4;z++){
                        int forced=0,elbows=0;
                        for(int i=0;i<4;i++){
                            if(blocks[i]->invalid>>z&1)forced|=1<<i;
                            if(blocks[i]->elbow)elbows|=1<<i;
                        }
                        if(pc(forced)>2)continue;
                        // Designate which groups have the center's phase.
                        for(int mask=forced;mask<16;mask=(mask+1)|forced){
                            int t=pc(mask);
                            if(t>2 || pc(elbows&~mask)>1)continue;
                            same=min(same,t);
                            if(t>=2 || paired<=t)continue;
                            for(int i=0;i<4;i++)for(int j=0;j<i;j++){
                                if((mask>>i&1)||(mask>>j&1))continue;
                                bool good=true;
                                for(int r=0;r<4;r++)if(r!=z &&
                                    blocks[i]->degrees[r]+blocks[j]->degrees[r]>1)good=false;
                                if(good)paired=t;
                            }
                        }
                    }
                    if(same==3)continue;
                    for(int f=0;f<NF;f++){
                        auto &p=facets[f];
                        int k=p[3+same];
                        if(paired<3)k=min(k,p[3+paired]-p[6]);
                        int rhs=k+V*p[1]-p[2]*min(priv,6)+
                                a.price[f]+b.price[f]+c.price[f]+d.price[f];
                        worst[f]=min(worst[f],rhs-p[0]*B);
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
    for(int f=0;f<NF;f++){
        auto &p=facets[f];
        require(e.worst[f]>=0 && p[1]>=0 && p[2]>=0 && p[3]<=p[4] &&
                p[4]<=p[5] && p[6]>=0);
        int base=192*p[1]-12*p[2];
        int total=f==0 ? max({8*p[4],p[3]+6*p[4]+p[5],2*p[3]+4*p[4]+2*p[5]}) :
                           6*(p[4]-p[6])+2*p[5];
        require(total+base<512*p[0]);
        cout<<"Case "<<f+1<<", minimum slack "<<e.worst[f]<<", "
            <<total+base<<" < "<<512*p[0]<<endl;
    }
    cout<<"PASS at least one measurement needs two vanishing coordinates"<<endl;
}
