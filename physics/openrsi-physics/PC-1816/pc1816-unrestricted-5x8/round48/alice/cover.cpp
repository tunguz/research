// Enumerate covers avoiding x, then covers after choosing x simultaneously.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <string>
#include <iostream>
#include <set>
#include <stdexcept>
using namespace std;
using U=uint32_t;
inline int wt(U x){return __builtin_popcount(x);}
uint64_t nodes=0,dead=0,good=0,cases=0,words=0;
struct Solver {
    int copy=0;int part=0,total=1; int m,n,r; // One ray occurs in r retained Alice triples.
    string word;
    vector<int> shape; // cycle sizes on Alice (>0), path sizes (<0)
    U adj[19]{};
    U sets[17][730]{};
    U chosen[17]{};
    // Positions on each path include a Bob leaf at either end.
    void build() {
        int j=0,h=0;
        for(int len:shape){
            int l=abs(len);
            for(int i=0;i<l;i++){
                int e=h+(len<0?i+1:(i+1)%l);
                adj[j++]=(1u<<(h+i))|(1u<<e);
            }
            h+=l+(len<0);
        }
        if(h>31)throw range_error("too many slots");
    }
    U solo, all, nonpriv[32], nc;
    U extra[9], names[32], nkeys=0, xn=0;
    // Mark x neighbours in the first cover or supply new residual groups.
    void complete(int d,int z,U free,U forbid,U X) {
        ++xn;
        U one=0,both=0;
        for(int i=0;i<d+z;i++){
            U y=i<d?chosen[i]&~X:extra[i-d];
            if(!y)return;
            if(wt(y)==1){if(one)return;one=y;}
            if(wt(y)==2)for(int k=0;k<int(word.size());k++)if(y==adj[k])both|=1u<<k;
        }
        if(one&&both)return;
        U want=0;int best=100;
        for(U k=0;k<nc;k++){
            U a=nonpriv[k];
            bool blocked=false;
            for(int i=0;i<d;i++)if(!(chosen[i]&~(a|X))){blocked=true;break;}
            if(!blocked)for(int i=0;i<z;i++)if(!(extra[i]&~a)){blocked=true;break;}
            if(blocked)continue;
            int ways=0;
            if(d+z<8) {
                int cap=wt(free&a);
                ways=(1<<cap)-1-(one?cap:0);
            }
            for(int i=0;i<d;i++)if((chosen[i]&a)&&!(chosen[i]&~(a|X|solo))&&!(chosen[i]&forbid&~a))
                if(!one||wt(chosen[i]&a&~X)>=2)++ways;
            if(!ways)return;
            if(ways<best){want=a;best=ways;}
        }
        if(!want){
            ++nkeys;
            {
                cout<<copy<<word<<'x';
                for(int i=0;i<d;i++){
                    for(U s=chosen[i];s;s&=s-1)cout<<' '<<(names[__builtin_ctz(s)]|((s&-s)&X?(1u<<word.size()):0));
                    cout<<" 0";
                }
                for(int i=0;i<z;i++){
                    for(U s=extra[i];s;s&=s-1)cout<<' '<<names[__builtin_ctz(s)];
                    cout<<' '<<(1u<<word.size())<<" 0";
                }
                cout<<'\n';
            }
            return;
        }
        for(int i=0;i<d;i++){
            U add=chosen[i]&~(want|X);
            if(!(chosen[i]&want)||!add||(add&(~solo|forbid)))continue;
            U more=0;
            for(U s=add;s;s&=s-1)more|=adj[__builtin_ctz(names[__builtin_ctz(s)])];
            if(wt(more)!=2*wt(add))continue;
            complete(d,z,free,forbid|(more&~add),X|add);
        }
        if(d+z<8)for(U rem=want&free,b=rem;b;b=(b-1)&rem){
            if(one&&wt(b)==1)continue;
            extra[z]=b;
            complete(d,z+1,free&~b,forbid,X);
        }
    }

    void emit(int depth){
        ++dead;
        U hit[16]{};
        for(int i=0;i<int(word.size());i++)if(word[i]<'0'+r)
        for(int j=i+1;j<int(word.size());j++)if(word[j]<'0'+r)
        for(int d=0;d<depth;d++)if(!(chosen[d]&~(adj[i]|adj[j]))) {
            hit[i]|=1u<<j;hit[j]|=1u<<i;
            if(wt(hit[i])>1||wt(hit[j])>1)return;
        }
        ++good;
        for(int i=0;i<(int)word.size();i++)for(int j=i+1;j<(int)word.size();j++) {
            U any=0,un=0;
            for(int d=0;d<depth;d++){
                U y=chosen[d]&~(adj[i]|adj[j]);
                if(!y)any=1;
                if(wt(y)==1)un=1;
            }
            if(any&&un)return;
        }

        U left=all;
        for(int d=0;d<depth;d++)left&=~chosen[d];
        // With two true triples, at most one more input can contain x.
        U old[32];copy_n(nonpriv,nc,old);
        U count=nc;
        for(copy=0;copy<=(r==2?3:0);copy++) {
            if(copy) {
                nc=9;
                for(U k=0;k<nc;k++){
                    int l=0,u=k;
                    for(int j=r;j<5;j++)if(j!=copy+1) {
                        int selected=u%3;
                        u/=3;
                        for(int i=0;i<int(word.size());i++)if(word[i]=='0'+j&&selected--==0)l|=adj[i];
                    }
                    nonpriv[k]=l;
                }
            }
            complete(depth,0,left,0,0);
        }
        nc=count;copy_n(old,nc,nonpriv);
    }
    // Every subset of the pivot of size at least three is a candidate
    // whole Bob measurement. Removed positions cannot be reused.
    void search(int d,int k) {
        ++nodes;
        if(!k){emit(d);return;}
        if(d>=n)return;
        U* src=sets[d], *dst=sets[d+1];
        U pivot=src[0];
        for(int i=1;i<k;i++)if(wt(src[i])<wt(pivot))pivot=src[i];
        for(U t=pivot;t;t=(t-1)&pivot) {
            if(wt(t)<3)continue;
            U keep=~t;
            int j=0;
            for(int i=0;i<k;i++) {
                U q=src[i];
                if((q&t)==t)continue;
                q&=keep;
                if(wt(q)<3){j=-1;break;}
                dst[j++]=q;
            }
            if(j<0)continue;
            chosen[d]=t;search(d+1,j);
        }
    }
    void run() {
        ++words;if(words%total!=part)return;
        U private_used=0;
        for(int i=0;i<int(word.size());i++)if(word[i]<'0'+r) {
            if(private_used&adj[i])return;
            private_used|=adj[i];
        }
        int count=1;
        U *src=sets[0];src[0]=0;
        for(int j=0;j<m;j++){
            U opt[3]{};
            int k=0;
            for(int i=0;i<int(word.size());i++){
                if(word[i]=='0'+j)opt[k++]=adj[i];
            }
            if(k!=3-(j<r))throw range_error("wrong input");
            for(int i=0;i<count;i++)for(int h=k-1;h>=0;--h)
                src[i+h*count]=src[i]|opt[h];
            count*=k;
        }
        sort(src,src+count,[](U a,U b){return wt(a)!=wt(b)?wt(a)<wt(b):a<b;});
        count=unique(src,src+count)-src;
        nc=1; nonpriv[0]=0;
        solo=all=0;fill(names,names+32,0);
        for(int j=0;j<int(word.size());j++){
            solo^=adj[j];all|=adj[j];for(U s=adj[j];s;s&=s-1)names[__builtin_ctz(s)]|=1u<<j;
        }
        for(int j=r;j<m;j++){
            int k=0;
            for(int i=0;i<int(word.size());i++)if(word[i]=='0'+j){
                for(int l=0;l<(int)nc;l++)nonpriv[l+(2-k)*nc]=adj[i]|nonpriv[l];k++;
            }
            nc*=3;
        }
        ++cases;search(0,count);
    }
    // Generate cyclic or linear words with canonical input names.
    static string canonical(string w,bool cycle) {
        string best=w;
        for(int i=0;i<2;i++,reverse(w.begin(),w.end())){
            for(int j=0;j<(cycle?(int)w.size():1);j++)best=min(best,w.substr(j)+w.substr(0,j));
        }
        return best;
    }
    void color(int pos,string left,vector<string> perms,string prev) {
        if(pos==(int)shape.size()){run();return;}
        int len=shape[pos];bool cycle=len>0;
        int l=abs(len);
        set<string> seen;
        auto rec=[&](auto& self,string w)->void{
            if((int)w.size()==l){
                if(w!=canonical(w,cycle)||seen.count(w))return;
                if(pos>0&&shape[pos-1]==len&&w<prev)return;
                vector<string> next;
                for(auto p:perms){
                    string v=w;
                    for(char&c:v)c=p[c-'0'];
                    v=canonical(v,cycle);
                    seen.insert(v);
                    if(v==w)next.push_back(p);
                }
                word+=w;
                color(pos+1,left,next,w);
                word.resize(word.size()-w.size());return;
            }
            for(int j=0;j<m;j++)if(left[j]){
                --left[j];self(self,w+char('0'+j));++left[j];
            }
        };
        rec(rec,"");
    }
    // Partition the remaining Alice positions. Each unit of need
    // requires an additional exceptional cycle.
    void shapes(int rem,int start,int need){
        if(!rem){
            if(need>0)return;
            build();
            string left,p;
            for(int i=0;i<m;i++){left+=char(i<r?2:3);p+=char('0'+i);}

            vector<string> perms;
            do {
                if(r && !all_of(p.begin(),p.begin()+r,[&](char c){return c<'0'+r;}))continue;
                perms.push_back(p);
            }while(next_permutation(p.begin(),p.end()));
            color(0,left,perms,"");return;
        }
        for(int i=start;i<=rem*2+1;i++){
            int len=(i&1)?i/2:-i/2;
            if(len>0&&len<3)continue;
            shape.push_back(len);shapes(rem-abs(len),i,need-(len>0&&len%3==2));shape.pop_back();
        }
    }
    void start() {
        shapes(15-r,2,3-r);
        cerr<<words<<" "<<cases<<" "<<nodes<<" "<<dead<<" "<<good<<" "<<xn<<" "<<nkeys<<"\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    Solver s;
    s.m=5;s.n=8;s.r=stoi(argv[1]);
    if(s.r!=2 && s.r!=3)return 2;
    s.part=stoi(argv[2]);s.total=stoi(argv[3]);
    if(s.part<0 || s.part>=s.total)return 2;
    s.start();
}
