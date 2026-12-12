// Exhaustive triple partitions of the long-cycle and three-path graphs.
// C++17, standard library. Words are represented by masks of blocked Bob slots.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

static string canonical(string w) {
    string best=w;
    for (int t=0;t<2;t++,reverse(w.begin(),w.end())) {
        for(size_t i=0;i<w.size();i++)
            best=min(best,w.substr(i)+w.substr(0,i));
    }
    return best;
}
// Generate canonical Alice colourings of successive components. Carry
// all colour permutations preserving previous words modulo their dihedrals.
static void generate(const vector<int>& dims,int pos,string left,string prefix,
                     const vector<string>& group) {
    if (pos+1==(int)dims.size()) {
        // The last component has either three interchangeable centres (or a
        // triangle of centres), or five cyclic centres.
        string tail;
        for(int i=0;i<6;i++) tail+=string(left[i],char('0'+i));
        if(dims[pos]==3) {cout<<prefix+tail<<'\n';return;}
    }
    int n=dims[pos];
    vector<string> words;
    auto build=[&](auto& self,string w)->void {
        if((int)w.size()==n) {
            if(w==canonical(w)) words.push_back(w);
            return;
        }
        for(int i=0;i<6;i++) if(left[i]>0) {
            --left[i];self(self,w+char('0'+i));++left[i];
        }
    };
    build(build,"");
    set<string> seen;
    for(auto& w:words) {
        if(seen.count(w))continue;
        vector<string> stab;
        for(auto& p:group) {
            string v=w;
            for(char& c:v)c=p[c-'0'];
            v=canonical(v);
            seen.insert(v);
            if(v==w)stab.push_back(p);
        }
        if(pos+1==(int)dims.size()) cout<<prefix+w<<'\n';
        else {
            string next=left;
            for(char c:w)--next[c-'0'];
            generate(dims,pos+1,next,prefix+w,stab);
        }
    }
}

struct Cover {
    unsigned family[8][729]{}, groups[7]{}, adjacent[18]{};
    uint64_t visits=0,leaves=0;
    string word;
    int inputs;
    explicit Cover(const string& form) {
        inputs=form=="fork"?7:6;
        int start=0;
        for(int len:form=="long"?vector<int>{8,5,5}:vector<int>{5,5,5,3}) {
            for(int i=0;i<len;i++) {
                if(start==15 && form=="fork") adjacent[start+i]=3u<<(15+2*i);
                else adjacent[start+i]=(1u<<(start+i)) | (1u<<(start+(i+1)%len));
            }
            start+=len;
        }
    }
    static int size(unsigned a){return __builtin_popcount(a);}
    void search(int depth,int count) {
        ++visits;
        if(count==0) {
            ++leaves;
            cout<<word;
            for(int i=0;i<depth;i++)cout<<' '<<groups[i];
            cout<<'\n';
            return;
        }
        if(depth>=inputs)return;
        unsigned *src=family[depth],*dst=family[depth+1];
        unsigned pivot=src[0];
        for(int i=1;i<count && size(pivot)>3;i++)
            if(size(src[i])<size(pivot))pivot=src[i];
        for(unsigned a=pivot;a;a&=a-1)
        for(unsigned b=a&(a-1);b;b&=b-1)
        for(unsigned c=b&(b-1);c;c&=c-1) {
            unsigned t=(a&-a)|(b&-b)|(c&-c);
            int n=0;
            for(int i=0;i<count;i++) {
                unsigned s=src[i];
                if((s&t)==t)continue;
                unsigned u=s&~t;
                if(size(u)<3){n=-1;break;}
                dst[n++]=u;
            }
            if(n<0)continue;
            groups[depth]=t;
            search(depth+1,n);
        }
    }
    void run(const string& s) {
        word=s;
        if(s.size()!=18)throw invalid_argument("bad word length");
        auto f=family[0];f[0]=0;
        int n=1;
        for(char x='0';x<'6';x++) {
            int j=0;
            unsigned e[3];
            for(int i=0;i<18;i++) if(s[i]==x){
                if(j==3)throw invalid_argument("colour too large");
                e[j++]=adjacent[i];
            }
            if(j!=3)throw invalid_argument("missing colour");
            for(int i=0;i<n;i++)for(int k=2;k>=0;k--)f[i+k*n]=f[i]|e[k];
            n*=3;
        }
        sort(f,f+n,[](unsigned a,unsigned b){
            return size(a)==size(b)?a<b:size(a)<size(b);
        });
        search(0,int(unique(f,f+n)-f));
    }
};
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    string form=argv[1],mode=argv[2];
    if(form!="fork" && form!="long" && form!="six")return 2;
    if(mode=="generate") {
        string p="012345";
        vector<string> perms;
        do {perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
        generate(form=="long"?vector<int>{8,5,5}:vector<int>{5,5,5,3},
                 0,string(6,char(3)),"",perms);
    } else if(mode=="search") {
        Cover solver(form);
        int n=0;string w;
        while(cin>>w){solver.run(w);++n;}
        cerr<<n<<" "<<solver.visits<<" "<<solver.leaves<<'\n';
    } else return 2;
}
