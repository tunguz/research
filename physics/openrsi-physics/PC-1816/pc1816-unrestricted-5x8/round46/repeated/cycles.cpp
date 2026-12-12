// Input: a row-colouring of the Alice vertices of 3C10 or 3C10 + C6.
// Output: each surviving Bob partition as disjoint three-bit masks.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

using namespace std;

struct Search {
    unsigned family[7][729]{}, groups[6]{};
    long long nodes=0, found=0;
    string word;
    int m;
    static int size(unsigned x) { return __builtin_popcount(x); }

    void visit(int n,int d) {
        ++nodes;
        if (!n) {
            // With three or zero Bob slots left the completion is unique.
            if (d<m-1) throw runtime_error("need more completions");
            ++found;
            cout<<word;
            for (int j=0;j<d;j++) cout<<" "<<groups[j];
            cout<<"\n";
            return;
        }
        if (d==m) return;
        unsigned *src=family[d], *dst=family[d+1];
        unsigned mask=src[0];
        for (int i=1;i<n && size(mask)>3;i++)
            if (size(src[i])<size(mask)) mask=src[i];

        // Some unused triple must fit inside this blocked set.
        for (unsigned a=mask;a;a&=a-1)
        for (unsigned b=a&(a-1);b;b&=b-1)
        for (unsigned z=b&(b-1);z;z&=z-1) {
            unsigned t=(a&-a)|(b&-b)|(z&-z);
            int k=0;
            for (int i=0;i<n;i++) {
                unsigned w=src[i];
                if ((w&t)==t) continue;
                if (size(w&~t)<3) { k=-1; break; }
                dst[k++]=w&~t;
            }
            if (k<0) continue;
            groups[d]=t;
            visit(k,d+1);
        }
    }

    void run() {
        if (word.size()!=15 && word.size()!=18) throw runtime_error("length");
        m=word.size()/3;
        int n=1;
        family[0][0]=0;
        for (int x=0;x<m;x++) {
            unsigned choices[3]{};
            int j=0;
            for (int i=0;i<3*m;i++) if (word[i]=='0'+x) {
                int v=i<15 ? i-i%5+(i+1)%5 : 15+(i-15+1)%3;
                if (j>=3) throw runtime_error("overfull input");
                choices[j++]=(1u<<i)|(1u<<v);
            }
            if (j!=3) throw runtime_error("wrong input size");
            for (int i=0;i<n;i++)
                for (int j=2;j>=0;j--)
                    family[0][i+j*n]=family[0][i]|choices[j];
            n*=3;
        }
        unsigned *v=family[0];
        sort(v,v+n,[](unsigned a,unsigned b) {
            return size(a)!=size(b) ? size(a)<size(b) : a<b;
        });
        n=unique(v,v+n)-v;
        visit(n,0);
    }
};

int main() {
    Search s;
    int total=0;
    while (cin>>s.word) {
        s.run();
        ++total;
    }
    cerr<<total<<" "<<s.nodes<<" "<<s.found<<"\n";
}

