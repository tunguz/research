// Include after the differentiated shot from research/detached/rays.cpp
// (assembled and compiled by curvature_search.py). All floating point.
struct Profile {
    double p,d,focus;
    int rank_at_g(double g) const {
        return D::shoot<18>(g,p,2*g*p*d).rank;
    }
    template<int N> H::Result value(DD g, bool match=true) const {
        return H::shoot<N>(g,p,2*g*p*d,match,12);
    }
    // The sign tested here is independent of the sign used to find g.
    template<int N> array<double,9> sensitivity(DD g,double cut) const {
        DD gr,sr;
        auto e=terminal<N>(g,p,d,cut,gr,sr);
        DD s=2*(1-g)*(p-g)-d;
        DD l=g*abs(s),r=gr*abs(sr);
        DD t=e.t[1]+2*(1-g)*e.t[2];
        DD norm=abs(e.t[0])+abs(e.t[1])+abs(e.t[2]);
        return {e.v.a,gr.a,s.a,sr.a,((l-r)/(l+r)).a,
            (t/norm).a,(e.t[0]/norm).a,(e.t[1]/norm).a,(e.t[2]/norm).a};
    }
    bool check(double left,double right,int n,bool increasing,ostringstream& os) const {
        double l=left,r=right;
        for(int i=0;i<58;i++){
            double m=(l+r)/2;
            if(m==l||m==r)break;
            int rank=rank_at_g(m);
            if(rank<0)return false;
            if((rank<=n)==increasing)l=m;else r=m;
        }
        for(int retry=0;retry<2;retry++){
            DD a=l,b=r;
            if(retry){
                a=left;b=right;
                for(int i=0;i<103;i++){
                    DD c=(a+b)/2;
                    int rank=value<28>(c,false).rank;
                    if(rank<0)return false;
                    if((rank<=n)==increasing)a=c;else b=c;
                }
            }
            auto x=value<28>(a);
            for(int j=0;j<12;j++){
                auto y=value<28>(b);
                if(y.good && y.nv==n && y.nu==n+1 && abs(y.phase)<(retry?1e-11:1e-16)){
                    auto A=sensitivity<28>(b,12);
                    auto B=sensitivity<26>(b,10);
                    os<<n<<' '<<increasing<<' '<<p<<' '<<d<<' '<<b.a<<' '<<b.b
                      <<' '<<y.kerr<<' '<<y.phase;
                    for(double v:A)os<<' '<<v;
                    for(double v:B)os<<' '<<v;
                    os<<'\n';
                    return true;
                }
                if(abs(x.phase)>.5||abs(y.phase)>.5||x.phase==y.phase)break;
                DD z=b-(b-a)*(y.phase/(y.phase-x.phase));
                if(!(z>=left&&z<=right))break;
                a=b;b=z;x=y;
            }
        }
        return false;
    }
    string scan(int nmin,int nmax,int mesh) const{
        double h=min({1.,2*(1-3*p/16-d/48),sqrt(.125/p),16./(729*p*d)});
        if(h<=0)return "";
        vector<double> gs;
        for(int i=0;i<=mesh;i++)gs.push_back(h*exp2(-42.*i/mesh));
        for(int j=1;j<mesh;j++)gs.push_back(h*j/mesh);
        // Add nodes close to the degenerate affine family and g=1.
        for(double t:{focus,2*sqrt(p)-1,1-cbrt(2*d),1.}){
            if(t<=0||t>1)continue;
            if(t<=h)gs.push_back(t);
            for(double eps=.25;eps>1e-13;eps*=.5)
                for(double z:{t+eps,t-eps})if(z>0&&z<=h)gs.push_back(z);
        }
        sort(gs.begin(),gs.end());
        gs.erase(unique(gs.begin(),gs.end()),gs.end());
        int old=-1,skipped=0,up=0,down=0,rejected=0;
        double prev=0;
        ostringstream os;
        os<<setprecision(17);
        for(double g:gs){
            int rank=rank_at_g(g);
            if(rank<0)skipped++;
            else if(old>=0&&rank!=old){
                for(int n=max(nmin,min(old,rank));n<min(nmax+1,max(old,rank));n++){
                    if(rank>old)up++;else down++;
                    if(!check(prev,g,n,rank>old,os))rejected++;
                }
            }
            old=rank;prev=g;
        }
        os<<"# "<<gs.size()<<" "<<skipped<<" "<<up<<" "<<down<<" "<<rejected<<"\n";
        return os.str();
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 1;
    int nmin=atoi(argv[1]),nmax=atoi(argv[2]),mesh=atoi(argv[3]),jobs=atoi(argv[4]);
    vector<Profile> rows;
    Profile x;
    while(cin>>x.p>>x.d>>x.focus)rows.push_back(x);
    vector<string> result(rows.size());
    atomic<int> k(0);
    vector<thread> pool;
    for(int i=0;i<jobs;i++)pool.emplace_back([&]{
        for(;;){
            int j=k++;
            if(j>=rows.size())return;
            result[j]=rows[j].scan(nmin,nmax,mesh);
        }
    });
    for(auto& t:pool)t.join();
    for(auto& s:result)cout<<s;
}
