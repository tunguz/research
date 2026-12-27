// Exact phase interpolation before taking the mass. Use ordinary Chebyshev rows.
#include "products.cpp"
extern "C" int phase(const char** input,const long* matrix,char* result,int cap){
 try{
    ostringstream out;
    array<array<Field,9>,7> fields;
    for(int j=0;j<9;++j){
        Reader rd{input[j]};rd.take('[');
        for(int m=0;m<7;++m){
            if(m)rd.take(',');
            auto f=rd.field();
            for(auto& row:f.v){
                int n=row.size()/2;
                for(int k=0;k<=n;++k)row[k]=row[k+n]>>(p-104-(k>0));
                row.resize(n+1);
            }
            fields[m][j]=std::move(f);
        }
        rd.take(']');rd.skip();demand(!*rd.q);
    }
    Z bounds[8][9],linear[2];
    for(int m=0;m<7;++m){
        auto& t=fields[m];
        for(int i=0;i<17;++i){
            int n=0;
            for(auto& a:t)if(a.v.size()>i)n=max(n,int(a.v[i].size()));
            if(!n)continue;
            for(int k=0;k<9;++k){
                Row r(n);
                for(int j=0;j<9;++j)if(t[j].v.size()>i){
                    long a=matrix[k*9+j];
                    if(!a)continue;
                    auto& b=t[j].v[i];
                    for(int h=0;h<int(b.size());++h){
                        if(a>0)mpz_addmul_ui(r[h].get_mpz_t(),b[h].get_mpz_t(),a);
                        else mpz_submul_ui(r[h].get_mpz_t(),b[h].get_mpz_t(),-a);
                    }
                }
                Z val,tail;
                for(int h=n-1;h>=0;--h){
                    bounds[m][k]+=abs(r[h]);
                    if(!m)val+=(h%2?-1:1)*r[h];
                    if(k==8 && m<2){
                        linear[m]+=abs((h+m)*r[h]+(h?2:1)*tail);
                        tail=-tail-h*r[h];
                    }
                }
                if(!m)bounds[7][k]+=abs(val);
            }
        }
    }
    for(auto& row:bounds)for(auto& x:row)out<<x.get_str()<<" ";
    for(auto& x:linear)out<<x.get_str()<<" ";
    for(int m=0;m<2;++m)for(auto& f:fields[m])for(int s:{-1,1}){
        Row face(193);int sign=1;
        for(auto& r:f.v){
            for(int j=0;j<int(r.size());++j)face[j]+=sign*r[j];
            sign*=s;
        }
        for(auto& x:face)out<<x.get_str()<<" ";
    }
    auto str=out.str();demand(str.size()<cap);copy(str.begin(),str.end(),result);
    result[str.size()]=0;return 0;
 }catch(...){return -1;}
}
