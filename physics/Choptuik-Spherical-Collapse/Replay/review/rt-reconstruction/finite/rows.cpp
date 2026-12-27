// Independent product check in output-row order. No unsigned modular sums,
// saved product results, or common native code with the column implementation.
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <string>
#include <vector>
#include <stdexcept>
using Small=int32_t;
using Big=int64_t;
using Sum=__int128;
static_assert(std::endian::native==std::endian::little);

void check(bool ok){ if(!ok)throw std::runtime_error("row verifier invariant"); }
template<typename T> std::vector<T> load_row(std::ifstream& f,int width){
    std::vector<T> v(width);
    f.read(reinterpret_cast<char*>(v.data()),sizeof(T)*width);
    check(f.good());
    return v;
}
std::string decimal(Sum s){
    check(s>=0);
    return s<10?std::to_string(int(s)):decimal(s/10)+char('0'+s%10);
}
template<typename T> struct Cell { Small col; T coef; };

int main(int count,char** arg){
    check(count==4);
    bool four=std::string(arg[1])=="primary";
    check(four||std::string(arg[1])=="sharp");
    std::string dir=std::string(arg[2])+"/";
    int workers=std::stoi(arg[3]);
    check(workers>=1 && workers<=128);
    // Derive row weights by parity counts, independently of the index file.
    std::vector<int> weights;
    int n=0;
    for(int block=0;block<2;block++){
        int f=block?40:four?58:26, r=four?174:78;
        for(int a=0;a<(four?4:2);a++){
            int nr=r/(a==0?2:1), add=100/(a==0?2:1);
            int m=four?58:26;
            int reps=block?f*(nr+add)+(m-(a!=3))*add:(f-(a!=3))*nr;
            weights.insert(weights.end(),reps,four?std::array<int,4>{20,60,6,25}[a]:1);
        }
        if(!block)n=int(weights.size());
    }
    const int height=int(weights.size());
    check(n==(four?34887:2925) && height==(four?93297:17355));
    std::ifstream source(dir+"operator.i64",std::ios::binary);
    std::ifstream fees(dir+"error.i64",std::ios::binary);
    std::ifstream witness(dir+"candidate.i32",std::ios::binary);
    constexpr Big g=1048576;
    std::vector<std::vector<Cell<Big>>> left(height);
    std::vector<std::vector<Cell<Small>>> right(n);
    std::vector<Big> peaks(n),loss(n),radius=load_row<Big>(fees,n);
    for(int j=0;j<n;j++){
        auto a=load_row<Big>(source,height);
        check(radius[j]>=0 && radius[j]<(Big(1)<<50));
        for(int i=0;i<height;i++){
            check(a[i]>-(Big(1)<<54) && a[i]<(Big(1)<<54));
            // Start from truncation toward zero. Ties go toward +infinity.
            Big b=a[i]/g, rem=a[i]%g;
            b+=(rem>=g/2)-(rem< -g/2);
            Big delta=std::abs(a[i]-b*g);
            check(delta<=g/2);
            loss[j]+=weights[i]*delta;
            if(!b)continue;
            if(std::abs(b)>peaks[j])peaks[j]=std::abs(b);
            left[i].push_back({j,b});
        }
    }
    std::vector<Small> p(n);
    std::vector<Big> mass(n);
    std::vector<Sum> drop(n),prop(n);
    for(int j=0;j<n;j++){
        auto x=load_row<Small>(witness,n+1);
        p[j]=x[0];check(p[j]>=12 && p[j]<=42);
        Sum risk=0;
        for(int l=0;l<n;l++){
            const Small c=x[l+1];
            if(c==0)continue;
            right[l].push_back({j,c});
            Big u=std::abs(Big(c));
            mass[j]+=u;
            risk+=Sum(peaks[l])*u;
            drop[j]+=Sum(loss[l])*u;
            prop[j]+=Sum(radius[l])*u;
        }
        check(risk<=INT64_MAX && mass[j]>=1 && mass[j]<=INT32_MAX);
    }
    check(source.peek()==EOF && fees.peek()==EOF && witness.peek()==EOF);
    std::atomic<int> todo{height};
    std::vector<std::vector<Sum>> defect(workers,std::vector<Sum>(n));
    std::vector<std::thread> team;
    for(int w=0;w<workers;w++)team.emplace_back([&,w]{
        std::vector<Big> accum(n);
        auto &total=defect[w];
        while(true){
            int k=--todo;
            if(k<0)break;
            if(k%20000==0)std::cerr<<"row "<<k<<"\n";
            if(left[k].empty()&&k>=n)continue;
            std::fill(accum.begin(),accum.end(),0);
            // Reverse the middle index and multiply exact signed integers.
            for(auto it=left[k].rbegin();it!=left[k].rend();++it){
                Big b=it->coef;
                for(auto term:right[it->col])accum[term.col]+=b*term.coef;
            }
            for(int j=0;j<n;j++){
                Sum res=accum[j];
                if(k==j)res-=Sum(1)<<(p[j]+30);
                total[j]+=(res<0?-res:res)*weights[k];
            }
        }
    });
    for(auto& job:team)job.join();
    for(int j=0;j<n;j++){
        Sum err=0;
        for(auto& sums:defect)err+=sums[j]*g;
        Sum den=Sum(weights[j])<<(p[j]+50);
        check(err+drop[j]+prop[j]<den);
        std::cout<<j<<','<<p[j]<<','<<mass[j]<<','<<decimal(den)<<','<<decimal(err)<<','
                 <<decimal(drop[j])<<','<<decimal(prop[j])<<"\n";
    }
    std::cout.flush();check(bool(std::cout));
}
