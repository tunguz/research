// Dyadic refinement of the nine constant-column word inequalities in round 13.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Z = std::int64_t;
using Wide = __int128_t;
constexpr Z unit = Z(1) << 32;
struct Interval { Z lo, hi; };
using Row = std::array<Z,3>;
using Moduli = std::array<std::array<Interval,3>,3>;
using Indices = std::array<int,4>;
using Angle = std::pair<Interval,Interval>;
std::array<std::vector<std::vector<Angle>>,4> angles;
std::ostream* leaves;
int target;

Z ceil_div(Wide x, Z den) {return (x+den-1)/den;}
Interval product(Interval a, Interval b) {
    return {Z(Wide(a.lo)*b.lo/unit),ceil_div(Wide(a.hi)*b.hi,unit)};
}
Z floor_sqrt(Wide n) {
    Z k = std::sqrt(static_cast<long double>(n));
    while(Wide(k)*k>n) --k;
    while(Wide(k+1)*(k+1)<=n) ++k;
    return k;
}
Interval sum_mod(Interval a, Interval b, Interval cos) {
    Z l=a.lo-b.hi, h=a.hi-b.lo;
    Wide l2=Wide(l)*l, h2=Wide(h)*h;
    Z lo=(l<=0 && h>=0) ? 0 : Z(std::min(l2,h2)/unit);
    Z hi=ceil_div(std::max(l2,h2),unit);
    auto cross=product(product(a,b),{unit+cos.lo,unit+cos.hi});
    return {floor_sqrt(Wide(lo+2*cross.lo)*unit),
            std::min(unit,1+floor_sqrt(Wide(hi+2*cross.hi)*unit))};
}

void make_angles() {
    std::array<int,4> num={5,1,5,1}, den={12,3,12,1};
    for(int k=0;k<4;++k) {
        for(int level=0;level<=(target+3-k)/4;++level) {
            std::vector<Angle> layer;
            int pieces=1<<level;
            Z d=den[k]*pieces;
            auto value=[&](Z n,bool sine,bool upper) {
                Wide v=unit*(sine ? Wide(2)*d*n : Wide(d)*d-Wide(n)*n);
                Z denom=d*d+n*n;
                return upper ? ceil_div(v,denom) : Z(v/denom);
            };
            for(int j=0;j<pieces;++j) {
                Z a=j*num[k],b=(j+1)*num[k];
                layer.push_back({{value(b,false,false),value(a,false,true)},
                                 {value(a,true,false),value(b,true,true)}});
            }
            angles[k].push_back(std::move(layer));
        }
    }
}
Moduli moduli(const Indices& index, int depth, int sign) {
    std::array<Angle,4> a;
    for(int k=0;k<4;++k) a[k]=angles[k][(depth+3-k)/4][index[k]];
    auto [c1,s1]=a[0]; auto [c2,s2]=a[1]; auto [c3,s3]=a[2];
    auto phase=a[3].first;
    if(sign<0) phase={-phase.hi,-phase.lo};
    Interval neg={-phase.hi,-phase.lo};
    auto A=product(s3,s2), B=product(c3,s2);
    return {{{sum_mod(product(c3,s1),product(A,c1),phase),
              sum_mod(product(c3,c1),product(A,s1),neg),product(s3,c2)},
             {product(c2,c1),product(c2,s1),s2},
             {sum_mod(product(s3,s1),product(B,c1),neg),
              sum_mod(product(s3,c1),product(B,s1),phase),product(c3,c2)}}};
}

bool feasible(const Moduli& m,bool inner) {
    std::array<Row,12> rows{};
    bool identity=true;
    for(int j=0;j<3;++j) for(int i=0;i<3;++i) {
        auto& r=rows[3*j+i];
        for(int k=0;k<3;++k)
            r[k]=(i==k) ? -(inner ? m[k][j].hi : m[k][j].lo) : (inner ? m[k][j].lo : m[k][j].hi);
        identity &= r[0]+r[1]+r[2]>=0;
    }
    if(identity) return true;
    for(int i=0;i<3;++i) rows[9+i][i]=1;
    for(int i=0;i<12;++i) for(int j=0;j<i;++j) {
        const Row& u=rows[i]; const Row& v=rows[j];
        Wide x=Wide(u[1])*v[2]-Wide(u[2])*v[1],
             y=Wide(u[2])*v[0]-Wide(u[0])*v[2],
             z=Wide(u[0])*v[1]-Wide(u[1])*v[0];
        if(x<=0 && y<=0 && z<=0) {x=-x;y=-y;z=-z;}
        if(x<0 || y<0 || z<0 || x+y+z==0) continue;
        bool valid=true;
        for(int k=0;k<9 && valid;++k)
            valid=rows[k][0]*x+rows[k][1]*y+rows[k][2]*z>=0;
        if(valid) return true;
    }
    return false;
}

std::uint64_t visit(Indices index,int depth,int sign,std::uint64_t path) {
    auto m=moduli(index,depth,sign);
    if(!feasible(m,false)) {
        *leaves << sign << ' ' << depth << ' ' << path << '\n';
        return std::uint64_t(1)<<(target-depth);
    }
    if(depth==target || feasible(m,true)) return 0;
    int k=depth%4;
    index[k]*=2;
    auto count=visit(index,depth+1,sign,path*2);
    ++index[k];
    return count+visit(index,depth+1,sign,path*2+1);
}
int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"usage: refine depth excluded-paths.txt\n";return 1;}
    target=std::stoi(argv[1]);
    if(target<0 || target>36) throw std::invalid_argument("depth must lie in 0..36");
    std::ofstream out(argv[2]);
    if(!out) throw std::runtime_error("cannot write leaf list");
    leaves=&out;make_angles();
    auto plus=visit({},0,1,0),minus=visit({},0,-1,0);
    out.close();
    if(!out) throw std::runtime_error("leaf write failed");
    std::cout<<plus<<" "<<minus<<" "<<(std::uint64_t(2)<<target)<<"\n";
}
