// Use only the independent GMP Laurent polynomial arithmetic and packet reader.
#define main unused_negative_driver
#include "../negative-independent/node_costs.cpp"
#undef main

// The last two rows have the extra factor den in the output denominator.
std::array<Z,7> costs(const std::array<Field,7>& a,int num,int den) {
    const auto& L=a[0]; const auto& M=a[1]; const auto& W=a[2];
    const auto& K=a[3]; const auto& N=a[4]; const auto& G=a[5]; const auto& D=a[6];
    auto n=N*L, d=D*L, C=axis(L);
    auto R=ytimes(K), Rprime=K+ytimes(dy(K));
    auto phi=R*(n*N*G)*2;
    auto G0=axis(G);
    Field one(1);one.data.front()={unit};
    auto l=dy(L), m=dy(M);
    auto dsL=dz(L)*1000*den+(ytimes(l)-l+C*d)*num;
    auto dsM=dz(M)*1000*den+(ytimes(m)-m+M-C*(n*(phi-d*3)))*num;
    return {2*(Rprime-L).bound(),2*(W*L-M).bound(),
            (K*(Rprime*N*2+K*ytimes(dy(N))-W)).bound(),
            2*((G0-one).bound()+(dy(G)-phi).bound()),
            (K*(Rprime*D*2+K*ytimes(dy(D))-phi)).bound(),
            2*dsL.bound(),2*dsM.bound()};
}
int main() {
    P=144;
    unit=Z(1)<<P;
    int bytes,num,den;
    while(std::cin>>bytes>>num>>den){
        check(0<num&&den>0&&den<=(1<<28)&&num<4LL*den);
        Reader input(bytes);
        auto answer=costs(input.read(false),num,den);
        std::cout<<P+1;
        for (auto& v:answer)std::cout<<' '<<v;
        std::cout<<std::endl;
    }
    return std::cin.eof()?0:1;
}
