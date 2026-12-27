/* Signed Chebyshev products and real-amplitude recurrence, GMP integers only. */
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>

using Z = mpz_class;
using Row = std::vector<Z>;
using Poly = std::vector<Row>;
using Word = std::uint64_t;
static constexpr unsigned W = 8, BITS = 64*W;
static const Z BIAS = Z(1) << (BITS-1);

static void need(bool ok) {
    if (!ok) { std::cerr << "integer range or schema\n"; std::exit(1); }
}
static Z read() {
    Z z;
    need(bool(std::cin >> z));
    return z;
}
static Z mass(const Row &a) {
    Z m=0;
    for (const auto &x : a) m += abs(x);
    return m;
}
static void write(const Row &a) {
    for (const auto &x : a) std::cout << x << ' ';
    std::cout << '\n';
}
static Z imported(const std::vector<Word> &a) {
    Z z;
    mpz_import(z.get_mpz_t(),a.size(),-1,sizeof(Word),0,0,a.data());
    return z;
}
static Z offset(int deg) {
    std::vector<Word> data((2*deg+1)*W);
    for (int j=0; j<=2*deg; ++j) data[(j+1)*W-1]=Word(1)<<63;
    return imported(data);
}
static Z pack(const Row &a, const Z &bias) {
    need(mass(a) < (Z(1)<<240));
    const int deg=int(a.size())-1;
    std::vector<Word> data((2*deg+1)*W);
    for (int j=0; j<=deg; ++j) {
        Z val=BIAS+(j?1:2)*a[j];
        auto dst=data.data()+(deg+j)*W;
        mpz_export(dst,nullptr,-1,sizeof(Word),0,0,val.get_mpz_t());
        if (j) std::copy_n(dst,W,data.data()+(deg-j)*W);
    }
    return imported(data)-bias;
}
static Row unpack(const Z &z, int deg, const Z &bias) {
    std::vector<Word> data((2*deg+1)*W);
    Z u=z+bias;
    need(u>=0 && mpz_sizeinbase(u.get_mpz_t(),2)<=data.size()*64);
    mpz_export(data.data(),nullptr,-1,sizeof(Word),0,0,u.get_mpz_t());
    Row a(deg+1);
    for (int j=0;j<=deg;++j) {
        auto dst=data.data()+(deg+j)*W;
        mpz_import(a[j].get_mpz_t(),W,-1,sizeof(Word),0,0,dst);
        a[j]-=BIAS;
    }
    return a;
}
int main() {
    int K,N,D,J,F,b;
    need(bool(std::cin>>K>>N>>D>>J>>F>>b));
    need(K>=2 && K<=64 && D>=1 && D<=N && N<=4096 && J>1 && J<=1024 &&
         F>0 && F<=32 && b>0 && b<=235);
    const Z scale=Z(1)<<b;
    const Z short_bias=offset(D), long_bias=offset(N), result_bias=offset(D+N);
    Poly z(K,Row(D+1)), p(K,Row(N+1)), prev=p;
    Row mult(K), zn(K);
    for (int k=0; k<K; ++k) {
        for (int j=0; j<=D; ++j) z[k][j]=p[k][j]=read();
        mult[k]=pack(z[k],short_bias);
        zn[k]=mass(z[k]);
    }
    prev[0][0]=scale;
    Poly g(J,Row(F)), q(K+F-1,Row(N+1));
    for (auto &r : g) for (auto &v : r) v=read();
    for (int k=0; k<F; ++k) q[k][0]=g[0][k]*scale;
    for (int mode=1; mode<J; ++mode) {
        Row pn(K),packed(K);
        Z total=0,tail=0,loss=0;
        for (int k=0;k<K;++k) {
            pn[k]=mass(p[k]);
            total+=pn[k];
            packed[k]=pack(p[k],long_bias);
            for (int j=0;j<F;++j)
                if (g[mode][j]!=0)
                    for (int i=0;i<=N;++i)
                        mpz_addmul(q[j+k][i].get_mpz_t(),p[k][i].get_mpz_t(),
                                   g[mode][j].get_mpz_t());
        }
        if (mode+1<J) {
            for (int k=0;k<K;++k) {
                Z v=0;
                for (int l=0;l<=k;++l)
                    mpz_addmul(v.get_mpz_t(),mult[l].get_mpz_t(),packed[k-l].get_mpz_t());
                Row a=unpack(v,D+N,result_bias);
                need(mpz_even_p(a[0].get_mpz_t()));
                a[0] >>= 1; // now all in units S^-2 for twice the product
                for (int j=0;j<=N;++j) {
                    Z y=(a[j]+(scale>>1))>>b;
                    loss+=abs(a[j]-y*scale);
                    prev[k][j]=y-prev[k][j];
                }
                for (int j=N+1;j<=N+D;++j) loss+=abs(a[j]);
                for (int l=K-k;l<K;++l) tail+=2*zn[l]*pn[k];
            }
            p.swap(prev);
        }
        write({total,loss,tail});
    }
    for (const auto &r:q) write(r);
}
