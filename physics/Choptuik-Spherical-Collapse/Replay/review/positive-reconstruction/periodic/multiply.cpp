/* Multiply two unsigned little-endian integers. Python supplies and checks signs. */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <gmp.h>

static void require(bool condition) {
    if (!condition) std::exit(2);
}
static void read_integer(mpz_t z) {
    uint8_t head[4];
    require(std::fread(head, 1, 4, stdin) == 4);
    std::size_t n=0;
    for (int i=3;i>=0;--i) n=256*n+head[i];
    require(n>0 && n <= (1U<<24));
    std::vector<uint8_t> bytes(n);
    require(std::fread(bytes.data(),1,n,stdin)==n);
    mpz_import(z,n,-1,1,0,0,bytes.data());
}
int main() {
    mpz_t a,b;
    mpz_inits(a,b,nullptr);
    read_integer(a);
    read_integer(b);
    require(std::getc(stdin)==EOF && !std::ferror(stdin));
    mpz_mul(a,a,b);
    std::vector<uint8_t> out((mpz_sizeinbase(a,2)+7)/8);
    std::size_t written=0;
    mpz_export(out.data(),&written,-1,1,0,0,a);
    require(std::fwrite(out.data(),1,written,stdout)==written && std::fflush(stdout)==0);
    mpz_clears(a,b,nullptr);
}
