// Synthetic probes for test_restart.py. No external data or prior reports.
#include "restart.hpp"
#include <array>
#include <bit>
#include <cstddef>
#include <cstdio>
#include <exception>

static_assert(offsetof(I,lo)==0 && offsetof(I,hi)==8 &&
              std::endian::native==std::endian::little);

int main() {
    try {
        start_rounding();
        std::array<I,2*9*193> input;
        check(std::fread(input.data(),sizeof(I),input.size(),stdin)==input.size() &&
              std::getchar()==EOF,"probe length");
        for (I c:input) check(valid(c),"malformed test interval");
        auto sides=restart(input.data(),4096,512,2048);
        check_rounding();
        for (const auto* f:{&sides.core_w,&sides.core_n,&sides.outer_n}) {
            for (I v:*f) check(valid(v),"invalid radial result");
            check(std::fwrite(f->data(),sizeof(I),f->size(),stdout)==f->size(),
                  "probe output");
        }
        return 0;
    } catch(const std::exception& e) {
        std::fprintf(stderr,"%s\n",e.what());
        return 1;
    }
}
