// Exercise the two stream formats used by crossing.cpp and leaf.cpp.
#include <cfenv>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <limits>

int main() {
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
    if (std::fesetround(FE_TONEAREST)) return 1;
    double x;
    while (std::fread(&x,sizeof x,1,stdin)==1)
        std::cout << std::setprecision(17) << std::defaultfloat << x
                  << ' ' << std::hexfloat << x << '\n';
    return std::ferror(stdin) || !std::cout;
}
