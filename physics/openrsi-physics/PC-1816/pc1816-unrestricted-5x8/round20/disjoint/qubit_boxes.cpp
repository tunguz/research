// Cover every pair of qubit bases and every projected free ray in the
// high-overlap region. All interval endpoints are in units of 2^-20.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Int = std::int64_t;
constexpr Int scale = 1 << 20;
struct Interval { Int low, high; };
using Box = std::array<Interval, 5>;
constexpr Interval one{scale, scale};

Int floor_scaled(Int x) {
    return x >= 0 ? x / scale : -((-x + scale - 1) / scale);
}
Int ceil_scaled(Int x) { return -floor_scaled(-x); }

Interval operator+(Interval x, Interval y) { return {x.low+y.low, x.high+y.high}; }
Interval operator-(Interval x, Interval y) { return {x.low-y.high, x.high-y.low}; }
Interval operator*(Interval x, Interval y) {
    const std::array<Int, 4> products{x.low*y.low, x.low*y.high, x.high*y.low, x.high*y.high};
    return {floor_scaled(*std::min_element(products.begin(), products.end())),
            ceil_scaled(*std::max_element(products.begin(), products.end()))};
}
Interval square(Interval x) {
    const Int lo = x.low <= 0 && x.high >= 0 ? 0 : std::min(x.low*x.low, x.high*x.high);
    return {floor_scaled(lo), ceil_scaled(std::max(x.low*x.low, x.high*x.high))};
}
Interval positive_ratio(Interval x, Interval y) {
    return {x.low*scale/y.high, (x.high*scale+y.low-1)/y.low};
}

Int integer_sqrt(Int n) {
    Int result = 0;
    for (Int bit = Int(1) << 60; bit != 0; bit >>= 2) {
        if (n >= result + bit) {
            n -= result + bit;
            result = (result >> 1) + bit;
        } else {
            result >>= 1;
        }
    }
    return result;
}
Int modulus_lower(Interval re, Interval im) {
    return integer_sqrt((square(re).low + square(im).low)*scale);
}

bool excluded(const Box& box) {
    const auto [a,b,c,d,t] = box;
    // h=a+ib and k=c+id describe qubit rays (1,h), (1,k).
    const Interval h2 = square(a)+square(b), k2 = square(c)+square(d);
    if (h2.low > scale || k2.low > scale || h2.low > k2.high) return true;
    const Interval t2 = square(t);
    const Interval q = positive_ratio(one-t2, one+t2);
    const Interval v = positive_ratio(t+t, one+t2);
    constexpr Int alpha = 698*scale/1000, g = 843*scale/1000;

    const std::array<Int,2> hu{scale, integer_sqrt(h2.low*scale)};
    const std::array<Int,2> ku{scale, integer_sqrt(k2.low*scale)};
    const std::array<Int,2> hx{modulus_lower(q+a*v,b*v), modulus_lower(v-a*q,b*q)};
    const std::array<Int,2> kx{modulus_lower(q+c*v,d*v), modulus_lower(v-c*q,d*q)};
    const std::array<Int,2> hk{modulus_lower(one+a*c+b*d,a*d-b*c), modulus_lower(a-c,b-d)};
    const Int denominator = (scale+h2.high)*(scale+k2.high);
    for (int i=0; i<2; ++i) {
        for (int j=0; j<2; ++j) {
            const Int x = floor_scaled(alpha*hk[i^j]);
            const Int y = floor_scaled(g*floor_scaled(hu[i]*kx[j]));
            const Int z = floor_scaled(g*floor_scaled(hx[i]*ku[j]));
            const Int score = x*x+y*y+z*z+x*y+x*z+y*z;
            if (2500*score > 2503*denominator) return true;
        }
    }
    return false;
}

// Additional chart: the free basis is Fourier in the adapted coordinates.
using FourierBox = std::array<Interval,6>;
bool fourier_excluded(const FourierBox& box) {
    const auto [a,b,c,d,re,im] = box;
    const Interval h2=square(a)+square(b), k2=square(c)+square(d), s2=square(re)+square(im);
    if (h2.low>scale || k2.low>scale || h2.low>k2.high || 8*s2.low>scale) return true;
    const std::array<Int,2> hu{scale,integer_sqrt(h2.low*scale)}, ku{scale,integer_sqrt(k2.low*scale)};
    const std::array<Int,2> hk{modulus_lower(one+a*c+b*d,a*d-b*c),modulus_lower(a-c,b-d)};
    constexpr Interval half{-scale/2,-scale/2}, zero{0,0};
    static const Int sqrt_three_halves = integer_sqrt(3*scale*scale/4);
    const Interval imag{sqrt_three_halves,sqrt_three_halves+1};
    const std::array<Interval,3> real_parts{one,half,half}, imag_parts{zero,imag,zero-imag};
    const Int denominator = 3*ceil_scaled((scale+h2.high)*(scale+k2.high))*(scale+s2.high);
    for (int n=0; n<3; ++n) {
        const Interval x=real_parts[n], y=imag_parts[n];
        const Int alpha=modulus_lower(one+re*x+im*y,im*x-re*y);
        const std::array<Int,2> hx{modulus_lower(one+a*x+b*y,a*y-b*x),modulus_lower(x-a,y-b)};
        const std::array<Int,2> kx{modulus_lower(one+c*x+d*y,c*y-d*x),modulus_lower(x-c,y-d)};
        for (int i=0; i<2; ++i) {
            for (int j=0; j<2; ++j) {
                const Int first=floor_scaled(alpha*hk[i^j]);
                const Int second=floor_scaled(hu[i]*kx[j]), third=floor_scaled(hx[i]*ku[j]);
                const Int score = first*first+second*second+third*third
                                + first*second+second*third+third*first;
                if (10*score>11*denominator) return true;
            }
        }
    }
    return false;
}

struct Count { Int leaves = 0; int max_depth = 0; };
template<std::size_t N>
void cover(std::array<Interval,N> box, const std::array<int,N>& weights,
           bool (*test)(const std::array<Interval,N>&), int depth, Count& count) {
    if (test(box)) {
        ++count.leaves;
        count.max_depth = std::max(depth,count.max_depth);
        return;
    }
    // Split the greatest weighted width; t changes both free amplitudes.
    int axis = 0;
    auto width = [&](int i) { return (box[i].high-box[i].low)*weights[i]; };
    for (std::size_t i=1; i<N; ++i) if (width(i)>width(axis)) axis=i;
    const Int high = box[axis].high, mid = (box[axis].low+high)/2;
    if (mid == box[axis].low || mid == high || depth >= 75)
        throw std::runtime_error("unresolved qubit parameter box");
    box[axis].high = mid;
    cover(box,weights,test,depth+1,count);
    box[axis] = {mid,high};
    cover(box,weights,test,depth+1,count);
}

int main() {
    Count count;
    cover(Box{{{-scale,scale},{0,scale},{-scale,scale},{-scale,scale},
            {0,(47*scale+99)/100}}}, {1,1,1,1,2}, excluded,0,count);
    if (count.leaves != 357258 || count.max_depth != 39)
        throw std::runtime_error("unexpected qubit partition");
    std::cout << "Type 3: p < 1/8 throughout the joint 1/120000 neighbourhood. All " << count.leaves
              << " closed qubit boxes passed; maximum depth " << count.max_depth << ".\n";
    Count fourier;
    constexpr Int high = (36*scale+99)/100;
    cover(FourierBox{{{-scale,scale},{-scale,scale},{-scale,scale},{-scale,scale},{0,high},{0,high}}},
          {1,1,1,1,1,1}, fourier_excluded,0,fourier);
    if (fourier.leaves != 1751202 || fourier.max_depth != 39)
        throw std::runtime_error("unexpected Fourier partition");
    std::cout << "Adapted-unbiased fifth basis: all states in the joint 1/1440 region excluded; "
              << fourier.leaves << " closed boxes, depth " << fourier.max_depth << ".\n";
}
