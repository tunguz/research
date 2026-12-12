// Exact continuum verification for the three spokes and a free outcome.
// All interval endpoints are integers in units of 1/SCALE. The fixed grids
// below keep intermediates below 2^50 (the largest free coordinate is 3/2).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
constexpr Int SCALE = 65536;
struct Interval { Int low, high; };

Int floor_product(Int a, Int b) { return a*b/SCALE; }
Int ceil_product(Int a, Int b) { return (a*b+SCALE-1)/SCALE; }
Int square_low(Int a) { return floor_product(a,a); }
Int square_high(Int a) { return ceil_product(a,a); }
Interval reciprocal(Interval v) {
    return {SCALE*SCALE/v.high, (SCALE*SCALE+v.low-1)/v.low};
}
Interval positive_product(Interval a, Interval b) {
    return {floor_product(a.low,b.low),ceil_product(a.high,b.high)};
}

struct Spoke { Interval tilt, cosine, larger_ratio; };
std::vector<Spoke> spoke_grid(int tilt_count, int phase_count) {
    constexpr Int low = 3*SCALE/8, width = (21-3)*SCALE/8;
    std::vector<Spoke> grid;
    for (int i=0; i<tilt_count; ++i) {
        Interval t{low+width*i/tilt_count,low+width*(i+1)/tilt_count};
        Interval inverse = reciprocal(t);
        Interval larger{std::max({SCALE,t.low,inverse.low}),std::max(t.high,inverse.high)};
        for (int j=0; j<phase_count; ++j)
            grid.push_back({t,{SCALE*j/phase_count,SCALE*(j+1)/phase_count},larger});
    }
    return grid;
}

bool forbidden_tilts(const Spoke& a, const Spoke& b) {
    Int r=square_low(a.larger_ratio.low), s=square_low(b.larger_ratio.low);
    // 93rs-67(r+s)-99 increases in both arguments for r,s >= 1.
    return 93*floor_product(r,s)>67*(r+s)+99*SCALE;
}

using Coordinates = std::array<Interval,3>;
bool forbidden_coordinates(const Coordinates& x) {
    if (square_low(x[1].low)+square_low(x[2].low)>2*SCALE) return true;
    for (int i=0; i<3; ++i) {
        Int others = square_high(x[(i+1)%3].high)+square_high(x[(i+2)%3].high);
        if (3*square_low(x[i].low)>5*others) return true;  // Probability > 5/8.
    }
    return false;
}

struct Center {
    Int y2_high,z2_high,yz2_low;
    Interval xy,xz;
};
Center center(const Coordinates& a, int i, int j, int k) {
    return {square_high(a[j].high),square_high(a[k].high),
            square_low(floor_product(a[j].low,a[k].low)),
            positive_product(a[i],a[j]),positive_product(a[i],a[k])};
}

// A positive projection can exceed the first spoke threshold. The negative
// alternative uses the other outcome of the same spoke.
struct Projection { Interval magnitude; bool negative; };
std::vector<Projection> projections(Interval t) {
    std::vector<Projection> result{{t,false},{reciprocal(t),true}};
    for (Int lower : {5*SCALE/8,3*SCALE/4,7*SCALE/8,SCALE,9*SCALE/8,
                      5*SCALE/4,3*SCALE/2,7*SCALE/4,2*SCALE})
        if (lower>t.low) result.push_back({{lower,std::max(t.high,lower)},false});
    return result;
}

Int contribution_low(Interval xy, Int cosine, const Projection& p) {
    if (p.negative)
        return -ceil_product(ceil_product(xy.high,cosine),p.magnitude.high);
    return floor_product(floor_product(xy.low,cosine),p.magnitude.low);
}

struct Corner {
    Int residual_norm_low;
    std::vector<Int> first,second;
};

bool separated(const Center& s, const Spoke& left, const Spoke& right,
               bool reverse_left, bool reverse_right) {
    const auto u=projections(reverse_left ? reciprocal(left.tilt) : left.tilt);
    const auto v=projections(reverse_right ? reciprocal(right.tilt) : right.tilt);
    std::array<Corner,4> corners;
    int index=0;
    for (Int c : {left.cosine.low,left.cosine.high}) {
        for (Int d : {right.cosine.low,right.cosine.high}) {
            Corner& corner=corners[index++];
            corner.residual_norm_low = s.yz2_low
                + floor_product(square_low(s.xy.low),SCALE-square_high(c))
                + floor_product(square_low(s.xz.low),SCALE-square_high(d));
            for (const auto& p:u) corner.first.push_back(contribution_low(s.xy,c,p));
            for (const auto& p:v) corner.second.push_back(contribution_low(s.xz,d,p));
        }
    }
    constexpr Int ratios[]={SCALE,3*SCALE/4,4*SCALE/3,SCALE/2,2*SCALE,7*SCALE/8,
        8*SCALE/7,5*SCALE/8,8*SCALE/5,3*SCALE/8,8*SCALE/3,SCALE/4,4*SCALE,
        5*SCALE/4,4*SCALE/5,3*SCALE/2,2*SCALE/3,7*SCALE/4,4*SCALE/7,3*SCALE,
        SCALE/3,5*SCALE,SCALE/5};
    for (std::size_t i=0; i<u.size(); ++i) for (std::size_t j=0; j<v.size(); ++j) {
        for (Int r:ratios) {
            Int budget = 4*r-square_high(ceil_product(r,u[i].magnitude.high))
                -square_high(v[j].magnitude.high)-(square_high(SCALE+r)+255)/256;
            if (budget<=0) continue;
            bool all=true;
            for (const auto& corner:corners) {
                Int diff=s.y2_high-corner.first[i];
                Int deficit=(diff>=0 ? ceil_product(r,diff) : -floor_product(r,-diff))
                    +s.z2_high-corner.second[j];
                if (deficit>0 && square_high(deficit)>=floor_product(budget,corner.residual_norm_low)) {
                    all=false;
                    break;
                }
            }
            if (all) return true;
        }
    }
    return false;
}

bool covers_cell(const Coordinates& x, const std::vector<Spoke>& grid) {
    const auto at0=center(x,0,1,2), at1=center(x,1,0,2), at2=center(x,2,0,1);
    const int n=static_cast<int>(grid.size());
    std::vector<signed char> cache1(n*n,-1), cache2(n*n,-1);
    for (int a=0; a<n; ++a) for (int b=0; b<n; ++b) {
        if (forbidden_tilts(grid[a],grid[b]) || separated(at0,grid[a],grid[b],false,false)) continue;
        for (int c=0; c<n; ++c) {
            // a,b,c stand for the planes 01,02,12. Plane 12 was chosen to
            // have the largest tilt, whichever way its endpoints are ordered.
            if (grid[a].larger_ratio.low>grid[c].larger_ratio.high ||
                grid[b].larger_ratio.low>grid[c].larger_ratio.high ||
                forbidden_tilts(grid[a],grid[c]) || forbidden_tilts(grid[b],grid[c])) continue;
            auto& first=cache1[a*n+c];
            if (first<0) first=separated(at1,grid[a],grid[c],true,false);
            if (first) continue;
            auto& second=cache2[b*n+c];
            if (second<0) second=separated(at2,grid[b],grid[c],true,true);
            if (!second) return false;
        }
    }
    return true;
}

int main() {
    constexpr int n=16;
    const auto coarse=spoke_grid(16,4), fine=spoke_grid(32,8);
    int excluded=0, first=0, second=0;
    for (int i=0; i<n; ++i) for (int j=0; j<=i; ++j) {
        Coordinates x={{{SCALE,SCALE},{3*SCALE*i/(2*n),3*SCALE*(i+1)/(2*n)},
                        {3*SCALE*j/(2*n),3*SCALE*(j+1)/(2*n)}}};
        if (forbidden_coordinates(x)) ++excluded;
        else if (covers_cell(x,coarse)) ++first;
        else if (covers_cell(x,fine)) ++second;
        else { std::cerr<<"Unresolved coordinate cell "<<i<<", "<<j<<"\n"; return 1; }
    }
    if (excluded!=62 || first!=69 || second!=5) throw std::runtime_error("unexpected partition");
    std::cout<<"Type 5: all 136 ordered amplitude cells passed (62 by coordinate bounds, "
             <<first<<" coarse and "<<second<<" refined). Cofactor reserve 1/1024.\n";
}
