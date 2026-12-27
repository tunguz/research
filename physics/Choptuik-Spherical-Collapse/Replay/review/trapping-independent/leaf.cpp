#include "annulus.hpp"
#include "restart.hpp"
#include <bit>
#include <iostream>
#include <iomanip>
#include <string>
#include <array>
#include <cstddef>

static_assert(offsetof(I,lo)==0 && offsetof(I,hi)==8 &&
              std::endian::native==std::endian::little);
int main(int argc,char** argv){
    try {
        check(argc==6 || argc==7,"expected label count, core count, strips, radial count, time count and optional target");
        int labels=std::stoi(argv[1]),nc=std::stoi(argv[2]),nt=std::stoi(argv[3]),
            nb=std::stoi(argv[4]),steps=std::stoi(argv[5]);
        std::array<I,2*9*193> coeff;
        check(bool(std::cin.read(reinterpret_cast<char*>(coeff.data()),sizeof(coeff)))
              && std::cin.peek()==EOF,"coefficient stream length");
        start_rounding();
        for(I x:coeff) check(valid(x) && mag(x)<1e6,"bad coefficient interval");
        auto field=restart(coeff.data(),labels,nc,nb);
        check(int(field.outer_n.size())==nb+1 && int(field.core_w.size())==nc,"physical coverage");
        for(const auto* row:{&field.core_w,&field.core_n,&field.outer_n})
            for(I x:*row) check(valid(x),"invalid physical enclosure");
        auto seam=center(field.core_w,field.core_n,nt);
        check(int(seam.trace.size())==nt && valid(seam.corner) && valid(seam.tube),"center");
        I trace=seam.trace.at(0);
        for(I x:seam.trace){check(valid(x),"seam strip");trace=hull(trace,x);}
        auto m=diamonds::evolve(seam,field.outer_n,steps,argc==7?std::stoi(argv[6]):0);
        check_rounding();
        // Only exact hexadecimal dyadics cross the process boundary.
        std::cout<<m.steps<<' '<<m.cells<<' '<<m.extra<<std::hexfloat;
        auto output=[](double x){check(std::isfinite(x),"invalid report");std::cout<<' '<<x;};
        auto pair=[&](I x){check(valid(x),"unordered report");output(x.lo);output(x.hi);};
        pair(seam.tube);output(seam.alpha);output(seam.slack);pair(seam.corner);pair(trace);
        output(m.min_s);output(m.min_h);output(m.max_q);
        for(double slack:m.guards) output(slack);
        output(m.prev);pair(m.end.area);pair(m.end.j);pair(m.end.scalar);pair(m.end.logg);
        std::cout<<'\n';
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';return 1;
    }
}
