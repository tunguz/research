// Native binary pipe for test_range.py. Each command byte is followed by
// endpoint pairs. Binary input avoids any influence of locale or strtod.
#include "annulus.hpp"
#include <cstdio>
#include <exception>

namespace {
using namespace diamonds;
I get() {
    I a;
    check(std::fread(&a,sizeof(a),1,stdin)==1 && valid(a),"probe input");
    return a;
}
State state(){return {get(),get(),get(),get()};}
void send(I a) {
    check(valid(a) && std::fwrite(&a,sizeof(a),1,stdout)==1,"probe output");
}
void send(State s){send(s.area);send(s.j);send(s.scalar);send(s.logg);}
void send(Flux f){send(f.h);send(f.z);send(f.b);}

void probe(int command) {
    switch(command) {
    case 'A': {
        I x=get(),y=get(),p=get();
        check(p.lo>=0,"negative width");
        send(x+y); send(x-y); send(-x); send(x*y); send(x.lo*y); send(y*x.hi);
        send(sq(x)); send(widen(x,p.hi)); send(hull(x,y));
        send(scale(p,y)); send(product(x,y)); send(span(x,p,y)); send(advance(x,p,y));
        break;
    }
    case 'D': {
        I x=get(),y=get();
        send(recip(y)); send(x/y); break;
    }
    case 'E': send(expi(get())); break;
    case 'L': send(logi(get())); break;
    case 'R': {
        I a=get(),b=get();
        send(rat(int64_t(a.lo),int64_t(b.lo))); break;
    }
    case 'B': {
        I z=get(),p=get();
        send(boundary(z,p)); break;
    }
    case 'G': {
        I corner=get();
        std::vector<I> gradients(8);
        for(auto& f:gradients) f=get();
        for(auto s:launch(corner,gradients)) send(s);
        break;
    }
    case 'F': {
        auto s=state(), p=state();
        I dt=get(),dv=get();
        Flux left{get(),get(),get()};
        auto t=evaluate(s,p,dt,dv,left);
        send(t.y); send(t.rhs); send(t.inside); send(t.spatial);
        break;
    }
    case 'T': {
        auto s=state(), p=state();
        I dt=get(),dv=get();
        Flux left{get(),get(),get()};
        Stats stats;
        cell(s,p,left,dt,dv,stats);
        check(stats.cells==1 && stats.extra==0,"cell needed different slopes");
        for (double margin:stats.guards) check(margin>0,"strict cell guard");
        send(s); send(left); break;
    }
    case 'C': {
        I raw=get();
        auto c=center(std::vector<I>(512,raw),std::vector<I>(512,0.5*raw),64);
        send(c.tube); send(c.corner);
        for(auto arc:c.trace) send(arc);
        break;
    }
    default: check(false,"unknown probe command");
    }
}
} // namespace

int main() {
    try {
        start_rounding();
        check(!diamonds::strict(I(1,2),I(1,3)) &&
              !diamonds::strict(I(1,2),I(0,2)) &&
              diamonds::strict(I(1,2),I(0,3)),"strict endpoint test");
        for (int cmd;(cmd=std::getchar())!=EOF;) probe(cmd);
        check_rounding();
        return 0;
    } catch(const std::exception& e) {
        std::fprintf(stderr,"%s\n",e.what());
        return 1;
    }
}
