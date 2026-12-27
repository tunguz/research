#pragma once
#include "interval.hpp"
#include <fstream>
#include <string>
#include <vector>
using std::array;
using std::vector;

// Parse the independent return grid generator's signed synthesis
// stream. Retain raw spectral mode values until the last projection.
struct Pair { Int a,b; };
constexpr Int P=Int(1)<<60,C=Int(1)<<44;
using Phase=array<Pair,117>;
struct Spectrum {
    vector<Phase> time;
    vector<array<Phase,10>> radial;
    vector<Box> clock,t;
    Box nu,lg,l,invsqrt;
    array<Int,10> loss;
    int nt,nr;
    explicit Spectrum(const char* filename){
        std::ifstream f(filename,std::ios::binary);
        auto word=[&](){
            Int a=0;
            ensure(bool(f.read(reinterpret_cast<char*>(&a),8)),"truncated grid");
            return small(a);
        };
        auto pair=[&](){
            Int a=word(),b=word();
            ensure(-P<=a&&a<=P&&-P<=b&&b<=P,"basis vector");
            return Pair{a,b};
        };
        auto scalar=[&](){return Box::exact(word()).enlarge(1);};
        Int a=word(),b=word();
        ensure(a>=128&&a<=8192&&b>=128&&b<=16384&&word()==199&&word()==116,"grid");
        nr=a;nt=b;
        nu=scalar();lg=scalar();l=scalar();invsqrt=scalar();
        time.resize(nt+1);
        for(auto& row:time)for(auto& v:row)v=pair();
        radial.resize(nr+1);
        vector<Phase> shift(nr+1);
        vector<array<Int,200>> basis(nr+1);
        for(int j=0;j<=nr;++j){
            for(auto& v:shift[j])v=pair();
            for(auto& v:basis[j]){
                v=word();
                ensure(-P<=v&&v<=P,"cosine");
            }
            t.push_back(scalar());
        }
        Phase trace{};
        for(int m=0;m<=116;m+=2)trace[m]=pair();
        Int fee=word();
        for(const auto& row:time)clock.push_back(nu-Box::exact(project(row,trace,0)).enlarge(fee));
        for(int index=0;index<10;++index){
            for(int m=index/5;m<=116;m+=2){
                ensure(word()==m,"frequency order");
                array<Int,200> real,imag;
                for(auto& x:real)x=word();
                for(auto& x:imag)x=word();
                for(int j=0;j<=nr;++j){
                    Wide u=0,v=0;
                    for(int k=0;k<200;++k){
                        u+=Wide(basis[j][k])*real[k];
                        v+=Wide(basis[j][k])*imag[k];
                    }
                    Wide x=lower(u,P),y=lower(v,P);
                    auto [c,s]=shift[j][m];
                    radial[j][index][m]={lower(x*c-y*s,P),lower(y*c+x*s,P)};
                }
            }
            loss[index]=word();
            ensure(loss[index]>=0,"negative interpolation allowance");
        }
        ensure(f.peek()==EOF&&f.eof()&&!f.bad(),"unconsumed grid data");
    }
    static Int project(const Phase& rot,const Phase& mode,int parity){
        Wide value=0;
        for(int m=parity;m<=116;m+=2)
            value+=Wide(rot[m].a)*mode[m].a-Wide(rot[m].b)*mode[m].b;
        return lower(lower(value,P),C/unit);
    }
    using Node=array<Int,10>;
    vector<Node> slice(int i)const{
        vector<Node> result(nr+1);
        for(int j=0;j<=nr;++j)for(int k=0;k<10;++k)
            result[j][k]=project(time[i],radial[j][k],k/5);
        return result;
    }
};

using Jet=array<Box,5>;
// Formal division of scaled derivatives u^(j)/j!, at a point in the cell.
inline Jet series_ratio(Jet u,const Jet& v,int count){
    for(int j=0;j<count;++j){
        for(int k=0;k<j;++k)u[j]=u[j]-u[k]*v[j-k];
        u[j]=u[j]/v[0];
    }
    return u;
}
struct Ray {Box y,yz,n,m,w,p,w2,w3;};
struct Geometry {
    vector<Ray> cells;
    Box clock,axis;
    Geometry(const Spectrum& s,int i,const vector<Spectrum::Node>& left,
             const vector<Spectrum::Node>& right):cells(s.nr){
        clock=s.clock[i].hull(s.clock[i+1]);
        ensure(clock.l>0,"physical clock");
        Box integral=0;
        for(int j=s.nr-1;j>=0;--j){
            auto field=[&](int k){
                Box a(left[j][k],left[j][k]);
                for(auto v:{left[j+1][k],right[j][k],right[j+1][k]})
                    a=a.hull(Box::exact(v));
                return a.enlarge(s.loss[k]);
            };
            Jet q{},rhs{},E{},t{},T{},speed{};
            for(int k=0;k<5;k++){
                q[k]=s.l*field(k);
                rhs[k]=-s.l*s.invsqrt*field(k+5);
            }
            Box charge=q[0]/s.nr;
            E[0]=exp_box(-integral-charge.hull(0));
            integral=integral+charge;
            T[0]=s.t[j].hull(s.t[j+1]);
            t[0]=(2-T[0]).meet(Box(0,unit));
            for(int k=1;k<5;k++){
                t[k]=s.lg*T[k-1]/k;
                T[k]=-t[k];
                for(int r=0;r<k;r++)E[k]=E[k]+E[r]*q[k-1-r];
                E[k]=E[k]/k;
            }
            // y_z=E(t_z+t l q2).
            for(int k=0;k<5;k++){
                Box g=s.lg*T[k];
                for(int r=0;r<=k;r++)g=g+t[r]*q[k-r];
                for(int r=k;r<5;r++)speed[r]=speed[r]+g*E[r-k];
            }
            ensure(speed[0].l>0,"radial Jacobian");
            Jet u=series_ratio(rhs,speed,5);
            array<Box,5> n{};
            for(int k=0;k<5;++k){
                n[k]=u[0];
                for(int h=1;h<5-k;h++)u[h-1]=h*u[h];
                if(k<4)u=series_ratio(u,speed,4-k);
            }
            Box y=(t[0]*E[0]).meet({0,unit});
            cells[j]={y,speed[0],n[0],n[1],2*n[0]+y*n[1],3*n[1]+y*n[2],
                      4*n[2]+y*n[3],5*n[3]+y*n[4]};
        }
        axis=s.nu*exp_box(-integral)/clock;
    }
};
