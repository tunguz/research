// PC-3461. Numerical stable-cap sensitivity. Non-rigorous.
// Compile as in halfline_search.md.
#include <cmath>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <thread>
#include <atomic>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
#define main census_main
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#include "../../census.cpp"
#pragma clang diagnostic pop
#undef main

struct Jets { double g,p,d; };
struct Section {
 double m,c,K,A,ga;
 Section(double m, double c):m(m),c(c),K(8*m*m*m*(1-m)*(1-m)*(1-2*m)), A(2*m*m*m*(1-m)),ga(sqrt(3*m-1)){}
 Jets jet(double V) const {
   double B=A*exp(-V),t=K/(4*B),g=m;
   // Solve ghat^3 = B(1-ghat)/(1-ghat+t).
   for(int i=0;i<3;i++)g=cbrt(B*(1-g)/(1-g+t));
   for(int i=0;i<5;i++) g-=(g*g*g-B*(1-g)/(1-g+t))/(3*g*g+B*t/((1-g+t)*(1-g+t)));
   g*=exp(-c*V);
   double p=B/(g*g),d=K/(2*g*p);
   return {g,p,d};
 }
};
template<typename R> struct Pull {
 using State=typename Flow<R>::State;
 static State axis(R g,R p,R d,double cut=12){
   R a=p-2*g*(1-g),e=d-2*(1-g)*(p-g);
   auto j=Flow<R>::template jet<22>(g,a,e,1/(cut*cut));
   return {j.g,j.a/cut,cut,e*j.d/(cut*cut),-e*j.d*j.h/(cut*cut*cut)};
 }
 static R pressure(const State& z){
   return 2*z.g*(1-z.g)+z.r*z.a+z.u-z.a*z.a/z.g;
 }
 static R velocity(const State& z){
   R x=z.a/z.g;
   return ((4-2*z.g)*z.a+2*z.r*z.u-z.g*z.v+(z.r-x)*z.a*x)/pressure(z);
 }
};
double step(double r,double spacing) {return spacing/(1+.52*abs(r));}
int side(const Section& S,Jets q, double& travel, double spacing){
 travel=0;
 if (q.g>1 || q.g/2+3*q.p/16+q.d/48>1) return 1;
 if (6*q.g+q.p/q.g+2*q.d/q.p<4) return -1;
 using P=Pull<double>;
 auto z=P::axis(q.g,q.p,q.d);
 for(int i=0;i<200000;i++){
    if(z.g<=0 || z.r< -5) return -1;
    double B=z.g*z.g*P::pressure(z);
    if(B>S.A || z.g>1)return 1;
    if(P::velocity(z)<0) return -1;
    if(travel*S.ga>35)return 0;
    auto h=step(z.r,spacing);
    z=Flow<double>::Taylor<17>(z,1).at(h);
    travel+=h;
 }
 return 0;
}
struct HLRoot {double V=0,t=0;Jets q{};};
HLRoot solve(Section S, double spacing){
 double maxV=min(140., 40./abs(S.c)), l=0,h=maxV;
 HLRoot best;
 for(int j=0;j<73;j++){
    double V=(l+h)/2;
    if(V==l||V==h)break;
    double travel;
    auto q=S.jet(V);
    int sideof=side(S,q,travel,spacing);
    if(travel>best.t)best={V,travel,q};
    if(sideof>=0)h=V;else l=V;
 }
 return best;
}
struct J3 {
 double y;
 array<double,3> d;
 J3(double x=0):y(x),d{}{}
 J3(double x,int k):y(x),d{}{d[k]=1;}
 friend J3 operator+(J3 a,J3 b) {
   J3 z(a.y+b.y);
   for(int i=0;i<3;i++) z.d[i]=a.d[i]+b.d[i];
   return z;
 }
 friend J3 operator-(J3 a,J3 b) {
   J3 z(a.y-b.y);
   for(int i=0;i<3;i++) z.d[i]=a.d[i]-b.d[i];
   return z;
 }
 J3 operator-()const{return J3()-*this;}
 friend J3 operator*(J3 a,J3 b) {
   J3 z(a.y*b.y);
   for(int i=0;i<3;i++) z.d[i]=a.y*b.d[i]+a.d[i]*b.y;
   return z;
 }
 friend J3 operator/(J3 a,J3 b) {
   J3 z(a.y/b.y);
   for(int i=0;i<3;i++) z.d[i]=(a.d[i]-z.y*b.d[i])/b.y;
   return z;
 }
 J3& operator+=(J3 b){return *this=*this+b;}
};
// Differentiate elapsed time to r=12 by 8-point Gauss integration in 1/r.
J3 cut_time(Jets q){
 J3 g(q.g,0), p(q.p,1), d(q.d,2), a=p-2*g*(1-g),e=d-2*(1-g)*(p-g);
 J3 sum=0;
 constexpr double nodes[]={.1834346424956498,.5255324099163290,.7966664774136267,.9602898564975363};
 constexpr double weights[]={.3626837833783620,.3137066458778873,.2223810344533745,.1012285362903763};
 for(int i=0;i<4;i++)for(int k:{-1,1}){
   double u=(1+k*nodes[i])/24;
   J3 G=Flow<J3>::jet<22>(g,a,e,u*u).g;
   sum+=weights[i]/(12*(1-2*u*u*(6*G-2)));
 }
 return sum;
}
template<int N> string measure(Section S, HLRoot r,double spacing){
 ostringstream os;
 os<<setprecision(17);
 using P=Pull<J3>;
 auto q=r.q;
 auto z=P::axis(J3(q.g,0),J3(q.p,1),J3(q.d,2));
 auto elapsed=cut_time(q);
 auto X=[&](const J3& w){return w.d[1]+2*(1-q.g)*w.d[2];};
 double t=0,minJ=1e99,minR=1e99;
 auto observe=[&]{
   double H=X(z.g)-z.a.y*X(elapsed);
   double J=X(z.r)-(6*z.g.y-2-.5*z.r.y*z.r.y)*X(elapsed);
   minJ=min(minJ,J);
   minR=min(minR,H/J);
 };
 observe();
 for(double f:{.55,.8,1.}){
    while(t<r.t*f){
       if(!isfinite(z.r.y)||z.g.y<=0||z.g.y>1.5||z.r.y< -6) return "";
       double h=min(step(z.r.y,spacing),f*r.t-t);
       z=Flow<J3>::Taylor<N>(z,1).at(h);
       t+=h;
       observe();
    }
    auto vel=P::velocity(z);
    double y=z.a.y/z.g.y;
    double acc=.5*z.r.y*vel.y-3*y*y+3*vel.y*y-vel.y*vel.y;
    for(int i=0;i<3;i++)vel.d[i]-=acc*elapsed.d[i];
    double norm=hypot(hypot(vel.d[0],vel.d[1]),vel.d[2]);
    double dist=max({abs(z.r.y-2*S.ga),abs(z.g.y-S.m),abs(z.a.y),abs(z.u.y),abs(z.v.y)});
    J3 p=P::pressure(z);
    J3 K=z.g*(p*p*(4-6*z.g-p/z.g+z.r*vel - (3*(z.a/z.g)*(z.a/z.g)-3*vel*(z.a/z.g)+vel*vel)));
    os<<' '<<dist<<' '<<abs(K.y-S.K);
    for(double x:vel.d)os<<' '<<x/norm;
 }
 os<<' '<<minJ<<' '<<minR;
 return os.str();
}
string report(Section S) {
 auto r=solve(S,.23);auto q=r.q;
 ostringstream os;os<<setprecision(17);
 os<<S.m<<' '<<S.c<<' '<<r.V<<' '<<q.g<<' '<<q.p<<' '<<q.d<<' '<<r.t*S.ga;
 auto normal=measure<19>(S,r,.195);
 auto alt=measure<23>(S,r,.162);
 if(normal.empty()||alt.empty())return os.str()+"\n";
 return os.str()+normal+alt+"\n";
}
int main(int argc,char**argv) {
 double m,c;
 vector<Section> todo;
 while(cin>>m>>c)todo.emplace_back(m,c);
 vector<string> result(todo.size());
 atomic<int> next(0);
 int jobs=argc>=2?atoi(argv[1]):1;
 vector<thread> pool;
 for(int i=0;i<jobs;i++)pool.emplace_back([&]{
   while(true){
       int n=next++;
       if(n>=todo.size()) break;
       result[n]=report(todo[n]);
   }
 });
 for(auto& t:pool)t.join();
 for(auto& r:result)cout<<r;
}
