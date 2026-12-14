// Conditional estimate from the physical volume derivative at a cut.
// The linear and quadratic coordinates and frame columns are shared with p.
I impose(I x,I y) {
 double l=max(x.lo(),y.lo()), h=min(x.hi(),y.hi());
 if(l>h)throw Drop{};
 return I(l) + I(.5,.5)*(I(h)-l);
}
I viaPressure(const Box &u, int i, I p,double dm=0) {
 double num=0,den=0;
 for(int j=0;j<14;j++){
   double k=j<9 ? u.h[j] : u.r[j-9];
   double v=j<9 ? u.a[j][1] : u.b[j-9][1];
   double w=j<9 ? u.a[j][i] : u.b[j-9][i];
   num+=k*k*v*(w+(j==2?dm:0));den+=k*k*v*v;
 }
 double b=den>1.e-50?num/den:0;
 I a=I(u.c[i])+b*(p-u.c[1]);
 double h=0;
 for(int j=0;j<14;j++){
   double k=j<9 ? u.h[j] : u.r[j-9];
   double v=j<9 ? u.a[j][1] : u.b[j-9][1];
   double w=j<9 ? u.a[j][i] : u.b[j-9][i];
   h+=k*(I(w)+(j==2?dm:0)-b*I(v)).mag();
 }
 return a+I(0,wide(h));
}
bool cone(const Box &u, const Pars &c) {
  auto S = u.state();
  auto [r, p, l, h, j] = S;
  auto [dr, dp, dl, dh, dj] = u.tangent();
  if (r.hi()<.001 || r.lo()<-.05 || p.lo()>.15 || l.lo()<.65 || h.mag()>.55)
    return false;
  I Lw=l-c.L0;
  p=clampI(p,0,p.hi());
  for(int iter=0;iter<2;iter++){
    if(iter>0||p.hi()<.18){
      r=impose(r,viaPressure(u,0,p));
      l=impose(l,viaPressure(u,2,p));
      h=impose(h,viaPressure(u,3,p));
      j=impose(j,viaPressure(u,4,p));
    }
    I den=4*r-2*(p+h)/3;
    if(den.lo()<=0 || (2*reconstruct({r,p,l,h,j})-j).lo()<=0 || l.lo()<=.75)break;
    I x=min(l.lo(),c.L0.lo());
    I A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
    Lw=impose(Lw,viaPressure(u,2,p,2)-(2-2*I(c.m.x)));
    p=clampI(p,0,((A*square(Lw)+2*square(h)/3)/den).hi());
  }
  if(r.lo()<.001||p.hi()>.15||Lw.mag()>.22||h.mag()>.25)return false;
  I G = reconstruct({r,p,l,h,j});
