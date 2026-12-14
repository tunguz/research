// Six state coordinates are R,G,a,L,W,N. Tightening W is conditional
// on stability. All estimates are local to the cone test.
I common(I x,I y){
  double l=max(x.lo(),y.lo()),h=min(x.hi(),y.hi());
  if(l>h)throw Drop{};
  return I(l)+I(.5,.5)*(I(h)-l);
}

I viaW(const Box& u,int i,I w){
  double num=0,den=0;
  for(int j=0;j<15;j++){
    double k=j<9?u.h[j]:u.r[j-9];
    double v=j<9?u.a[j][4]:u.b[j-9][4];
    double a=j<9?u.a[j][i]:u.b[j-9][i];
    num+=k*k*v*a;
    den+=k*k*v*v;
  }
  double b=den>1.e-50?num/den:0;
  I c=I(u.c[i])+b*(w-u.c[4]);
  double h=0;
  for(int j=0;j<15;j++){
    double k=j<9?u.h[j]:u.r[j-9];
    double v=j<9?u.a[j][4]:u.b[j-9][4];
    double a=j<9?u.a[j][i]:u.b[j-9][i];
    h+=k*(I(a)-b*I(v)).mag();
  }
  return c+I(0,wide(h));
}

bool cone(const Box &u,const Pars &c){
  auto [r,G,a,l,w,n]=u.state();
  if(l.lo()<=.65 || r.lo()<-.05 || r.hi()<.001 || w.lo()>.20 || a.mag()>.23)
    return false;
  w=common(w,I(.5,.5)*w.hi());
  for(int i=0;i<2;i++){
    r=common(r,viaW(u,0,w));
    G=common(G,viaW(u,1,w));
    a=common(a,viaW(u,2,w));
    l=common(l,viaW(u,3,w));
    I p=w/l,h=p-3*a;
    I j=4-l-6*G+4*r*p-2*(square(p)+p*h+square(h))/3;
    I den=4*r-2*(p+h)/3;
    if(den.lo()<=0 || (2*G-j).lo()<=0 || l.lo()<=.75)break;
    I x=min(l.lo(),c.L0.lo());
    I A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
    I upper=l*(A*square(l-c.L0)+2*square(h)/3)/den;
    w=common(w,I(.5,.5)*upper.hi());
  }
  if(r.lo()<.001 || (l-c.L0).mag()>.22)return false;
  I p=w/l,h=p-3*a;
  if(p.hi()>.15 || h.mag()>.25)return false;
