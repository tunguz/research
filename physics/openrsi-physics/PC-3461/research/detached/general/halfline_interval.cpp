// Regular-jet half-line test with arbitrary positive variation of K.
// See halfline_interval.md for why the inhomogeneous terms preserve each cone.
bool incoming(const Box &u, const Pars &c) {
  if (u.t<1.0) return false;
  try {
    auto S=u.state();
    auto [r,p,l,h,j]=S;
    if(r.lo()>.72 || p.lo()>.12 || l.lo()<.5 || h.mag()>.55 || (l-c.L0).mag()>.46) return false;
    p=clampI(p,0,p.hi());
    I Lw=l-c.L0,Jw=j-c.J0;
    for(int iter=0;iter<3;iter++){
      r=impose(r,viaPressure(u,0,p));
      l=impose(l,viaPressure(u,2,p));
      h=impose(h,viaPressure(u,3,p));
      j=impose(j,viaPressure(u,4,p));
      Lw=impose(Lw,viaPressure(u,2,p,2)-(2-2*I(c.m.x)));
      Jw=impose(Jw,viaPressure(u,4,p,4)-(2-4*I(c.m.x)));
      I den=4*r-2*(p+h)/3;
      if(den.lo()<=0 || (2*reconstruct({r,p,l,h,j})-j).lo()<=0 || l.lo()<=.75)break;
      I x=min(l.lo(),c.L0.lo());
      I A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
      p=clampI(p,0,min(p.hi(),((A*square(Lw)+2*square(h)/3)/den).hi()));
    }
    I G=reconstruct({r,p,l,h,j});
    I W=logRatio(1+Lw/c.L0);
    I deficit=c.m.hi()>.47 ? -3*logRatio(G/c.m)-W : W+logRatio(1+Jw/c.J0);
    I raw=deficit/c.z;
    double cap=min(raw.hi(),(-logarithm(c.minT)/c.z).hi());
    if(cap>2. || cap<0.) return false;
    I M=clampI(raw,0.,cap), U=-M*c.z;
    p=clampI(p,0.,p.hi());
    I q=c.J0/(4-2*c.m), e=-(W+q*U)/3, E=e/c.z, et=-(h+q*p)/3;
    I chi=c.a*e-c.b*U, f=root(I(2))*expSmall(-chi)/c.d;
    I R=f*(r+c.a*et-c.b*p), P=f*p/c.z, Z=f*c.d*et/c.z;
    if(R.hi()>1.2 || E.mag()>1.5 || P.hi()>2.) return false;
    I b=c.m*(1-c.m)/(2-c.m);
    R=clampI(R,(-1/(1+b*M)).lo(),R.hi());
    auto [dr,dp,dl,dh,dj]=u.tangent();
    I dG=(-dl-dj+4*(dr*p+r*dp)-2*((2*p+h)*dp+(p+2*h)*dh)/3)/6;
    I dU=3*dG/G+dl/l, de=-(dl/l+q*dU)/3, dE=de/c.z;
    I dchi=c.a*de-c.b*dU, det=-(dh+q*dp)/3;
    I dZ=f*c.d*(det-et*dchi)/c.z, dP=f*(dp-p*dchi)/c.z;
    I dR=f*(dr+c.a*det-c.b*dp)-R*dchi;
    I B=Z+c.d*R*E/2, Y=P+1.5*c.d*E*B;
    I dX=dU/c.z+1.5*c.z*E*dE, dB=dZ+c.d*(R*dE+E*dR)/2;
    I dY=dP+1.5*c.d*(B*dE+E*dB);
    I F=root(1-b*M), L=(1-1.5*b*M)/F;
    I D=dY+L*dX, T=Y*dR;
    I angular=(c.O2-c.z*square(R)/4)*square(dE)+square(dB);
    I Delta=Y-M*F+.75*c.z*L*square(E);
    // d-, d+, M*, p*, E*, R*, l, g+, K, C, a, b, alpha
    constexpr double rows[][13]={
      {0,.25,2,2,1.5,1.2,1.90,1.90,1.14,2.,3.70,2.20,0},
      {0,.30,1.2,2,1.5,1.2,1.68,1.68,1.19,1.72,3.10,1.81,0},
      {0,.40,.52,.65,.875,1.1,.4,1.15,1,1.25,2.70,1.50,0},
      {0,.50,.36,.78,.75,1.1,.31,1,.94,.96,2.08,1.11,.21},
      {.48,.54,.4,.84,52./64,1.1,.29,.94,.91,.85,1.87,.95,.28},
      {.53,.58,.32,.62,47./64,1.1,.24,.92,.90,.78,1.68,.86,.34},
      {.57,.60,.23,.51,42./64,1.1,.22,.90,.88,.73,1.58,.77,.37},
      {.57,.62,.21,.43,40./64,1.1,.22,.90,.88,.76,1.54,.83,.40},
      {.61,.65,.16,.33,36./64,1.1,.19,.85,.87,.72,1.43,.77,.42},
      {.64,.68,.12,.22,31./64,1.1,.16,.8,.84,.68,1.32,.68,.43},
      {0,.71,.06,.081,5./16,1.05,.12,.73,.8,.54,1.21,.45,.45}
    };
    for(auto &row:rows) {
      auto [d0,d1,Mx,Px,Ex,Rx,low,high,K,C,A,beta,alpha]=row;
      if(c.d.lo()<d0+1.e-8 || c.d.hi()>d1-1.e-8 || cap>Mx-1.e-8 ||
         P.hi()>Px-1.e-8 || E.mag()>Ex-1.e-8 || R.hi()>Rx-1.e-8) continue;
      if((Delta+(low+1.e-8)*c.z*M).hi()<0 ||
         (Delta-(high+1.e-8)*c.z*M).lo()>0) throw Drop{};
      double v=D.lo();
      if(v<1.e-32 || v>1.e40) continue;
      I limit=I(A-1.e-7)-beta*root(I(cap))-alpha*(1+R);
      if(dX.mag()<(K-1.e-8)*v && T.mag()<(limit*v).lo() &&
         angular.hi()*cap<(C*C-1.e-8)*v*v) return true;
    }
  } catch(Bad&) {}
  return false;
}
