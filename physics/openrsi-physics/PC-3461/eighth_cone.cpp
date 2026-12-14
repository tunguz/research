// Early cone in canonical coordinates, including the incoming radial phase.
bool beforeTurn(const Box &u,const Pars &c) {
  auto S=u.state();
  auto [r,p,l,h,j]=S;
  if(r.lo()>.6 || p.lo()>.06 || l.lo()<.65 || h.mag()>.3 || (l-c.L0).mag()>.24)return false;
  try{
    I g=reconstruct(S);
    I W=centered(u,c,2),q=c.J0/(4-2*c.m);
    I U=-W-centered(u,c,4);
    I M=clampI(-U/c.z,0,(-U/c.z).hi());
    if(M.hi()>.5199999)return false;
    double Mx=.0599999,Px=.080999,Ex=.312499,Rx=1.049999,K=.8,C=.54,A0=1.21,Ac=.45,Ar=.45,upw=.73,lw=.12;
    if(c.d.hi()<.3999999){Mx=.519999;Px=.649999;Ex=.874999;Rx=1.099999;K=1.;C=1.25;A0=2.70;Ac=1.5;Ar=0;upw=1.15;lw=.4;}
    else if(c.d.hi()<.4999999){Mx=.159999;Px=.329999;Ex=.499999;Rx=1.099999;K=.85;C=.73;A0=1.49;Ac=.69;Ar=.28;upw=.88;lw=.25;}
    else if(c.d.hi()<.5799999){Mx=.099999;Px=.149999;Ex=.390624;Rx=1.099999;K=.82;C=.64;A0=1.41;Ac=.60;Ar=.39;upw=.85;lw=.18;}
    if(M.hi()>Mx)return false;
    U=-M*c.z;
    p=clampI(p,0,p.hi());
    I e=-(W+q*U)/3, et=-(h+q*p)/3, E=e/c.z, chi=c.a*e-c.b*U;
    I f=root(I(2))*expSmall(-chi)/c.d;
    I R=f*(r+c.a*et-c.b*p), Z=f*c.d*et/c.z,P=f*p/c.z;
    if(P.hi()>Px || E.mag()>Ex || R.hi()>Rx)return false;
    I H=c.m*(1-c.m)/(2-c.m);
    I low=-1/(1+H*M);
    R=clampI(R,low.lo(),R.hi());
    I F=root(1-H*M),L=(1-1.5*H*M)/F;
    I B=Z+c.d*R*E/2, Y=P+1.5*c.d*E*B;
    I delta=Y-M*F+.75*c.z*L*square(E);
    if((delta-(upw+1.e-8)*c.z*M).lo()>0 || (delta+(lw+1.e-8)*c.z*M).hi()<0) throw Drop{};
    auto [dr,dp,dl,dh,dj]=u.tangent();
    I dg=(-dl-dj+4*(dr*p+r*dp)-2*((2*p+h)*dp+(p+2*h)*dh)/3)/6;
    I dU=c.m.hi()>.46?3*dg/g+dl/l:-dj/j-dl/l;
    if((2*g-j).lo()>.005){
      I alt=(4*(dr*p+r*dp)-2*((2*p+h)*dp+(p+2*h)*dh)/3+(2*g+j-l)*dl/l)/(2*g-j);
      dU=impose(dU,alt);
    }
    I de=-(dl/l+q*dU)/3,dt=-(dh+q*dp)/3,dc=c.a*de-c.b*dU;
    I dE=de/c.z,dZ=f*c.d*(dt-et*dc)/c.z;
    I dR=f*(dr+c.a*dt-c.b*dp)-R*dc,dP=f*(dp-p*dc)/c.z;
    I dB=dZ+c.d*(E*dR+R*dE)/2;
    I dX=dU/c.z+1.5*c.z*E*dE;
    I dY=dP+1.5*c.d*(E*dB+B*dE);
    I D=dY+L*dX, T=Y*dR, A=I(A0-1.e-7)-Ac*root(I(M.hi()))-Ar*(1+R);
    I v=lowerAbs(D), N=M*((c.O2-c.z*square(R)/4)*square(dE)+square(dB));
    if(v.lo()>1.e-30 && (v*(K-1.e-8)).lo()>dX.mag() && T.mag()<(A*v).lo() &&
       (v*v*(C*C-1.e-8)).lo()>N.hi())return true;
    return false;
  }catch(Bad&){return false;}
}
