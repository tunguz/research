// Appended to the six-variable solver by halfline_order.py.
namespace raw {
const char *compare(I g,I b,I m) {
  if(g.lo()<=0 || g.hi()>=1 || (3*m).lo()<=1 || m.hi()>=.5 ||
     ((b-g).lo()<=0 && (b-g).hi()>=0))return "unknown";
  I A=2*m*m*m*(1-m), K=4*A*(1-m)*(1-2*m);
  I j=K/(4*g*(1-g));
  I s=root(sq(b)+4*j);
  I P=b.x>=0?(s+b)/2:2*j/(s-b);
  I D=b.x>=0?4*(1-g)*j/(s+b):(1-g)*(s-b);
  if(P.lo()<=0 || D.lo()<=0)return "unknown";
  if((g*g*P-A).lo()>0)return "outside";
  if((g*g*P-A).hi()>=0)return "unknown";
  if((6*g+P/g+2*D/P).hi()<4)return "below";
  Box q;
  for (double x=.0625;;x*=.5) {
    if(x<0x1p-18)return "unknown";
    try { q=seed(g,P,D,24,x);break; } catch(Bad&) {}
  }
  for(int n=0;n<800;n++){
    auto [R,G,a,L,F,B]=q.state();
    if((G*G*G*L-A).lo()>0)return "above";
    if(F.hi()<0 || R.hi()<-.75)return "below";
    if(maximum(q.r)>.02)return "unknown";
    double v=max({R.mag(),a.mag(),L.mag()});
    double h=v>8?.015625:v>3?.03125:v>1.5?.0625:.125;
    for(;;h*=.5){
      if(h<0x1p-18)return "unknown";
      try{q=advance(q,h);break;}catch(Bad&) {}
    }
  }
  return "unknown";
}
}
int main(){
  assert(std::fegetround()==FE_TONEAREST);
  volatile double half=std::numeric_limits<double>::min()/2;
  assert(half>0&&half+half==std::numeric_limits<double>::min());
  long i,j,k,l,m,n;
  while(scanf("%ld %ld %ld %ld %ld %ld",&i,&j,&k,&l,&m,&n)==6) {
    for(long a:{i,j,k,l,m,n})assert(-0x1p50<a && a<0x1p50);
    assert(j>0&&l>0&&n>0);
    try {
      puts(raw::compare(raw::I(i)/j,raw::I(k)/l,raw::I(m)/n));
    } catch(raw::Bad&){puts("unknown");}
  }
}
