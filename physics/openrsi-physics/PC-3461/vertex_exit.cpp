// Appended to the five-variable physical solver by vertex_flow.py.
constexpr double vu=1./16,vv=1./512,vl=1./256,vj=1./2048,
                 vdw=1./16,vdh=2.,vdj=1./512;
long cells=0,bad=0,excluded=0,proved=0,steps=0;
int depth=0;
Box block(I a,I v,I w,I l,I j) {
  I nu = (root(I(5.))-1)/2;
  I c = 3/(2*(2+nu));
  VI U={c,1.5,0.,-c/(1+nu),0.}, V0={nu,2*nu-1,0.,1.,0.},
     W={0.,1.,0.,1.,0.}, L={.25,.875,1.,-.625,0.}, J={0.,0.,0.,0.,1.};
  Box b{};
  b.h={a.r,0.,v.r};
  b.slope=I(1.);
  // The linear v term is stored in column 2 so its variation can
  // be enclosed in the homogeneous frame, independently of delta u.
  b.w={1.,1.,0.};
  for(int k=0;k<6;k++){
    int f=ii[k], g=jj[k];
    b.h[3+k]=up(b.h[f]*b.h[g]);
    b.w[3+k]=up(b.h[f]*b.w[g]+b.h[g]*b.w[f]);
  }
  V er{},ed{};
  for(int i=0;i<5;i++){
    I y=double(i!=2 && i!=4)+U[i]*a.x+V0[i]*v.x+W[i]*w.x+L[i]*l.x+J[i]*j.x;
    b.c[i]=y.x;
    b.a[0][i]=U[i].x;
    b.a[2][i]=V0[i].x;
    er[i]=wide(y.r+a.r*U[i].r+v.r*V0[i].r);
    ed[i]=wide(U[i].r+vdw*V0[i].r);
    b.b[0][i]=U[i].x;
    b.b[1][i]=V0[i].x;
    b.b[2][i]=W[i].x;
    b.b[3][i]=L[i].x;
    b.b[4][i]=J[i].x;
  }
  b.r={0.,0.,w.r,l.r,j.r}; b.s={0.,vdw,vdw,vdh*vl,vdj};
  auto m=invert(b.b);
  for(int i=0;i<5;i++){
    for(int k=0;k<5;k++){
      b.r[i]+=m[i][k].mag()*er[k];
      b.s[i]+=m[i][k].mag()*ed[k];
    }
    b.r[i]=wide(b.r[i]); b.s[i]=wide(b.s[i]);
  }
  return b;
}
int task;
bool run(I x,I y,I z,I l,I j,int d=0) {
  ++cells;
  depth=max(depth,d);
  Pars c(I(.5-1./2048,1./2048),0.);
  try {
    Box b=block(x,y,z,l,j);
    for(int k=0;k<180;k++){
      ++steps;
      clip(b,c);
      if(task>=0 && cone(b,c)){ ++proved; return true; }
      if(maximum(b.r)>.1 || maximum(b.s)>1.e6)break;
      b=advance(b,.125);
    }
  }catch(Drop&){ ++excluded;return true; }catch(Bad&){}
  if(d>=26||cells>30000) {
    if(!bad++) printf("FAIL %.9g %.9g %.9g %.9g %.9g\n",x.x,y.x,z.x,l.x,j.x);
    return false;
  }
  double peak=std::max({x.r,y.r,z.r,8*l.r,j.r});
  I *p=peak==x.r?&x:peak==y.r?&y:peak==z.r?&z:peak==8*l.r?&l:&j;
  double a=p->x;
  p->r*=.5;
  for(int sg:{-1,1}){
    p->x=a+sg*p->r;
    assert(p->x-a==sg*p->r);
    if(!run(x,y,z,l,j,d+1))return false;
  }
  return true;
}
int main(int argc,char**argv) {
  assert(std::fegetround()==FE_TONEAREST);
  volatile double half=std::numeric_limits<double>::min()/2;
  assert(half>0&&half+half==std::numeric_limits<double>::min());
  if(argc!=2)return 2;
  task=std::atoi(argv[1]);
  if(task < -1 || task>=16)return 2;
  I x=task<0 ? I(-vu) : I(-vu+(2*task+1)*vu/16,vu/16);
  I l=task<0 ? I(vl/2,vl/2) : I(vl);
  bool ok=run(x,I(0,vv),I(0,vv),l,I(vj/2,vj/2));
  printf("cells %ld good %ld excluded %ld steps %ld depth %d\n",cells,proved,excluded,steps,depth);
  return !ok;
}
