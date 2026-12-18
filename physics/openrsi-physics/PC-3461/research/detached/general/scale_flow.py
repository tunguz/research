"""Higher-order finite-time flow enclosures for the nonconstant surface."""

import finite_transport as f
from halfline_vertex import section, sub, compile_cpp
from hashlib import sha256
from pathlib import Path
from subprocess import run
from math import isfinite


def indices(n, w):
    mons = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for d in range(2, n + 1):
        mons.extend(
            (d - w * k - j, j, k)
            for k in range(d // w + 1)
            for j in range(d - w * k + 1)
            if (d - w * k - j, j, k) != (0, 0, 1)
        )
    assert len(mons) == len(set(mons))
    return mons


def source(n=5, w=2):
    assert 3 <= n <= 7 and 2 <= w <= n
    s = f.source()
    assert (
        sha256(s.encode()).hexdigest()
        == "3bf53952d61d3d4e8b8d1cb5c9efeb07f1939f136472c2438df682e2033cdf24"
    )
    mons = indices(n, w)
    m = len(mons)

    def deg(x):
        return x[0] + x[1] + w * x[2]

    s = section(
        s,
        "// M, lambda",
        "struct Box",
        f"""
constexpr int NCO={m}, NDEG={n};
using Nine = std::array<double, NCO>;
using Cols = std::array<V, NCO>;
constexpr int degree[]={{ {','.join(str(deg(x)) for x in mons)} }};
""",
    )
    s = (
        s.replace("j < 9;", "j < NCO;")
        .replace("j<9;", "j<NCO;")
        .replace("i < 9;", "i < NCO;")
    )
    s = section(s, "  VI tangent()", "struct T {", "};\n")
    s = section(
        s,
        "  void bounds(const Box &u)",
        "struct Acc",
        """
  double level[NDEG+1]{};
  void bounds(const Box &u){
    wr=r;
    for(int j=0;j<6;++j)wr+=abs(v[j])*u.r[j];
    wr=wide(wr);
    for(int i=0;i<=NDEG;i++)level[i]=0;
    for(int j=0;j<NCO;j++)level[degree[j]]+=abs(a[j])*u.h[j];
    for(int i=NDEG;i>=1;--i)level[i]=wide(level[i]);
    yr=wr;
    for(int i=1;i<=NDEG;++i)yr+=level[i];
    yr=wide(yr);z=wide(abs(x)+yr);yd=d=0;
  }
};
""",
    )
    s = sub(s, "struct Acc {", "using JT=std::array<T,6>;\nstruct Acc {")
    cv = []
    for r, x in enumerate(mons):
        pairs = [
            (i, j)
            for i, y in enumerate(mons)
            for j, z in enumerate(mons)
            if tuple(a + b for a, b in zip(y, z)) == x
        ]
        if pairs:
            cv.append(
                "    a[%i] += " % r
                + " + ".join(f"p.a[{i}]*q.a[{j}]" for i, j in pairs)
                + ";"
            )
    s = section(
        s,
        "    for (int j = 0; j < 6; j++) {\n      int i = ii[j]",
        "    z += p.z",
        "\n".join(cv)
        + """
    r+=abs(p.x)*q.r+abs(q.x)*p.r+p.wr*q.yr+p.yr*q.wr;
    double tail=0;
    for(int i=1;i<=NDEG;++i){
      tail+=q.level[NDEG+1-i];
      r+=p.level[i]*tail;
    }
""",
    )
    s = s.replace("z * 0x1p-44", "z * 0x1p-41")
    s = section(
        s,
        "    I A = f(c),",
        "  void grow(T &x",
        """
    I a[NDEG+1];
    a[0]=f(c);
    I B=f(lo);
    for(int i=1;i<=NDEG+1;i++){
      if(i<=NDEG)a[i]=a[i-1]*(k+1-i)/i/c;
      B=B*(k+1-i)/i/lo;
    }
    T d=v;d.x=0;d.bounds(u);
    T r=point(a[NDEG]);
    for(int i=NDEG-1;i>=0;--i)r=plus(point(a[i]),mul(d,r));
    for(int i=0;i<=NDEG;i++)B=B*v.yr;
    r.r=wide(r.r+B.mag());
    r.bounds(u);
    return r;
  }
""",
    )
    s = sub(s, "Box seed(I major", "Nine shear{};\nBox seed(I major")
    h = []
    for i, x in enumerate(mons[3:], 3):
        h.append(
            "  u.h[%d]=" % i
            + "*".join(f"u.h[{k}]" for k, a in enumerate(x) for _ in range(a))
            + ";"
        )
    s = section(
        s, "  for(int i=0;i<6;i++){\n    int a=ii", "  Ring R{u};", "\n".join(h) + "\n"
    )
    s = sub(s, "D.a[0]=b;D.a[1]=c;", "D.a=shear;D.a[0]=b;D.a[1]=c;D.a[2]=1;")
    s = s[: s.index("int main(){")]
    s = sub(s, "11./32", "343./1024")
    s = sub(
        s,
        "if(v.state()[4].hi()<0)",
        "if(v.state()[4].hi()<0 || v.state()[0].hi()<-.75)",
    )
    s = sub(
        s,
        "    I cap=volumeUpper(2*g*(1+x/2)*(p+y)*(d+b*x+c*y+t));",
        """    I D=d+b*x+c*y+t;"""
        + "".join(
            "D=D+shear[%d]*" % i + "*".join(["x"] * a + ["y"] * b) + ";"
            for i, (a, b, k) in enumerate(mons)
            if k == 0 and a + b > 1
        )
        + """
    I cap=volumeUpper(2*g*(1+x/2)*(p+y)*D);""",
    )
    s += MAIN
    return s


MAIN = r"""
int main(){
  cout<<setprecision(17);
  double g,p,d,rx,ry,rt;
  int steps;
  while(cin>>g>>p>>d>>rx>>ry>>rt>>steps){
    for(double& c:shear)if(!(cin>>c))return 2;
    cout<<g<<' '<<p<<' '<<d<<' '<<rx<<' '<<ry<<' '<<rt<<' '<<steps;
    for(double v:shear)cout<<' '<<v;
    cout<<'\n';
    try{
      if(steps<0){
        countsteps=0;
        double l=rt;
        bool ok=true;
        for(;;){
          double r=steps==-1?l:min(l*4,0x1p-10);
          if(!band(g,p,d,shear[0],shear[1],rx,ry,l,r,0)){ok=false;cout<<"fail+"<<l<<' ';break;}
          if(!band(g,p,d,shear[0],shear[1],rx,ry,-r,-l,0)){ok=false;cout<<"fail-"<<l<<' ';break;}
          if(r==l||r>=0x1p-10)break;
          l=r;
        }
        cout<<(ok?"bracket ":"failed ")<<countsteps<<"\nend\n";
        continue;
      }
      Box v=seed(I(g,rx),I(p,ry),I(d,rt),30,.25,shear[0],shear[1]);
      for(int i=0;i<=steps;i++){
        if(i%8==0 || i==steps){
          cout<<i;
          for(int j=0;j<6;j++){
            double e=0;
            for(int l=0;l<6;l++) e+=abs(v.b[l][j])*v.r[l];
            cout<<' '<<v.c[j]<<' '<<wide(e);
            for(int l=0;l<NCO;l++)cout<<' '<<v.a[l][j];
          }
          cout<<'\n';
        }
        if(i<steps){if(maximum(v.r)>1.e10)throw Bad{}; v=advance(v,.125);}
      }
    }catch(const Bad&){}
    cout<<"end\n";
  }
}
"""


def build(folder, n=5, w=2):
    p = Path(folder) / f"flow{n}{w}.cpp"
    p.write_text(source(n, w))
    compile_cpp(p, p.with_suffix(""))
    return p.with_suffix("")


def forward(exe, chart):
    data = " ".join(map(str, chart)) + "\n"
    res = run([exe], input=data, capture_output=True, text=True, check=True)
    head, *lines, end = res.stdout.splitlines()
    assert end == "end" and list(map(float, head.split())) == list(chart)
    size = len(chart) - 7 + 2
    out = {}
    for line in lines:
        i, *v = map(float, line.split())
        assert len(v) == 6 * size and all(map(isfinite, v))
        out[int(i)] = [v[j : j + size] for j in range(0, len(v), size)]
    return out
