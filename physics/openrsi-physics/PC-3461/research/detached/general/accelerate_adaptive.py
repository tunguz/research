"""Adaptive angular cover in the physical endpoint jets P, H=P+D and a sheared g."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import compile_cpp, section, sub
from effective_shadow import pad, margins
import scale_upper

HASHES = {
    "split": "3cc894dd66f9052c6b6b4a8c9b4e72aa8319bdb621e6556dc03a05ce3cd89092",
    "lower": "a97d0d5e136bfa9d78f675621fede797d6964f11a855324e91ab266d35612166",
    "wide": "c7222890452327ee40837b14a417bd84ad9d1375d16285b68d084bc56d6de27a",
    "fitted": "9d47002e70f0e229bce5340e0ff218a771c968ed7e3d54f3224759c24a8c9078",
    "flat": "e321fcaa890f6ffd39d67b57fd6ab1bdf309f5cb1fa9db01cde19a8d23ba5150",
}


def table():
    """Each integer parameter is an exact multiple of 2^-22 after scaling."""
    rows = Path(__file__).with_suffix(".coeffs").read_text().splitlines()
    assert len(rows) == 6 * 4 * 8
    data = []
    for row in rows:
        v = list(map(int, row.split()))
        assert len(v) == 6 and sum(map(abs, v)) < 2**24
        data.append("{" + ",".join(str(c / 2**22) for c in v) + "},")
    return "\n".join(data)


def wide():
    s = pad(scale_upper.source())
    s = section(
        s, "constexpr double surf[", "I dirs[4][4];", """double shear,ref,low,high;\n"""
    )
    s = section(
        s,
        "  T one=R.point(1), G=input(major,0), P=input(lam,1);",
        "  T g[36]",
        """  T one=R.point(1), P=input(lam,1), H=input(rad,2);
  T D = R.plus(H,P,-1);
  T G = R.plus(R.plus(input(major,0),P,-.5),R.plus(H,R.point(ref),-1),-shear);
""",
    )
    s = section(
        s,
        "bool trial(I g,",
        "  Pars c(m, 0.);",
        """bool trial(I s, I P, I H, int &k) {
  I g=impose(s-.5*P-shear*(H-ref),I((low+high)/2,(high-low)/2));
  I D=impose(H-P,I(2.,2.));
  I kv=2*g*P*D;
  if(kv.lo()>.04376 || ((6*g-4)*g*P+sq(P)+2*g*D).hi()<0 || (g*g*P).lo()>.125){
    excluded++;return true;
  }
  kv=impose(kv,I(.5,.5)*.04376);
  I m=mBound(kv);
""",
    )
    s = section(
        s,
        "  I w=2*(1-g);",
        "  for (k = 0;",
        """  if((g*g*P-cap).lo()>0) {excluded++;return true;}
  for(int j=0;j<4;j++) {
    I dg = g, dp= j<2 ? -P : I(0.), dd = j<2 ? I(0.) : -D;
    I dh=dp+dd;
    int sign=j%2?1:-1;
    dirs[j][0]=sign*(dg+.5*dp+shear*dh);
    dirs[j][1]=sign*dp;
    dirs[j][2]=sign*dh;
  }
  auto q=seed(s,P,H,28,.15625);
""",
    )
    s = section(
        s,
        "      if(late(r,G,L,F,c))",
        "    } catch (Bad &) {",
        """      if(late(r,G,L,F,c))for(int j=0;j<4;j++){
        q.slope=dirs[j][0]; q.dlambda=dirs[j][1]; q.drad=dirs[j][2];
        if(cone(q,0.,c)){proved++;return true;}
      }
""",
    )
    s = section(
        s,
        "bool cover(",
        "int main(",
        r"""int limit;
bool cover(I s, I P, I H,int lev=0){
 depth=max(depth,lev);
 ++cells;
 int k=0;
 try{
   if(trial(s,P,H,k))return true;
 } catch(Bad&){} catch(Drop&){excluded++;return true;}
 if(lev>55||cells>limit){
  printf("FAIL %.12g+%.3g %.12g+%.3g %.12g+%.3g k=%d ",s.x,s.r,P.x,P.r,H.x,H.r,k);return false;
 }
 double a0 = .55 * pow(H.x, -.382);
 double v = P.r * std::min(1., 1.2 * pow(H.x, .38));
 I &a = s.r > max(v,H.r)*a0?s:v>H.r?P:H;
 double x=a.x;
 a.r*=.5;
 for(int i:{-1,1}){
  a.x=x+i*a.r;
  assert(a.x-x==i*a.r);
  if(!cover(s,P,H,lev+1))return false;
 }
 return true;
}
}
""",
    )
    s = (
        s[: s.index("  assert(argc == 4);")]
        + s[s.index("  assert(std::fegetround()") : s.index("  int i=atoi(argv[1])")]
        + r"""  assert(argc==6);
  int n=atoi(argv[1]), l=atoi(argv[2]), u=atoi(argv[3]);
  limit=atoi(argv[5]);
  double r=ldexp(.5,-n);
  low=l/16.; high=u/16.;
  ref=3*r; shear=atoi(argv[4])/8.;
  double t=min(2*r,.25);
  I s((low+high+t)/2,(high-low+t)/2+shear*r);
  I p(t,t),h(3*r,r);
  bool ok=cover(s,p,h);
  printf("%d %d %d %g %ld %ld %ld %ld %d\n",n,l,u,shear,cells,proved,excluded,steps,depth);
  return !ok;
}
"""
    )
    return s


def fitted():
    s = wide()
    s = section(
        s,
        "double shear,ref,low,high;",
        "I dirs[4][4];",
        """constexpr double coeff[][6]={
"""
        + table()
        + """
};
const double *C;
double p0,h0,z,scale;
I pred(I P,I H) {
 I x=z*(P-p0),y=z*(H-h0);
 return C[0]+x*(C[1]+C[3]*x+C[4]*y)+y*(C[2]+C[5]*y);
}
""",
    )
    s = sub(
        s,
        "  T G = R.plus(R.plus(input(major,0),P,-.5),R.plus(H,R.point(ref),-1),-shear);",
        """  T dx=R.scale(R.plus(P,R.point(p0),-1),z),dy=R.scale(R.plus(H,R.point(h0),-1),z);
  T G=R.plus(input(major,0), R.point(C[0]));
  G=R.plus(G,R.mul(dx,R.plus(R.plus(R.point(C[1]),dx,C[3]),dy,C[4])));
  G=R.plus(G,R.mul(dy,R.plus(R.point(C[2]),dy,C[5])));""",
    )
    s = sub(
        s,
        "I g=impose(s-.5*P-shear*(H-ref),I((low+high)/2,(high-low)/2));",
        """if ((H-P).hi()<0){excluded++;return true;}
  I g=impose(s+pred(P,H),I(.75,.25));""",
    )
    s = sub(
        s,
        "  for(int j=0;j<4;j++) {",
        """  I x=z*(P-p0),y=z*(H-h0);
  I fP=z*(C[1]+2*C[3]*x+C[4]*y);
  I fH=z*(C[2]+2*C[5]*y+C[4]*x);
  for(int j=0;j<4;j++) {""",
    )
    s = sub(s, "dg+.5*dp+shear*dh", "dg-fP*dp-fH*dh")
    s = section(
        s,
        " double a0 = .55",
        " double x=a.x;",
        """ double m=max(H.r,P.r);
 I &a=s.r>max(scale*m,min(4*m,.25*abs(s.x)))?s:H.r>=P.r?H:P;
""",
    )
    s = section(
        s,
        "  assert(argc==6);",
        "  return !ok;",
        r"""  assert(argc==6);
  int n=atoi(argv[1]),i=atoi(argv[2]),j=atoi(argv[3]);
  scale=ldexp(1.,-atoi(argv[4]));limit=atoi(argv[5]);
  assert(n>=2&&n<=7&&i>=0&&i<=4+j&&j>=0&&j<4);
  C=coeff[(n-2)*32+8*j+i]; z=ldexp(1.,n);
  double h=.125/z;
  p0=(2*i+1)*h;h0=(9+2*j)*h;
  I P(p0,h),H(h0,h);
  I range=pred(P,H);
  assert(range.lo()>-1&&range.hi()<2);
  bool ok=cover(I(0,2),P,H);
  printf("%d %d %d %g %ld %ld %ld %ld %d\n",n,i,j,scale,cells,proved,excluded,steps,depth);
""",
    )
    return s


def split():
    s = fitted()
    s = sub(s, "  assert(argc==6);", "  assert(argc==9);")
    s = sub(
        s,
        "  bool ok=cover(I(0,2),P,H);",
        """  int b=atoi(argv[6]),d=atoi(argv[7]), f=atoi(argv[8]);
  assert(f>0&&!(f&(f-1))&&0<=b&&b<f&&0<=d&&d<f);
  I p(p0-h+(2*b+1)*h/f,h/f), q(h0-h+(2*d+1)*h/f,h/f);
  bool ok=cover(I(0,2),p,q);
  printf("%d %d %d ",b,d,f);""",
    )
    return sub(s, "seed(s,P,H,28,.15625)", "seed(s,P,H,28,.375)")


def lower():
    raw = Path(__file__).with_name("accelerate_guards_fine.tsv").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "13bc6b80659178ed92ff24662ea3b60ae05b4b5c78112209b51bac60cd57d209"
    )
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert min(4 * j + k for i, j, k, l in rows) == 161
    rows = [
        (i, j, k, min(l, 257)) for i, j, k, l in rows if i < 128 and 4 * j + k <= 256
    ]
    assert all(
        0 <= i < 128 and 0 <= j <= 64 and 0 <= k < l <= 257 for i, j, k, l in rows
    )
    s = split()
    s = sub(
        s,
        "  I g=impose(s+pred(P,H),I(.75,.25));",
        """  I g=impose(s+pred(P,H),I(.25,.25));""",
    )
    s = sub(
        s,
        "  I m=mBound(kv);",
        """  int il=max(0,int(256*g.lo())),iu=min(127,int(256*g.hi()));
  int jl=max(0,int(128*P.lo())),ju=min(64,int(128*P.hi()));
  int kl=max(0,int(512*D.lo())),ku=min(256,int(512*D.hi()));
  bool alive=false;
  for(int a=il/64;a<=iu/64&&!alive;a++){
    int b=max(il-64*a,0), e=min(iu-64*a,63);
    assert(0<=a&&a<2&&0<=b&&b<=e&&e<64);
    unsigned long long mask=(~0ULL<<b)&(~0ULL>>(63-e));
    for(int j=jl;j<=ju&&!alive;j++)for(int k=kl;k<=ku;k++)if(live[j][k][a]&mask){alive=true;break;}
  }
  if(!alive){excluded++;return true;}
  I m=mBound(kv);""",
    )
    s = sub(
        s,
        "bool trial(I s, I P, I H, int &k) {",
        """static_assert(sizeof(unsigned long long)==8);
unsigned long long live[65][257][2];
bool trial(I s, I P, I H, int &k) {""",
    )
    s = sub(
        s,
        "  assert(argc==9);",
        """  assert(argc==9);
  static constexpr int rows[][4]={
"""
        + "".join("{" + ",".join(map(str, row)) + "},\n" for row in rows)
        + """};
  for(auto& row:rows){
    auto [i,j,k,l]=row;
    for(int u=k;u<l;u++)live[j][u][i/64]|=(1ULL<<(i%64));
  }""",
    )

    return s


def source(mode):
    s = {
        "wide": wide,
        "fitted": fitted,
        "flat": fitted,
        "split": split,
        "lower": lower,
    }[mode]()
    if mode == "flat":
        s = sub(
            s,
            "C=coeff[(n-2)*32+8*j+i];",
            "static const double flat[]{.75,0,0,0,0,0}; C=flat;",
        )
        s = sub(
            s,
            "constexpr double coeff[][6]",
            "[[maybe_unused]] constexpr double coeff[][6]",
        )
    assert sha256(s.encode()).hexdigest() == HASHES[mode]
    return s


def roots():
    for n in range(-2, 2):
        yield n, 8, 16
    for n in range(2, 8):
        for j in range(4):
            for i in range(5 + j):
                yield n, i, j


def keys():
    # A positive f denotes the guard-assisted lower region. The upper
    # (2,0,1) tile has a separate 8 by 8 split with signed f = -8.
    for n, i, j in roots():
        if (n, i, j) == (2, 0, 1):
            for b in range(8):
                for d in range(8):
                    yield n, i, j, b, d, -8
        else:
            yield n, i, j, 0, 0, 0
    for j, f in [(1, 2), (2, 4)]:
        for i in range(j + 5):
            for b in range(f):
                for d in range(f):
                    yield 2, i, j, b, d, f


def partition():
    margins()

    def k(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    assert Q(7, 160) < Q(0.04376) < k(Q(343, 1024))
    assert Q(7, 160) < k((1 + Q(81, 1024) ** 2) / 3)
    assert Q(1, 8) / Q(1, 2) ** 2 == Q(1, 2)
    assert Q(1, 2) + 4 <= 2**3
    assert 2 + 450 * Q(3, 8) < 200
    assert len(set(roots())) == 160
    for n, i, j in roots():
        r = Q(2) ** (-n - 1)
        if n <= 1:
            # g in [1/2,1], H in [2r,4r], P<=min(1/2,4r)
            t = min(2 * r, Q(1, 4))
            c = (Q(3, 2) + t) / 2
            a = (Q(1, 2) + t + r) / 2
            assert c - a == Q(1, 2) - r / 2 and c + a == 1 + t + r / 2
        else:
            # quarter-shell cells with D=H-P>0
            assert i < j + 5
            h = r / 4
            assert (9 + 2 * j) * h - h == 2 * r * (1 + Q(j, 4))
            assert (2 * i + 1) * h - h == 2 * r * Q(i, 4)
            assert 2 * (5 + j) * h == (9 + 2 * j) * h + h


def records():
    raw = Path(__file__).with_suffix(".tsv").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "602baaf13d520a980c30881b512f1fb761783827cb3104081b1580c4760e2b99"
    )
    header, *lines = raw.decode().splitlines()
    assert header.split() == "n i j b d f nodes positive excluded steps depth".split()
    data = [tuple(map(int, s.split())) for s in lines]
    assert [r[:6] for r in data] == list(keys())
    seen = set()
    for n, i, j, b, d, f, c, p, e, s, depth in data:
        assert min(p, e, s, depth) >= 0 and c == 2 * (p + e) - 1
        cut = max(1, abs(f))
        assert cut in [1, 2, 4, 8] and 0 <= b < cut and 0 <= d < cut
        # Every split position is dyadic, with denominator bounded by the
        # initial grid scale times 2**depth and coordinates bounded by 8.
        assert max(4, n + 3) + cut.bit_length() - 1 + depth + 4 <= 53
        for x in range(b * 8 // cut, (b + 1) * 8 // cut):
            for y in range(d * 8 // cut, (d + 1) * 8 // cut):
                key = (f > 0, n, i, j, x, y)
                assert key not in seen
                seen.add(key)
    expected = {
        (False, n, i, j, x, y)
        for n, i, j in roots()
        for x in range(8)
        for y in range(8)
    }
    expected.update(
        (True, 2, i, j, x, y)
        for j in (1, 2)
        for i in range(5 + j)
        for x in range(8)
        for y in range(8)
    )
    assert seen == expected
    return data


def check(bin_dir, key):
    n, i, j, b, d, f = key
    if f:
        mode, sc, limit = ("split", 3, 100000) if f < 0 else ("lower", 3, 120000)
    elif n <= 1:
        mode, sc, limit = "wide", 4, 18000
    else:
        mode, sc, limit = "fitted", 1, 180000
    args = [n, i, j, sc, limit] + ([b, d, abs(f)] if f else [])
    out = run(
        [bin_dir / mode, *map(str, args)], check=True, text=True, capture_output=True
    ).stdout.split()
    if f:
        assert tuple(map(int, out[:3])) == (b, d, abs(f))
        out = out[3:]
    assert len(out) == 9 and tuple(map(int, out[:3])) == (n, i, j)
    assert out[3] == ("0.125" if f else "0.5")
    return (*key, *map(int, out[4:]))


def summarize(data):
    print("roots nodes positive excluded steps depth")
    print(
        len(data),
        *(sum(col) for col in list(zip(*data))[6:10]),
        max(row[-1] for row in data)
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--section", choices=("upper", "lower", "all"), default="all")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--algebra",
        action="store_true",
        help="Check the partition, logs and source hashes only",
    )
    parser.add_argument("--source", choices=HASHES)
    parser.add_argument(
        "--benchmark",
        action="store_true",
        help="Compare first fitted tile at n=7 against the flat chart",
    )
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Use assertions and a positive job count")
    if args.source:
        print(source(args.source), end="")
        return
    partition()
    data = records()
    if args.section != "all":
        data = [row for row in data if (row[5] > 0) == (args.section == "lower")]
    modes = {
        "all": ("wide", "fitted", "split", "lower"),
        "upper": ("wide", "fitted", "split"),
        "lower": ("lower",),
    }[args.section]
    if args.benchmark:
        modes = ("flat", "fitted")
    codes = {name: source(name) for name in modes}
    if args.section == "all" and args.algebra:
        source("flat")
    if args.algebra:
        print(
            "Partition, margins, records and generated sources verified. No integration."
        )
        summarize(data)
        return
    with TemporaryDirectory() as td:
        path = Path(td)
        for name in modes:
            p = path / (name + ".cpp")
            p.write_text(codes[name])
            compile_cpp(p, path / name)
        if args.benchmark:
            for name in ("flat", "fitted"):
                ans = run(
                    [path / name, "7", "0", "0", "1", "50000"],
                    text=True,
                    capture_output=True,
                )
                expected = {
                    "flat": (45145, 10505, 12068, 1544081, 28),
                    "fitted": (4805, 633, 1770, 139200, 25),
                }
                ans.check_returncode()
                parts = ans.stdout.split()
                assert parts[:4] == ["7", "0", "0", "0.5"]
                assert tuple(map(int, parts[4:])) == expected[name]
                print(name, ans.stdout, end="")
            return
        with ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(lambda row: check(path, row[:6]), data))
        assert results == data
        summarize(results)
        print("Interval replay passed.")


if __name__ == "__main__":
    main()
