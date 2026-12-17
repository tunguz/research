"""Upper angular interval. Replay the cone and comparison signs, then the jets."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from below_warp import angle_source, check, warp
from halfline_vertex import compile_cpp, section, sub

BASE = Path(__file__).resolve().parents[3]


def patch(s):
    """Extra tests for X, at cuts x >= 1/4. See scale_top.md."""
    s = sub(s, "  if ((U/c.z).lo() < -2.0) return false;", "")
    s = sub(s, "  if (R.lo() < -1.1", """  I cm=-U/c.z;
  if (R.hi()<0 && ((-R)*(1+cm*.133+cm*cm*.008)).lo()>1) throw Drop{};
  if(R.hi()<1.99999&&cm.hi()<6&&c.d.hi()<.149999&&c.d.lo()>.078126){
    I Y=k*p/c.z+1.5*c.d*E*(Z+c.d*R*E/2),N=impose(cm-.75*c.z*square(E),I(.5,.5)*cm.hi());
    if((Y-N*root(1.10001-.133999*N)).lo()>0)throw Drop{};
    if((Y-N*root(.899999-.134001*N)).hi()<0)throw Drop{};
  }
  if(cm.hi()>3.5) return false;
  if (R.lo() < -1.1""")
    s = sub(s, "R.hi()<1.20 && E.mag()<1.5", "R.hi()<1.20 && E.mag()<2.0")
    return sub(s, "      {0,.25,2,2", """      {.078125,.12,3.50,4,2,1.2,1.90,1.90,1.70,4.40,8.00,3.80,0},
      {.078125,.15,3.00,4,2,1.2,1.90,1.90,1.58,3.10,6.60,3.00,0},
      {0,.25,2,2""")


def source():
    s = patch(angle_source())
    s = sub(s, "r.hi() < 0 || ", "")
    s = sub(s, "(3*g).lo()>1 || ", "")
    s = sub(s, "kv.hi()<675./16384", "kv.hi()<.04382")
    s = sub(s, ": .25);", ": .375);")
    s = sub(s, "min(.08*h,max(.001*h,.055*abs(s.x)))", ".008*h")
    s = sub(s, "abs(a) > .35", "abs(a) > 1.1")
    s = sub(s, "if (l < .8)", "if (l < .10)")
    s = sub(s, "  chooseFrame(q);", """  if (u.t==0.) q={prop[0],prop[3],prop[2],prop[5],prop[4],prop[1]};
  chooseFrame(q);""")
    s = sub(s, "assert(argc == 4)", "assert(argc == 3)")
    return section(s, "  assert(i>=0&&i<11&&j>=0&&j<16);", '  printf("power %d',
                   """  assert(i>=160&&i<171&&j>=384&&j<512);
  g0=(i+.5)/512;P0=(j+.5)/1024; C=surf[0];
  I g(g0,1./1024),P(P0,1./2048);
  bool ok=cover(g,P,I(5./131072,5./131072));
""")


def shoot(tmp, jobs):
    path = tmp / "top.cpp"
    path.write_text(checked("flow"))
    exe = path.with_suffix("")
    compile_cpp(path, exe)
    keys = [(i, j) for i in range(170, 159, -1) for j in range(384, 512)]
    total = Counter()
    depth = 0
    with ThreadPoolExecutor(jobs) as pool:
        for key, (cnt, d) in zip(keys, pool.map(lambda k: check(exe, k), keys)):
            print(*key, *[cnt[x] for x in ["nodes", "good", "excluded", "steps"]], d, flush=True)
            total.update(cnt)
            depth = max(depth, d)
    print("PASS", len(keys), dict(total), "depth", depth)


def auxiliary(case):
    """Generate the two barrier checks and the enlarged incoming cones."""
    if case == "cones":
        s = (BASE / "all_cone.cpp").read_text().split("int main() {")[0]
        s = sub(s, "I t(0, 1.7);", "I t(0, 1.8);")
        s += """int main() {
  assert(fegetround()==FE_TONEAREST);
  Audit a{q(170),q(440),q(800),q(380),q(190),q(12),q(350)};
  Audit b{q(158),q(310),q(660),q(300),q(190),q(15),q(300)};
  return !(a.run() && b.run());
}
"""
    else:
        s = (BASE / "all_cone_reverse.cpp").read_text().split("void verify_polynomial()")[0]
        if case == "lower":
            s = sub(s, "if (R.l >= 0 && fp0.h <= 0)", "if (R.h <= 0 && fp0.h <= 0)")
            s = sub(s, "return t1.l > 0;", "return t1.h < 0;")
            s = sub(s, "return t.l > 0;", "return t.h < 0;")
        else:
            assert case == "upper"
        num = 90 if case == "lower" else 110
        s += """int main() {
  assert(fegetround()==FE_TONEAREST);
  Bound b{q(15),q(%d),q(134,1000),2};
  if(!b.run({I(.078125,b.dmax.h),I(0,6),I(-1,2),I(-2,2)}))return 1;
  printf("PASS %s barrier %%ld cells\\n",b.calls);
}
""" % (num, case)
    return sub(s, '#include "mid_cone.cpp"', (BASE / "mid_cone.cpp").read_text())


def margins():
    warp.margins()
    assert Q(0.04382) < Q("0.04382")
    assert Q(0.0438893) - Q(5, 65536) < Q("0.04382")
    m = (1 + Q(81, 1024)**2) / 3
    assert 8*m**3*(1-m)**2*(1-2*m) < Q(0.04388929) < Q(0.0438893)
    assert Q(.133) < Q(2, 15) and Q(.008) < Q(2, 15)**2 / 2
    z = Q(15, 100)**2
    r = Q("1.65") * z / Q(".968")
    assert (1-r)**2 > Q(".90") and (1+r)**2 < Q("1.10")
    assert (2 + Q("2.4") * (1 + Q("1.90")*z)) < (
        Q("2.1") - Q("2.4") * Q(".14")) * Q("1.8")**2
    # Both new rows. Use 2 as upper bound on sqrt(M) for the angular term.
    w = 1 - Q("1.2") * z * 2 - Q(".75") * Q(".71") * z**2 * 4
    assert w > Q(".94")
    for M, a, b, c in [(350, 800, 380, 440), (300, 660, 300, 310)]:
        M, a, b, c = (Q(x, 100) for x in (M, a, b, c))
        assert (a - Q(".88"))**2 > b**2 * M
        assert Q(".88") * w > Q(".71") * M * (1 + Q("1.90")*z) * z
        assert c * w > 4*Q(".15")*(Q(".4")+Q(".71")*z*2/4)
    print("PASS angle, comparison and varying-K margins", flush=True)


HASHES = {
    "lower": "7fac3ba5eaf88240610d0c6e332e9d92d34f9c23aa937d128a46404179b88ff7",
    "upper": "8c630845cdae3836175a3aedf39fe1804e6c01c023a5c50d0538187ab9286734",
    "cones": "44e07f368082f7d33e4cacb8ac09382d968d3d94c77aceffb7231c42a77c1198",
    "flow": "f86d8855cc7c219e2ecd154705659e13006e0929171ff03a20f1076e000b25fb",
}


def checked(case):
    text = source() if case == "flow" else auxiliary(case)
    if sha256(text.encode()).hexdigest() != HASHES[case]:
        raise RuntimeError(f"Review changes to {case}")
    return text


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", choices=HASHES)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Enable assertions and choose a positive worker count")
    if args.source:
        print(checked(args.source), end="")
        return

    margins()
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        for key in ("lower", "upper", "cones"):
            path = tmp / f"{key}.cpp"
            path.write_text(checked(key))
            exe = path.with_suffix("")
            compile_cpp(path, exe)
            run([exe], check=True)
        shoot(tmp, args.jobs)


if __name__ == "__main__":
    main()
