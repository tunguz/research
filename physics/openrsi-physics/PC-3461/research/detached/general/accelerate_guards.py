"""Finite high-order state exclusions. See accelerate_guards.md for the proof."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, floor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

import halfline_vertex as hv
import finite_vertices
import interior_curvature

HERE = Path(__file__).resolve().parent
SOURCE = [
    "041a147785d40d191d5cc7b86c4ff82f1d4dae36d0f415d88c346f1976a3e1a6",
    "5c4f909225acfc51af099f7d0804fe6b7eed9e90bc24bad0d444d31857b01352",
]
MASK = [
    "9610aea14bab3de752723c657b49f1af9278356446e4542bfb070702a550916f",
    "13bc6b80659178ed92ff24662ea3b60ae05b4b5c78112209b51bac60cd57d209",
]
# count, germs, steps, surviving cells, scalar cuts, jet cuts, omitted siblings.
COUNTS = [
    (993831, 983991, 12553660, 7611, 454130, 8659, 53119),
    (3142557, 3134065, 52866602, 1468280, 98030, 8492, 0),
]


def source(fine=False):
    s = finite_vertices.sources()["j"]
    assert sha256(s.encode()).hexdigest() == finite_vertices.SHA["j"]
    s = s[: s.index("  bool cover(Input a, int lev = 0) {")]
    s = hv.sub(s, "r*r-8*q", "r*r-4*q")
    s = hv.sub(s, "for (int k = 0; k < 128; k++)", "for (int k = 0; k < 64; k++)")
    s = hv.sub(s, "double cut = upper", "double cut = false")
    s = hv.sub(s, "Box u = start(a, 0, 16, cut);", "Box u = start(a, 0, 18, cut);")
    s += r"""  int cx=0, cy=0, cz=0, cap=8;
   long closed=0;
   bool cover(Input a, int lev = 0) {
    ++count;
    depth = max(depth, lev);
    auto [P, D, g] = a;
    I B = g * g * P, K = 2 * g * P * D;

    if((g/2+3*P/16+D/48).lo()>1 || B.lo()>.125 || (160*K).lo()>7 ||
        ((6*g-4)*g*P+sq(P)+2*g*D).hi()<0) {
        ++cuts;return true;
    }
    I A=angular(K);
    if ((B-A).lo()>0 || (8*A*P*sq(D)).lo()>1){++cuts;return true;}
    if(P.r<=.125 && g.r<=.0625 && D.r<=.5 && test(a,A)){
        ++drops;return true;
    }
"""
    if fine:
        s += r"""    bool cell=g.r<=1./512&&P.r<=1./256&&D.r<=1./1024;
    if(cell) {
      cx=int(g.x*256); cy=int(P.x*128); cz=int(D.x*512);
      assert(g.x==(cx+.5)/256&&P.x==(cy+.5)/128&&D.x==(cz+.5)/512);
      assert(g.r==1./512&&P.r==1./256&&D.r==1./1024);
      ++charts; printf("%d %d %d\n",cx,cy,cz);return true;
    }
    double a0=g.r>1./512 ? g.r : 0, a1=P.r>1./256 ? .5*P.r : 0,
        a2=D.r>1./1024 ? .55*D.r : 0;
    I &z = a0 >= max(a1,a2) ? a.m : a1>=a2 ? a.X : a.t;
"""
    else:
        s += r"""    bool cell=lev==13;
    if(cell) {
      cx=int(g.x*64); cy=int(P.x*32); cz=int(D.x*32);
      assert(g.x==(cx+.5)/64&&P.x==(cy+.5)/32&&D.x==(cz+.5)/32);
      assert(g.r==1./128&&P.r==1./64&&D.r==1./64);
    }
    if(lev>=13+cap) { ++charts; printf("%d %d %d\n",cx,cy,cz);return false; }
    double a0=lev>=13||g.r>1./128 ? g.r : 0, a1=lev>=13||P.r>1./64 ? .5*P.r : 0,
        a2=lev>=13||D.r>1./64 ? (lev>=13?.55:.25)*D.r : 0;
    I &z = a0 >= max(a1,a2) ? a.m : a1>=a2 ? a.X : a.t;
"""
    s += r"""    double x=z.x; z.r*=.5;
    for(int k:{-1,1}){
      z.x=x+k*z.r;
      assert(z.x-x==k*z.r);
      if(!cover(a,lev+1)){if(k<0)++closed;return cell;}
    }
    return true;
  }
};
int main(int argc,char **argv) {
  assert(std::fegetround()==FE_TONEAREST);
  volatile double subnormal=std::numeric_limits<double>::min()/2;
  assert(subnormal>0&&subnormal+subnormal==std::numeric_limits<double>::min());
  if(argc!=3) return 2;
  int j=atoi(argv[1]);
  if(j<0||j>=88) return 2;
  Cover u;
  u.upper=true; u.cap=atoi(argv[2]);
"""
    if fine:
        s += r"""  int i,k;
  while(scanf("%d %d",&i,&k)==2){
    if(!u.cover({I((j+.5)/32,1./64),I((k+.5)/32,1./64),I((i+.5)/64,1./128)}))return 1;
  }
"""
    else:
        s += r"""  if(!u.cover({I((j+.5)/32,1./64),I(2.,2.),I(.5,.5)}))return 1;
"""
    s += r"""  printf("PASS %d %ld %ld %ld %ld %ld %ld %ld %d\n",j,u.count,u.germs,u.steps,u.charts,u.drops,u.cuts,u.closed,u.depth);
}
"""
    assert sha256(s.encode()).hexdigest() == SOURCE[fine]
    return s


def tube(rows):
    # width 2^-17 covers 2e-5 a^2 for all a<=1/2.
    e = Q(1, 2**17)
    total = broad = tight = 0
    for i, j, lo, hi in rows:
        g, h = Q(i, 256), Q(i + 1, 256)
        p, q = Q(j, 128), Q(j + 1, 128)
        # g<=1/2 makes the two-factor expression decrease in g, increase in P.
        m = max(lo, ceil(512 * (2 * (1 - h) * (p - h) - e)) - 1)
        n = min(hi, floor(512 * (2 * (1 - g) * (q - g) + e)) + 1)
        if n <= m:
            continue
        total += n - m
        for index, rho in enumerate((Q(1, 128), Q(11, 262144))):
            hits = set()

            def add(t, u, x, y):
                if t <= q and p <= u:
                    hits.update(
                        range(max(m, ceil(512 * x) - 1), min(n, floor(512 * y) + 1))
                    )

            if g < Q(1, 3):
                r2 = (1 - 3 * g) ** 2 / 4
                add(
                    (1 + g) ** 2 / 4 - rho * r2,
                    (1 + h) ** 2 / 4 + rho * r2,
                    (1 - h) ** 3 / 2 - 2 * rho * r2 - e,
                    (1 - g) ** 3 / 2 + 2 * rho * r2 + e,
                )
            if h >= Q(1, 3):
                add(
                    2 * g * (1 - g) - 5 * e,
                    2 * h * (1 - h) + 5 * e,
                    2 * h * (1 - h) * (1 - 2 * h) - 8 * e,
                    2 * g * (1 - g) * (1 - 2 * g) + 8 * e,
                )
            if index == 0:
                broad += len(hits)
            else:
                tight += len(hits)
    return total, broad, tight


def slopes():
    # Adapt the earlier variable-angular solver. The finite pressure error
    # is covered even without the exponentially small factor in Section 1.
    s = interior_curvature.slopes()
    s = hv.sub(s, "G * L)).l > 0)", "G * L)).l > 0x1p-80)")
    s = hv.sub(s, ".000019)", ".00019)")
    s = hv.sub(
        s,
        "if (Q.l <= 0)\n          return false;",
        "if (Q.l <= 0 || (I(h)*h/(u.a*Q)).h>1e8)\n          return false;",
    )
    assert (
        sha256(s.encode()).hexdigest()
        == "88d3d78780e82d121e4ba93847deaa0e49f4e4f7a54d49acc2e9ef1f269ef202"
    )
    return s


def margins():
    # Coefficients in increasing powers of R of the pressure comparison.
    d, b = Q(57, 64), Q(3, 8)
    assert d + b == Q(81, 64) and d + b - 1 == Q(17, 64) and d - b > 0
    assert (d * d - b / 2 - Q(1, 2), (2 * b - 1) * d, b * b) == (
        Q(19, 64) ** 2 + Q(72, 4096),
        -2 * b * Q(19, 64),
        b * b,
    )
    a0 = Q(11, 64) ** 2
    m = (1 + a0) / 3
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) > Q(7, 160)
    assert 10**6 * (21 * 10**12 + 2100 * 600) / a0 < 711 * 10**18
    assert a0 / 3 > Q(1, 512) and 512**2 * Q(11, 4) < 2**21
    lo, hi = Q(2, 10**6), Q(2, 10**5)
    assert hi / 4 < Q(1, 2**17) and hi * a0**2 > Q(1, 2**26)
    assert Q(4, 9 * 81 * 6) > 30 * hi and hi * 9 < Q(".00019")
    delta = Q(7, 128) + 5 * Q(".00019")
    assert delta < Q(".056") and lo * (1 + delta) < Q(".00000215")
    assert a0**2 > (1 + delta) / 256**2 and 10**4 * 2**25 + 1 < 2 * 10**13


def mask(fine):
    path = HERE / ("accelerate_guards_fine.tsv" if fine else "accelerate_guards.tsv")
    data = path.read_bytes()
    assert sha256(data).hexdigest() == MASK[fine]
    rows = [tuple(map(int, l.split())) for l in data.splitlines()]
    assert rows == sorted(rows)
    assert len(rows) == (22992 if fine else 1649)
    assert len({(i, j) for i, j, k, l in rows}) == (22472 if fine else 1637)
    assert sum(l - k for i, j, k, l in rows) == COUNTS[fine][3]
    for i, j, k, l in rows:
        assert 0 <= i < (128 if fine else 64) and 0 <= j < (352 if fine else 88)
        assert 0 <= k < l <= (2048 if fine else 128)
    for a, b in zip(rows, rows[1:]):
        assert a[:2] != b[:2] or a[3] < b[2]
    if fine:
        assert max(l for i, j, k, l in rows) == 827
        assert [
            min(4 * j + k for i, j, k, l in rows if i // 8 == v) for v in range(16)
        ] == [
            293,
            283,
            261,
            245,
            229,
            216,
            205,
            207,
            215,
            217,
            212,
            211,
            201,
            188,
            176,
            161,
        ]
        assert tube(rows) == (9005, 704, 506)
    else:
        assert min(j + k for i, j, k, l in rows if i < 32) == 9
        for I, J, K in [(0, 83, 52), (32, 17, 14), (48, 5, 5)]:
            assert max(j + 1 for i, j, k, l in rows if i >= I) == J
            assert max(l for i, j, k, l in rows if i >= I) == K
    return rows


def roots(rows):
    jobs = [set() for _ in range(88)]
    for i, j, k, l in rows:
        if i < 32:
            jobs[j].update((i, z) for z in range(k, l))
    assert sum(map(len, jobs)) == 7047
    return jobs


def verify(fine, rows, jobs, binary, workers):
    start = monotonic()
    expected = [{} for _ in range(88)]
    for i, j, k, l in rows:
        d = expected[j // 4 if fine else j]
        d.setdefault((i, j), set()).update(range(k, l))

    def run_column(j):
        inp = "".join(f"{i} {k}\n" for i, k in sorted(jobs[j])) if fine else ""
        out = run(
            [binary, str(j), "0" if fine else "8"],
            text=True,
            capture_output=True,
            input=inp,
            check=True,
        )
        lines = out.stdout.splitlines()
        fields = lines[-1].split()
        assert fields[:2] == ["PASS", str(j)]
        vals = tuple(map(int, fields[2:]))
        cells, germs, steps, live, drops, cuts, closed, depth = vals
        assert live == len(lines) - 1 and depth <= (8 if fine else 21)
        assert (
            cells + (len(jobs[j]) if fine else 1) == 2 * (live + drops + cuts) + closed
        )
        if fine:
            assert closed == 0
        d = expected[j]
        for line in lines[:-1]:
            i, y, k = map(int, line.split())
            d[i, y].remove(k)
        assert not any(d.values())
        return vals[:-1]

    with ThreadPoolExecutor(max_workers=workers) as pool:
        totals = tuple(map(sum, zip(*pool.map(run_column, range(88)))))
    assert totals == COUNTS[fine], totals
    print(
        "PASS",
        "fine" if fine else "coarse",
        totals,
        round(monotonic() - start, 2),
        "seconds",
        flush=True,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    keys = ["coarse", "fine", "affine"]
    parser.add_argument("--source", choices=keys)
    parser.add_argument("--replay", choices=keys + ["all"], nargs="?", const="all")
    args = parser.parse_args()
    codes = dict(zip(keys, [source(False), source(True), slopes()]))
    if args.source:
        print(codes[args.source], end="")
        return
    margins()
    coarse, fine = mask(False), mask(True)
    jobs = roots(coarse)
    for i, j, k, l in fine:
        assert all(
            (i // 4, z) in jobs[j // 4] for z in range(k // 16, (l - 1) // 16 + 1)
        )
    print(
        "PASS source and mask hashes, containment, exact guards and tube counts",
        flush=True,
    )
    if not args.replay:
        return
    with TemporaryDirectory() as directory:
        for name in keys:
            if args.replay not in ["all", name]:
                continue
            binary = Path(directory) / name
            path = binary.with_suffix(".cpp")
            path.write_text(codes[name])
            hv.compile_cpp(path, binary)
            if name == "affine":
                out = run([binary], text=True, capture_output=True, check=True)
                assert out.stdout.splitlines() == [
                    "PASS from 2^-7, 2054 cells 2666184 steps, leaves 67 58 34 33 656 323",
                    "PASS from 2^-15, 1598 cells 6513599 steps, leaves 0 0 0 0 424 431",
                ]
                print(out.stdout, end="")
            else:
                verify(
                    name == "fine",
                    fine if name == "fine" else coarse,
                    jobs,
                    binary,
                    args.jobs,
                )


if __name__ == "__main__":
    main()
