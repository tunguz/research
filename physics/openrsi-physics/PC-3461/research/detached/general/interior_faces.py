"""Signed half-line derivative in the P and D tubes. See interior_faces.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run

import contact_middle
from halfline_vertex import compile_cpp, sub
import verify_jet_separation as scalar

# Each row holds (width exponent, tilt, shear, regular-axis evaluation x).
# Rows within each chart run from n=2 to n=8. Width is 2^(-power).
DATA = {
    1: [
        (4, 3, 2, 0.1875),
        (6, 4.5, 5, 0.25),
        (7, 6, 8, 0.3125),
        (7, 7.5, 11, 0.3125),
        (9, 9, 17, 0.3125),
        (9, 11, 20, 0.3125),
        (9, 14, 26, 0.3125),
    ],
    2: [
        (8, 2, 1.5, 0.25),
        (9, 2.5, 3, 0.3125),
        (9, 3.5, 6, 0.375),
        (9, 4, 10, 0.4375),
        (9, 5, 14, 0.5),
        (9, 6, 20, 0.5),
        (9, 7, 25, 0.5),
    ],
}


def margins():
    y = Q(1, 512)
    edge = Q(1, 128)
    w = Q(1, 32)
    # Angular lower bounds when both small-jet alternatives fail.
    assert w * (Q(1, 4) - w) > Q(3, 4) * edge
    assert 2 * w * y * (Q(1, 4) - y) == Q(127, 2**22)
    assert Q(3, 2) * y * (edge - y) == Q(9, 2**19) < Q(127, 2**22)
    assert set(DATA) == {1, 2}
    for v, rows in DATA.items():
        assert len(rows) == 7
        expected = [4, 6, 7, 7, 9, 9, 9] if v == 1 else [8] + [9] * 6
        assert [row[0] for row in rows] == expected
        for n, (power, tilt, shear, cut) in enumerate(rows, 2):
            assert 3 <= power <= 9 and (n != 8 or power >= 8)
            assert 0 < cut <= 0.5 and tilt > 0 and shear > 0
            # Check all initial interval endpoints by exact rational identities.
            r, d = Q(1, 2 ** (n + 1)), Q(1, 2 ** (power + 1))
            lo, hi = Q(1, 8), Q(11, 4) if v == 1 else Q(4)
            center = Q(float((lo + hi) / 2) + tilt * float(3 * r))
            radius = Q(float((hi - lo) / 2) + tilt * float(r) + shear * float(d))
            assert center - radius == lo + Q(tilt) * 2 * r - Q(shear) * d
            assert center + radius == hi + Q(tilt) * 4 * r + Q(shear) * d


def upper_jet_source():
    # Keep the original 1/128 units, but D now denotes the lower endpoint.
    return sub(
        scalar.source(), "I(D/256.,D/256.)", "I((512+D)/256.,(512-D)/256.)"
    )


def source():
    s = contact_middle.source()
    i = s.index("    if (M.hi()")
    j = s.index("      excluded++;", i)
    s = (
        s[:i]
        + """    if (M.hi() < lo || M.lo() > upM || (g+Y).hi() < .0078125 || (M+Y).hi() < .25) {
"""
        + s[j:]
    )
    s = s.replace(
        "  I kv =",
        """  if ((((6*g-4)*P*g) + sq(P) + 2*D*g).hi() < 0 || ((3*g).lo()>=1 && (2*(1-g)*(P-g)-D).lo()>0)) {
     excluded++;
     return true;
  }
  I kv =""",
    )
    s = s.replace("28, ver == 1 ? .3125 : ver == 2 ? .5 : .15625", "28, cut")
    s = s.replace("double shear, ref", "double cut, theta, shear, ref")
    s = (
        s[: s.index("  double a0 = (ver ?")]
        + """  double a0 = std::max(1., std::abs(tilt)/1.5);
  double v = P.r;
  I &a = s.r > max(v*a0, H.r*std::max(1., std::abs(shear))) ? s : v*a0 > H.r*std::max(1.,std::abs(shear)) ? P : H;
"""
        + s[s.index("  double x = a.x;", s.index("  double a0 = (ver ?")) :]
    )
    s = (
        s[: s.index("  assert(argc == 3)")]
        + """  assert(argc==8);
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min()/2;
  assert(half>0. && half+half == std::numeric_limits<double>::min());
  ver=atoi(argv[1]);
  int n=atoi(argv[2]), power=atoi(argv[3]);
  tilt=atof(argv[4]); shear=atof(argv[5]); cut=atof(argv[6]);
  theta=atof(argv[7]);
  double r=ldexp(.5,-n), d=ldexp(.5,-power);
  lo=.125; upM=ver==1 ? 2.75 : 4.;
  beta=0.; ref=d;
  I H(d,d), g(3*r,r), st((lo+upM)/2 + tilt*g.x, (upM-lo)/2+tilt*r+abs(shear)*d);
  bool ok=cover(st,g,H);
  printf("ver %d n %d pow %d cells %ld good %ld excluded %ld steps %ld depth %d\\n", ver,n,power,cells,proved,excluded,steps,depth); 
  return !ok;
}
"""
    )

    return s


def check(exe, key):
    v, n = key
    params = DATA[v][n - 2]
    # The final parameter was reserved for tuning subdivision and is unused.
    res = run([exe, *map(str, [v, n, *params, 1])], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    data = res.stdout.split()
    if data[::2] != "ver n pow cells good excluded steps depth".split():
        raise ValueError(res.stdout)
    j, i, p, c, u, w, k, d = map(int, data[1::2])
    if (
        (j, i, p) != (v, n, params[0])
        or c != 2 * (u + w) - 1
        or min(c, k) <= 0
        or min(d, u, w) < 0
    ):
        raise ValueError(res.stdout)
    return Counter(cells=c, good=u, excluded=w, steps=k), d


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--tile", nargs=2, type=int, metavar=("CHART", "N"))
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Enable assertions and use a positive number of jobs")
    margins()
    code = source()
    if args.source:
        print(code, end="")
        return
    keys = [(v, n) for v in DATA for n in range(2, 9)]
    if args.tile:
        if tuple(args.tile) not in keys:
            parser.error("Choose chart 1 or 2 and exponent n in 2 through 8")
        keys = [tuple(args.tile)]
    else:
        scalar.replay(scalar.source(), [(4, 0, 4, 96, 0), (4, 0, 96, 4, 0)])
        scalar.replay(upper_jet_source(), [(64, 0, 352, 208, 0)])
    print("SHA256", sha256(code.encode()).hexdigest(), flush=True)
    with TemporaryDirectory() as td, ThreadPoolExecutor(args.jobs) as pool:
        total = Counter()
        cpp = Path(td) / "inner.cpp"
        cpp.write_text(code)
        exe = cpp.with_suffix("")
        compile_cpp(cpp, exe)
        for key, (counts, depth) in zip(
            keys, pool.map(lambda key: check(exe, key), keys)
        ):
            total.update(counts)
            print("PASS", key, dict(counts), "depth", depth, flush=True)
        print("PASS", len(keys), "tiles", dict(total), flush=True)


if __name__ == "__main__":
    main()
