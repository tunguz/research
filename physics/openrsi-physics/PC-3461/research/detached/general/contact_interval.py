"""Interval exclusion at large warp and near both small-warp vertices. See contact_interval.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import compile_cpp, sub, section
import slope_faces


def source():
    s = slope_faces.source()
    if (
        sha256(s.encode()).hexdigest()
        != "67bc4fed6dcc0f8ea3a323374183fea5de461e61e9b47a64e881ceb8deb7e158"
    ):
        raise RuntimeError("Review the changed raw solver")
    s = s[: s.index("bool trial(")]
    s = sub(s, "int sect;", "")
    s = sub(
        s,
        "bool cone(const Box &u, I dK)",
        "bool cone(const Box &u, I dK, const Pars &c)",
    )
    s = section(s, "  static Pars c(", "  f = impose(f,", "")
    s = sub(
        s,
        "if (den.lo() <= 0 || l.lo() <= .75 || G.lo() < .25)",
        "if (den.lo() <= 0 || l.lo() <= .75 || G.lo() < .25 || (2*G-c.K/(G*G*G*sq(l))).lo()<=0)",
    )
    s = sub(
        s,
        "// Here major, lam, rad are the raw g, P, D intervals.",
        """// Sheared inputs for the large-warp (ver=0) and two small-warp charts.
double shear, ref, lo, beta, tilt, upM;
int ver;""",
    )
    s = sub(
        s,
        "u.slope=0.; u.dlambda=1.; u.drad=2*(1-major);",
        """if (ver) {
    I weight = 2*(1-lam);
    u.dlambda = 0;
    u.drad = ver==1 ? weight : I(1.);
    u.slope = (ver==1 ? I(1.) : weight) + shear*u.drad;
    u.slope = u.slope / 512.;
    u.drad = u.drad / 512.;
  } else {
    I gv = major - .5*lam - shear*(rad-ref);
    u.dlambda = 1.;
    u.drad = 1 + 2*(1-gv);
    u.slope = .5 + shear*u.drad;
  }""",
    )
    s = sub(
        s,
        "T one=R.point(1),G=input(major,0),P=input(lam,1),D=input(rad,2);",
        """T one=R.point(1), G, P, D, H=input(rad,2);
  if (ver) {
    G = input(lam,1);
    T M = R.plus(R.plus(input(major,0),G,-tilt),R.plus(H,R.point(ref),-1),-shear);
    T Y = R.plus(H,G,-beta);
    P = ver==1 ? M : Y;
    D = ver==1 ? Y : M;
  } else {
    P = input(lam,1);
    D = R.plus(H,P,-1);
    G = R.plus(R.plus(input(major,0),P,-.5),R.plus(H,R.point(ref),-1),-shear);
  }""",
    )
    return s + Path(__file__).with_suffix(".cpp").read_text()


def check(exe, key):
    n, power = key
    result = run([exe, str(n), str(power)], text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"Failed {key}: {result.stdout} {result.stderr}")
    data = result.stdout.split()
    if (
        data[::2] != "power exponent cells good excluded steps depth".split()
        or len(data) != 14
    ):
        raise RuntimeError(result.stdout)
    p, i, c, u, v, k, d = map(int, data[1::2])
    if (i, p) != key or c != 2 * (u + v) - 1 or c <= 0 or min(u, v, k, d) < 0:
        raise RuntimeError(result.stdout)
    return Counter(cells=c, good=u, excluded=v, steps=k), d


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--tile", nargs=2, type=int, metavar=("EXPONENT", "POWER"))
    opts = parser.parse_args()
    if opts.jobs < 1 or not __debug__:
        parser.error("Use assertions and a positive job count")
    if opts.source:
        print(source())
        return
    groups = [
        [(n, 2) for n in range(-2, 7)],
        [(n, 3) for n in (7, 8)],
        [(n, 5) for n in range(9, 25)],
        [(25, 2)],
        [(26, 2)],
        [(n, -1) for n in range(8, 28)],
        [(n, -2) for n in range(8, 28)],
    ]
    if opts.tile:
        groups = [[tuple(opts.tile)]]
    total = Counter()
    with TemporaryDirectory() as tmp:
        cpp = Path(tmp) / "contact.cpp"
        cpp.write_text(source())
        exe = cpp.with_suffix("")
        compile_cpp(cpp, exe)
        with ThreadPoolExecutor(opts.jobs) as pool:
            for group in groups:
                counts = Counter()
                maxdepth = 0
                for result, depth in pool.map(lambda key: check(exe, key), group):
                    counts.update(result)
                    maxdepth = max(depth, maxdepth)
                total.update(counts)
                print(
                    "PASS",
                    group[0],
                    group[-1],
                    dict(counts),
                    "depth",
                    maxdepth,
                    flush=True,
                )
    print("PASS", sum(map(len, groups)), "tile(s)", dict(total))


if __name__ == "__main__":
    main()
