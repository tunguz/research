"""Verify the strengthened pressure cover in core_pressure.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import interior_geometry as prior
import interior_warp
from contact_middle import check
from halfline_vertex import compile_cpp, sub, section


def source():
    s = prior.source()
    warp = interior_warp.improved()
    s = section(
        s,
        "bool cone(",
        "bool trial(",
        warp[warp.index("bool cone(") : warp.index("bool trial(")],
    )
    s = sub(
        s,
        "Y.lo()>4 || (g+Y).hi()<.0078125 || g.lo()>.5",
        "Y.lo()>1.625 || (g+Y).hi()<.0078125 || g.hi()<1./512 || Y.hi()<1./512",
    )
    s = section(
        s,
        "  I kv =",
        "  I dK =",
        """  I kv=2*g*P*D;
  if(kv.lo()>.04388929 || kv.hi()<27./1048576 || (g*g*P).lo()>=7./128 || ((6*g-4)*P*g + sq(P) + 2*g*D).hi()<0){
    excluded++;return true;
  }
  kv=impose(kv,I(.5,.5)*.0438893);
  bool usable=kv.hi()<.04388932;
  I m=usable?mBound(kv):I(.5);
  if(usable){
   int j=max(0,(int)(256*m.lo()));
   int n=j<88?32:j==88?26:j==89?24:j==90?22:j==91?20:j<=93?18:j<=95?16:14;
   I upper=I(m.hi());
   if(((g*g*P)-2*upper*upper*upper*(1-upper)*n/32).lo()>0){excluded++;return true;}
  }
  Pars c(m, 0.);
  I u=m.hi(), cap=2*u*u*u*(1-u);
""",
    )
    s = sub(s, "(8 * G * G * G * L).lo() > 1", "(G * G * G * L-cap).lo() > 0")
    s = sub(
        s,
        "  } catch (Bad &) {\n  }\n  if (lev",
        "  } catch (Bad &) {\n  } catch(Drop&){excluded++;return true;}\n  if (lev",
    )
    s = sub(
        s,
        "++cells;",
        r"""++cells;
  if(cells%20000==0){printf("log %d %.7g %.7g %.7g %ld %ld\n",lev,s.x,P.x,H.x,cells,steps);fflush(stdout);}""",
    )
    s = sub(s, "upM=2.75;", "upM=1.5;")
    s = sub(s, "min(8*r,.25)", "min(8*r,.1875)")
    s = sub(s, "I(2.5,3)", "I(1.75,1.75)")
    s = sub(s, "steps >18000000", "steps >22000000")
    if (
        sha256(s.encode()).hexdigest()
        != "70930397516e8b4037b467ba0f68c778c3e519aff007b92c0cda9e5bcd3a0a88"
    ):
        raise RuntimeError("Review pressure solver")
    return s


def margins():
    assert Q(1, 2) * Q(3, 8) ** 2 > Q(7, 128)
    assert Q(109, 256) / 128 > Q(1, 512)
    assert Q(4 * 256, 109) < 16
    assert Q(13, 8) + Q(109, 256) * Q(3, 8) < 2
    assert Q(3, 2) + Q(3, 8) * Q(15, 4) + Q(1, 2) < Q(7, 2)
    assert Q(1, 2) - Q(1, 2) >= 0
    interior_warp.margins()
    beta = Q(109, 256)

    def curvature(p, g, h):
        return 2 * (1 - g) * (p - g) - h + beta * g

    assert beta - 2 + Q(4, 3) < 0
    assert Q(5, 4) - Q(9, 32) < 1
    assert curvature(Q(5, 8), Q(1, 32), Q(13, 64)) < 1
    assert curvature(Q(3, 4), Q(1, 8), Q(13, 64)) < 1
    assert Q(5, 8) + 4 * (Q(13, 64) - Q(1, 4)) == Q(7, 16)
    assert Q(3, 4) + Q(3, 2) * Q(1, 8) == Q(15, 16)
    assert Q(2.32421875) - Q(1.17578125) == Q(147, 128)
    assert Q(2.32421875) + Q(1.17578125) == Q(7, 2)


# Supplementary (P,g,H) or (P,g,D) boxes. Integers in units of 1/128.
CORNER = {
    "cap": (3, 6, 96, 48, 0, 26),
    "smallD": (4, 16, 96, 48, 0, 16),
    "curve": (6, 0, 80, 4, 26, 36),
}


def supplemental(s, name):
    n, p0, p1, g1, h0, h1 = CORNER[name]
    b = "0" if name.endswith("D") else "109./256"

    def literal(a):
        if not a:
            return "0"
        assert 0 < a < 256
        return str(a / 256)[1:]

    def box(l, h):
        return f"I({literal(l+h)},{literal(h-l)})"

    s = sub(s, "if(kv.lo()>", "if((P+D).hi()<.25 || kv.lo()>")
    return section(
        s,
        "  double r=ldexp",
        '  printf("power',
        f"""  assert(n=={n} && power==0);
  shear=0; tilt=0; peak=0; ref=0;
  beta={b};
  lo={literal(2*p0)}; upM={literal(2*p1)};
  bool ok=cover({box(p0,p1)},{box(0,g1)},{box(h0,h1)});
""",
    )


def variants():
    top = source()
    edges = sub(top, "upM=1.5;", "upM=1.;")
    mid = sub(edges, "tilt=3.75;", "tilt=1.625;")
    mid = sub(mid, "if (shear<0.) shear=0.;", "shear=3.75;peak=.37;")
    mid = sub(mid, "v > 1.125 ? .125", "v > 1.50 ? .125")
    mid = sub(mid, "steps >22000000", "steps >36000000")
    mid = sub(mid, "cells > 500000", "cells > 880000")
    low = sub(mid, "upM=1.;", "upM=.75;")
    low = sub(low, "steps >36000000", "steps >48000000")
    sources = dict(top=top, edges=edges, mid=mid, low=low)
    for name in CORNER:
        sources[name] = supplemental(mid, name)
    h = sub(sources["cap"], "(P+D).hi()<.25", "(2*(1-g)*(P-g)-D).hi()<1")
    h = sub(h, "n==3 && power==0", "n==7 && power==0")
    h = sub(
        h, "shear=0; tilt=0; peak=0; ref=0;", "shear=4; tilt=1.5; peak=.83; ref=.25;"
    )
    h = sub(h, "lo=.046875; upM=.75;", "lo=.625; upM=.75;")
    sources["highS"] = sub(
        h,
        "I(.3984375,.3515625),I(.1875,.1875),I(.1015625,.1015625)",
        "I(.6875,.25),I(.0625,.0625),I(.2265625,.0234375)",
    )
    x = sub(
        mid,
        "bool ok=cover(I(1.75,1.75),I(t,t),I(3*r,r));",
        "assert(n==3 && power==12);\n  bool ok=cover(I(2.32421875,1.17578125),I(t,t),I(3*r,r));",
    )
    sources["suffix"] = x
    for name, digest in (
        ("suffix", "e5d1aded543d3148f3efabf29e57ee3b31520e2c9d6e1bd57640bb1f4eca7894"),
        ("highS", "85594c64ca7fbe89bbb6e9bedee05246ddedef00997f11bbdcf09cc8d9d34c7a"),
        ("cap", "048d09c818cb83dfda9d6a24ae13a50521208a83e1a61addedba3e90dbafc687"),
        ("smallD", "a76c1ca9f2a61b44fa3abca316f85c4c55a0d24a5bc3901161ef9899c79fa079"),
        ("curve", "5a1f089220ff978f79cdb2b787dbbbd094c8472d6f317ecf3dac5dc521264913"),
        ("edges", "6b4ae1ffbeb790c20cd593aad4ce8ae24b4f217ba49fa905add75a5488dc4607"),
        ("mid", "8dac75c3ae5121cd99fd6e1b6be228c9afd2dde81799a06bdb5dcfca5ecc9e62"),
        ("low", "46d6679b9753092b4f9aa384b8a2bb3ef2f3096c8135e0ad16cd7e875efab24c"),
    ):
        if sha256(sources[name].encode()).hexdigest() != digest:
            raise RuntimeError("Review " + name + " solver")
    return sources


def prefix(folder, source):
    """Certify the finished lower subtrees of the pressure shell n=3."""
    from subprocess import Popen, PIPE

    # Follow s in [35/32, 147/128] down to the first g split.
    h = Q(3, 16)
    peak = Q(1.11)
    a, b = Q(0), Q(7, 2)
    for direction in (-1, 1, -1, 1, -1, -1):
        r = (b - a) / 2
        u = (a + b) / 2
        cut = min(4 * h, max(h / 4, abs(u - peak) / 2))
        assert r > cut + Q(1, 10000)
        if direction < 0:
            b = u
        else:
            a = u
    assert (a, b) == (Q(35, 32), Q(147, 128)) and (b - a) / 2 < h / 4
    src = folder / "prefix.cpp"
    exe = src.with_suffix("")
    src.write_text(source)
    compile_cpp(src, exe)
    with Popen([exe, "3", "12"], text=True, stdout=PIPE) as worker:
        for line in worker.stdout:
            f = line.split()
            if len(f) != 7 or f[0] != "log":
                raise RuntimeError(line)
            _, level, s, g, H, c, k = f
            if int(c) == 580000:
                # Both printed centers are strictly in the intended child.
                e = Q(1, 100000)
                assert Q(s) > b + e and Q(g) < Q(3, 16) - e
                print("PASS mid prefix", line.strip(), flush=True)
                worker.terminate()
                return
    raise RuntimeError("Missing prefix trace")


def groups():
    return {
        "top": [(n, 16) for n in range(3, 10)],
        "edges": [(n, 8) for n in (1, 4, 5, 6, 7, 8, 9)],
        "mid": [(2, 12)],
        "suffix": [(3, 12)],
        "low": [(2, 10)],
        "highS": [(7, 0)],
        **{name: [(params[0], 0)] for name, params in CORNER.items()},
    }


def main():
    tasks = groups()
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--source", choices=tasks)
    p.add_argument("--part", choices=tasks)
    options = p.parse_args()
    if not __debug__ or options.jobs < 1:
        p.error("Use positive jobs and enable assertions")
    margins()
    codes = variants()
    if options.source:
        print(codes[options.source], end="")
        return
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(options.jobs) as pool:
        if options.part in (None, "mid"):
            prefix(Path(tmp), codes["mid"])
        total = Counter()
        depth = 0
        work = []
        for group, tiles in tasks.items():
            if options.part and options.part != group:
                continue
            exe = Path(tmp) / group
            src = exe.with_suffix(".cpp")
            src.write_text(codes[group])
            compile_cpp(src, exe)
            work.extend((exe, tile) for tile in tiles)
        for (exe, key), (r, h) in zip(work, pool.map(lambda item: check(*item), work)):
            print("PASS", exe.name, key, dict(r), "depth", h, flush=True)
            total += r
            depth = max(depth, h)
        print("PASS complete roots", len(work), dict(total), "max depth", depth)


if __name__ == "__main__":
    main()
