"""Replay the interval proofs below g = 1/3 in below_warp.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import interior_warp as warp
from halfline_vertex import compile_cpp, section, sub


def source(capped):
    # The same six-term shear, but on a different set of tiles.
    s = section(
        warp.improved(),
        "constexpr double surf",
        "};\nconst double *C;",
        "constexpr double surf[320][6]={\n"
        + Path(__file__).with_suffix(".inc").read_text(),
    )
    s = sub(s, "i>=0&&i<11&&j>=0&&j<16", "i>=10&&i<20&&j>=0&&j<32")
    s = sub(s, "16*i+j", "32*(i-10)+j")
    s = sub(
        s,
        "D.hi()<=0 || D.lo()>4 || (P+D).hi()<.25 || g.hi()<.333333333333333",
        "D.hi()<1./512 || D.lo()>1.625 || P.hi()<1./512 || (P+D).hi()<.25 || (3*g).lo()>1",
    )
    s = sub(s, "D=impose(D,I(2.,2.));", "D=impose(D,I(.8125,.8125));")
    s = sub(s, "I(1.5,2.5)", "I(.5,1.5)")
    s = sub(s, "cells>50000", "cells>75000")
    s = sub(s, "v > 1.125 ?", "v > 1.45  ?")
    s = sub(s, "k < 340", "k < 480")
    s = sub(
        s,
        "if(kv.lo()>.04388929",
        "if((I(32)/729-square(P-I(4)/9)*(P+I(2)/9)-6*square(g-I(1)/3)*square(P)-kv).lo()>0 || kv.lo()>.04388929",
    )
    s = sub(
        s,
        "++cells;",
        r"""++cells;
 if(cells%8000==0){printf("trace %d %d %ld g=%.7g+%.3g p=%.7g+%.3g s=%.7g+%.3g k=%ld\n",int((g0-.5)*-64),int(P0*32),cells,g.x,g.r,P.x,P.r,s.x,s.r,steps);fflush(stdout);}""",
    )
    if capped:
        s = sub(s, "bool trial(I g", "double kcap;\nbool trial(I g")
        s = sub(
            s,
            "D=impose(D,I(.8125,.8125));",
            """D=impose(D,I(.8125,.8125));
  if(P.lo()>0){
    D=impose(D,I(.5,.5)*(I(kcap)/(2*g*P)));
  }""",
        )
        s = sub(s, "kv.lo()>.04388929", "kv.lo()>kcap")
        s = sub(s, "kv=impose(kv,I(.5,.5)*.0438893);", "kv=impose(kv,I(.5,.5)*kcap);")
        s = sub(s, "assert(argc == 3)", "assert(argc == 4)")
        s = sub(
            s,
            "int i=atoi(argv[1])",
            "kcap=atoi(argv[3])/16384.;assert(kcap>0 && kcap<=720./16384);kcap=min(kcap,.0438893);int i=atoi(argv[1])",
        )
        s = sub(
            s,
            "s.r>min(5*h,max(.045*h,.10*abs(s.x)))",
            "s.r>min(5*h,max(.03*h,.125*abs(s.x)))",
        )
        s = sub(s, "cells>75000", "cells>100000")
        s = s.replace("P.r*.72", "P.r*1.4")
    signatures = (
        "73fbbe29a0b0a1414114b1619b249b6a2aa291ee83f121355fee93c1823b5ac4",
        "69d41f88cc293c8819e984cc81dab19ab98815fe9c626baa70ea53cfcfb4ac39",
    )
    if sha256(s.encode()).hexdigest() != signatures[capped]:
        raise RuntimeError("Review changes to the proof source")
    return s


def angle_source():
    # A direct angular chart in the three remaining pressure slots.
    s = warp.angular("slices")
    s = sub(
        s,
        "g.hi()<.333333333333333 || (g*g*P).lo()>=7./128 || (2*(1-g)*(P-g)-D).lo()>=0",
        "(3*g).lo()>1 || (g*g*P).lo()>=7./128 || kv.hi()<675./16384",
    )
    s = section(
        s,
        "  I g(g0,1./128),P(P0,1./64)",
        '  printf("power %d',
        """  int b=atoi(argv[3]); assert(b>=8&&b<=19);
  double r=std::ldexp(1.,-b);
  I g((std::floor((1./3)/r))*r,r),P(P0,1./64);
  bool ok=cover(g,P,I(1./512,1./512));
""",
    )
    s = sub(s, "cells>120000", "cells>95000")
    s = sub(
        s,
        "s.r>min(.06*h,max(.002*h,.02*abs(s.x)))",
        "s.r>min(.08*h,max(.001*h,.055*abs(s.x)))",
    )
    if sha256(s.encode()).hexdigest() != (
        "3cd4a522641b7c74d424674cd01a981c49e77826f856f08aadbcd90e84a5b5fa"
    ):
        raise RuntimeError("Review changes to the angular proof source")
    return s


def check(exe, key):
    result = run([exe, *map(str, key)], capture_output=True, text=True)
    lines = result.stdout.splitlines()
    if (
        result.returncode
        or not lines
        or not all(ln.startswith("trace ") for ln in lines[:-1])
    ):
        raise RuntimeError((key, result.stdout, result.stderr))
    return warp.parse(lines[-1], key[:2])


def tiles():
    warp.margins()
    m = Q(3, 8)
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) == Q(675, 16384)
    assert Q(720, 16384) > Q(0.0438893)
    assert Q(0.0438893) - Q(1, 256) < Q(675, 16384)
    m = Q(25, 64)
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) < Q(5, 128)
    assert Q(32, 729) / (2 * Q(1, 4) * Q(5, 16)) < Q(9, 32)
    for h, j in [(88, 32), (90, 26), (96, 22), (100, 14)]:
        assert Q(1, 2) * (1 - Q(h, 256)) * (1 - Q(h, 128)) * 32 / j >= Q(105, 1024)
    for j in range(12, 15):
        b = 15 if j == 13 else 12
        h = Q(1, 2**b)
        a = (2**b // 3) * h
        assert int((1.0 / 3) / float(h)) == 2**b // 3
        assert a - h <= Q(10921, 32768) < Q(1, 3) <= a + h
        yield 10, j, b
    for i in range(10, 17):
        gmin = Q(31 - i, 64)
        # Include exactly those left endpoints with gmin^2 P < 7/128.
        for j in range(32):
            if gmin**2 * Q(j, 32) >= Q(7, 128):
                break
            if i == 10 and (j < 12 or j >= 15):
                yield i, j
            elif i <= 13:
                yield i, j, (720 if j < 10 or (i == 11 and j < 12) else 675)
            elif i <= 15:
                yield i, j, (720 if j < 10 else 640)
            else:
                yield i, j, (720 if j < 5 else 512)
        assert gmin**2 >= Q(7, 128)


def kind(k):
    if len(k) == 2:
        return "regular"
    return "angle" if k[2] < 20 else "capped"


def code(name):
    return angle_source() if name == "angle" else source(name == "capped")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=2, type=int)
    parser.add_argument("--source", choices=["regular", "capped", "angle"])
    parser.add_argument("--row", type=int, choices=range(10, 17))
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Enable assertions and use a positive worker count")
    if args.source:
        print(code(args.source), end="")
        return
    keys = [k for k in tiles() if args.row is None or k[0] == args.row]
    if args.sample:
        keys = [
            k
            for k in keys
            if k[:2]
            in {
                (10, 14),
                (10, 16),
                (11, 14),
                (12, 12),
                (13, 13),
                (14, 12),
                (15, 10),
                (16, 10),
            }
        ]
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        exe = {}
        for name in sorted({kind(k) for k in keys}):
            p = Path(tmp) / f"cover{name}.cpp"
            p.write_text(code(name))
            exe[name] = p.with_suffix("")
            compile_cpp(p, exe[name])
        total = Counter()
        depth = 0
        for key, (cnt, d) in zip(
            keys, pool.map(lambda k: check(exe[kind(k)], k), keys)
        ):
            print(*key, dict(cnt), d, flush=True)
            total.update(cnt)
            depth = max(depth, d)
        assert total["nodes"] + len(keys) == 2 * (total["good"] + total["excluded"])
        print("tiles", len(keys), dict(total), "depth", depth)


if __name__ == "__main__":
    main()
