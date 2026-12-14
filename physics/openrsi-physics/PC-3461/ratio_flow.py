"""Replay the double-end ratio and low-volume scalar grids."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import ninth_flow
import eleventh_flow
import ten_band
from middle_flow import compile_cpp

LABELS = (
    "ratio",
    "deep",
    "floor",
    "end",
    "base",
    "short",
    "edge",
    "low",
    "fine",
    "coarse",
    "bottom",
)
SCALAR = (2, 4, 8, 9)
PARENT = {
    4: "b8ace822a2e51efda429881c20f69c76405659ad4885181263ee218bf0b22df4",
    7: "efe58f21ebfc3862bf76c8d66eff85d8953ebba0da555219c1284011ef5a2b72",
    8: "baf3f11a36c8c2d099c28bc298befdad4df5082e185eb1e3aa83ac6c6684027b",
    9: "3c4ab5bd6c85e7dab5443a8653668877e73b7931f576c210c09dc4260874136e",
    "bridge": "28e09dd9b5c292e5fe0a17936b5cc2e7f1e3d8a119901d0c4c0964580e7093cb",
}


def tiles():
    for n, j in product(range(476, 492), range(103, 118)):
        yield 0, 1, j, n
    for n, j in product(range(492, 496), range(103, 116)):
        if (j, n) not in ((112, 494), (112, 495)):
            yield 1, 1, j, n
    for j in range(32):
        yield 2, 1, j
    for n, j in product(range(496, 498), range(105, 113)):
        yield 3, 1, j, n
    for j in range(32):
        yield 4, 1, j
    for n in (494, 495):
        yield 5, 1, 112, n
    for n, j in product(range(498, 500), range(107, 116)):
        yield 6, 1, j, n
    for n, j in product(range(498, 500), range(104, 110)):
        yield 7, 1, j, n
    for j in range(64):
        yield 8, 1, j
    for j in range(4, 22):
        yield 9, 1, j
    for n in range(500, 512):
        yield 10, 1, 106, n
        yield 10, 1, 107, n


def parent(i):
    if i == "bridge":
        s = ten_band.source(i)
    elif i in (8, 9):
        s = ninth_flow.source(i)
    else:
        s = eleventh_flow.source(i)
    if sha256(s.encode()).hexdigest() != PARENT[i]:
        raise ValueError(f"Changed solver {i}")
    return s


def endpoint_source(s):
    """Remove divisions by t and J0 in the chart closed at m=1/2."""
    if (
        sha256(s.encode()).hexdigest()
        != "e9f3b1792ef9728335f740b7aaa514e40c7ad6b746e8949e3be42c19034e9c4c"
    ):
        raise ValueError("Changed low grid")

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    sub("n < 498 || n >= 500", "n < 500 || n >= 512")
    sub("i = 7; i < 161;", "i = 4; i < 161;")
    sub("24, .25, sh", "24, j.X.lo()<.55 ? .25 : .375, sh")
    a = s.index("  I V=-logarithm(t);", s.index("Box start(Input"))
    b = s.index("  u.w =", a)
    s = (
        s[:a]
        + """  I eta=1-2*m, M3=2*m*m*m;
  I invV=I(0.5,.5)/(-logarithm(I(max(t.hi(),.000001))));
  auto bisect=[&](bool lower) {
    double l=0,r=2;
    for(int i=0;i<19;i++){
      double y=(l+r)*.5;
      I q=y;
      I f=(1-eta*q)*(sq(1-m)*S-eta*q*q*q)-M3*q*q*q/S;
      if(lower?f.lo()>0:f.hi()>0) l=y;
      else r=y;
    }
    return lower?l:r;
  };
  double a=bisect(true), b=bisect(false);
  I k((a+b)*.5,(b-a)*.5), hat=eta*k;
  I T0=eta*S*(1-hat)/(eta*S*(1-hat)+M3);
  I chi=(2-T0)/(3+hat*(1-T0)/(1-hat));
  u.slope=X*(chi-.5+logarithm(k/(X*root(S)))*invV)/S-sh.a;
"""
        + s[b:]
    )
    a = s.index("    I m=a.m, X=sh.eval(a)")
    b = s.index("    if (test(a, Pars", a)
    s = (
        s[:a]
        + """    I m=a.m, x0=sh.eval(a), S=a.t;
    I X=x0*root(2*m/(1-m)), t=actual(a), z=3*m-1;
    if (x0.hi()<.25 || x0.lo()>10.0625 || (S-3584*sq(m*m*m)*m*m*m*sq(1-m)*(1-m)).hi()<0 ||
        (4*m*m*m*x0-4*root(S)).lo()>0 || (4*sq(1-m)-11*sq(x0)).lo()>0){
        ++cut;
        return true;
    }
"""
        + s[b:]
    )
    sub("I U=-W-centered(u,c,4);", "I U=3*logRatio(g/c.m)+W;")

    return s


def source(i):
    if i == 10:
        return endpoint_source(source(7))
    if i not in range(len(LABELS)):
        raise ValueError(i)
    s = parent({2: 7, 4: 7, 8: 9, 9: 8}.get(i, 4))

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if i in (8, 9):
        sub("if((96*A*P*D*D).hi()<1.)", "if((112*A*P*D*D).hi()<1.)")
        if i == 8:
            sub("n > 15", "n > 63")
        sub("count > 1000000", "count > 3000000")
        return s

    if i in (2, 4):
        sub(
            "476.)/1024, l=I(472.)/1024",
            "496.)/1024, l=I(492.)/1024" if i == 2 else "498.)/1024, l=I(496.)/1024",
        )
        sub("t.lo()>0.0078125", "t.lo()>0.0015" if i == 2 else "t.lo()>0.00148")
        sub("n > 15", "n > 31")
        sub("I((n+.5)/32,1./64)", "I((n+.5)/64,1./128)")
        return s

    # The inherited Input fields X,t now hold x,S in the ratio chart.
    # Left and right mass boundaries, initial x bins, series order and cut.
    left, right, lo, hi, order = {
        0: (476, 492, 8, 19, "20, .375"),
        1: (492, 496, 8, 19, "24, .5"),
        3: (496, 498, 7, 19, "22, .4375"),
        5: (492, 496, 8, 19, "24, .25"),
        6: (498, 500, 7, 19, "22, .4375"),
        7: (498, 500, 7, 161, "24, .25"),
    }[i]
    sub("n < 462 || n >= 484", f"n < {left} || n >= {right}")
    sub("I v((j-100+.5)/256,1./512);", "I v((j-100+.5)/8,1./16);")
    sub("i = 11; i < 24;", f"i = {lo}; i < {hi};")
    sub(
        "I actual(Input a) { return a.t + tilt * (a.m-mref); }",
        "I actual(Input a){ I m=a.m; return a.t*sq(1-2*m)*(1-m)/(2*m*m*m); }",
    )
    sub(
        "I X = sh.eval(a), t = actual(a), m = a.m, z = 3 * m - 1;",
        "I m=a.m, X=sh.eval(a)*root(2*m/(1-m)), t=actual(a), z=3*m-1;",
    )
    if i == 0:
        volume = "t.hi()<.001953125 || t.lo()>.015625 || (V-11*z).hi()<0"
    elif i in (1, 5):
        volume = "t.hi()<.00149999 || t.lo()>.00390625 || (V-12*z).hi()<0"
    elif i == 7:
        volume = "t.hi()<.00078 || t.lo()>.001471 || (V-13*z).hi()<0"
    else:
        volume = "t.hi()<.001469 || t.lo()>.00390625 || (V-13*z).hi()<0"
    sub(
        "t.hi()<.0078125 || t.lo()>.015625 || (V-10*z).hi()<0",
        volume,
    )
    # The low grid reaches P below 2/9, without imposing a lower bound.
    p_cut = "" if i == 7 else " (9*P).hi()<2 ||"
    sub(
        "if((9*P).hi()<2 ||",
        "if((t-24*sq(8*m*m*m*sq(1-m)*(1-2*m))).hi()<0 || X.hi()<.6875 ||" + p_cut,
    )

    # Enclose the direction in the sheared coordinates at fixed m.
    sub(
        "u.slope=X*(chi+logarithm(k/X)/V)/t-sh.a;",
        "u.slope=X*(chi+logarithm(k/(X*root(2*m/(1-m))))/V)/S-sh.a;",
    )
    sub(
        "    if (k == 1)\n      return y;",
        """    if (k == 2) return y*y;
    if (k == -2) return inv(y*y);
    if (k == -1) return inv(y);
    if (k == 1)
      return y;""",
    )
    # Use the scalar axis expansion and then its full physical state at the cut.
    p = parent("bridge")
    a = s.index("Box start(Input")
    b = s.index("  auto x =", a)
    e = s.index("// Only the homogeneous", b)
    ring = p[p.index("struct Ring {") : p.index("Box start(Input")]
    axis = p[p.index("  T g[36]") : p.index("// Only the homogeneous")]
    s = (
        s[:a]
        + ring
        + s[a:b].replace("H", "hat")
        + """  auto Xp = [&](double k) { return power(u, X, k, 1, sh.a, sh.b); };
  auto Sp = [&](double k){return power(u,S,k,0,1,0);};
  auto M=[&](double k){return power(u,m,k,0,0,1);};
  auto B=[&](double k){return power(u,1-m,k,0,0,-1);};

  Ring R{u};
  T one=R.point(1);
  T G=prod(power(u,1-2*m,1,0,0,-2),prod(Xp(1),Sp(.5)));
  T P=prod(B(2),Xp(-2));
  T D=R.scale(prod(M(3),prod(Xp(1),Sp(-.5))),4);
  double x=cut;
"""
        + axis
        + s[e:]
    )
    a = s.index("Box u = start(j, dir")
    b = s.index("      ok = solve", a)
    s = s[:a] + f"Box u = start(j, dir, {order}, sh);\n" + s[b:]

    # An incoming row of HIGHER_CONE and the R<=0 tests in ENERGY_CONE.
    sub(
        "else if(c.d.hi()<.4999999)",
        """else if(c.d.lo()>.64000001&&c.d.hi()<.67999999){Mx=.119999;Px=.219999;Ex=.484374;Rx=1.099999;K=.84;C=.68;A0=1.32;Ac=.68;Ar=.43;upw=.80;lw=.16;}
    else if(c.d.hi()<.4999999)""",
    )
    row = (
        "M.hi()<=.199999 && R.hi()<=0){K=.93;C=.89;A0=1.50;Ac=.85;Ar=.46;upw=.80;lw=.13;}"
        if i == 0
        else "M.hi()<=.219999 && R.hi()<=0){K=.97;C=.93;A0=1.53;Ac=.91;Ar=.46;upw=.78;lw=.14;}"
    )
    sub("if(M.hi()>Mx)return false;", "if(M.hi()>Mx && M.hi()>.269999)return false;")
    sub(
        "if(P.hi()>Px || E.mag()>Ex || R.hi()>Rx)return false;",
        """if(c.d.lo()>.62000001 && c.d.hi()<.65999999 && M.hi()<=.269999 && R.hi()<=0){K=1.;C=.98;A0=1.61;Ac=.98;Ar=.47;upw=.83;lw=.14;}
    else if(c.d.lo()>.62000001 && c.d.hi()<.67999999 && """
        + row
        + """
    else if(c.d.lo()>.62000001 && c.d.hi()<.70999999 && M.hi()<=.139999 && R.hi()<=0){K=.90;C=.78;A0=1.39;Ac=.78;Ar=.46;upw=.75;lw=.12;}
    else if(M.hi()>Mx || P.hi()>Px || E.mag()>Ex || R.hi()>Rx)return false;""",
    )
    if i in (6, 7):
        # ENDPOINT_CONE row B. The axis variation satisfies the constraint.
        old = "else if(c.d.lo()>.62000001 && c.d.hi()<.70999999"
        sub(
            old,
            """else if(c.d.lo()>.67000001 && c.d.hi()<.70999999 && M.hi()<=.209999 && R.hi()<=.139999){K=.95;C=.90;A0=1.45;Ac=.87;Ar=.46;upw=.77;lw=.16;}
    """
            + old,
        )
    # Subdivision. The shear must cover the old x radius in ratio coordinates.
    sub("++restarts > 400000", "++restarts > 1400000")
    sub("while (a.X.r < X.r + w)", "double old=a.X.r; while(a.X.r<old+w)")
    sub("a.t.r*2,a.m.r*6", "a.t.r*.1,a.m.r*10")
    sub("a.t.r*2==mx", "a.t.r*.1==mx")
    sub("a.t.r*80<mx", "a.t.r*4<mx")
    sub("a.m.r*320<mx", "a.m.r*640<mx")
    return s


def record(key, output):
    i, *args = key
    return (
        str(i)
        + " "
        + eleventh_flow.record((7 if i in SCALAR else 4, *args), output).split(" ", 1)[
            1
        ]
    )


def audit(lines, parts=range(len(LABELS))):
    expected = {k for k in tiles() if k[0] in parts}
    total = {i: Counter() for i in parts}
    depths = {i: 0 for i in parts}
    for row in lines:
        data = tuple(map(int, row.split()))
        key = data[:-7]
        if key not in expected or min(data[-7:]) < 0:
            raise ValueError(row)
        expected.remove(key)
        i = key[0]
        cells, germs, steps, good, drops, cuts, depth = data[-7:]
        roots = 1 if i in SCALAR else {3: 12, 6: 12, 7: 154, 10: 157}.get(i, 11)
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or not good + drops <= germs <= cells - cuts
            or i in SCALAR
            and good != 0
            or i not in SCALAR
            and cells != germs + cuts
            or depth > (57 if i in SCALAR else 61)
        ):
            raise ValueError(row)
        depths[i] = max(depths[i], depth)
        total[i].update(
            tiles=1,
            cells=cells,
            attempts=germs,
            steps=steps,
            transverse=good,
            excluded=drops,
            cuts=cuts,
        )
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for i, counts in total.items():
        print("PASS", LABELS[i], dict(counts), "depth", depths[i])
    print("Total", dict(sum(total.values(), Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--part", choices=LABELS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    mode.add_argument(
        "--sample",
        type=Path,
        help="Audit a full record and reintegrate one tile per selected solver",
    )
    args = p.parse_args()
    parts = [LABELS.index(args.part)] if args.part else range(len(LABELS))
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    if args.sample:
        rows = args.sample.read_text().splitlines()
        audit(rows)
        saved = {tuple(map(int, row.split()[:-7])): row for row in rows}
    with TemporaryDirectory(prefix="pc3461-ratio-") as d:
        root = Path(d)
        if args.source:
            args.source.mkdir()
        for i in parts:
            src = (args.source or root) / (LABELS[i] + ".cpp")
            src.write_text(source(i))
            if not args.source:
                compile_cpp(src, root / LABELS[i])
        if args.source:
            return

        def check(key):
            binary = root / LABELS[key[0]]
            proc = run([binary, *map(str, key[1:])], text=True, stdout=-1)
            if proc.returncode:
                raise RuntimeError(f"Failed {key}\n{proc.stdout}")
            return record(key, proc.stdout)

        keys = [key for key in tiles() if key[0] in parts]
        if args.sample:
            # Avoid empty tiles and keep this quick check much cheaper than a full run.
            keys = [
                min(
                    (k for k in keys if k[0] == i),
                    key=lambda k: abs(int(saved[k].split()[-5]) - 510000),
                )
                for i in parts
            ]

        # Start the costly scalar and near-double-end rows early.
        order = sorted(
            keys, key=lambda k: k[0] not in SCALAR and k[2] not in (107, 108)
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            outputs = dict(zip(order, pool.map(check, order)))
        if args.sample:
            for key in keys:
                if outputs[key] != saved[key]:
                    raise ValueError(f"Changed counts on {key}")
                print("PASS sample", LABELS[key[0]], outputs[key])
            return
        lines = [outputs[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
