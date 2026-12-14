"""Reintegrate the signed entrance and common exit in G_END.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import g_vertex
import vertex_flow


LABELS = ("incoming", "volume", "exit")
PARENT_ENTRY = "6198ff10c3965f77e100234a24370fe719aaf625eef0f77d8fd18b2fdf22fdd2"
PARENT_EXIT = "efb1ef7fabb479da061b4d6a1e7e6eb63fe85cd7dcff4c7533b940868ef12a5b"


def source(case):
    s = vertex_flow.source(True) if case == 2 else g_vertex.vertex(False)
    if sha256(s.encode()).hexdigest() != (PARENT_EXIT if case == 2 else PARENT_ENTRY):
        raise ValueError("Changed vertex integration")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if case == 2:
        # Only the third panel of the upper L face survives the state tests.
        sub("vdw=1./16,vdh=2.,vdj=1./512", "vdw=3./8,vdh=2.,vdj=1./64")
        return s

    sub("if(a[2].hi()>1./256", "if(a[2].hi()>1./512")
    if case == 0:
        # Fixed U,K and Delta log g=-1. Verify the entire incoming path.
        sub("double loss=1540.;", "double loss=2.;")
        sub("3079*lam*(1-lam)", "3*lam*(1-lam)")
        sub(
            "  R.grow(mG, gt);",
            """  double remG=gt;
  for(int i=1; i<=N+2; ++i)remG+=g[i].z;
  if((major-I(wide(remG))).lo()<=.94140625)throw Bad{};
  R.grow(mG, gt);""",
        )
        sub("for(;k<215;k++){", "bool path=true; for(;k<215;k++){")
        sub(
            "if(testA(b)){++proved;return true;}",
            """if(testA(b)&&path){++proved;return true;}
      auto st=b.state();
      if(st[0].lo()<=.5 || st[1].lo()<=.970703125 || st[2].lo()<=-.048828125)path=false;""",
        )
        sub("double d=max(der[0].lo(),(-der[0]).lo());", "double d=(-der[0]).lo();")
    elif case == 1:
        # The endpoint tangent with formal c=-1/3, divided by r.
        sub("I((i+.5)/16,1./32)", "I(0x1p-41,0x1p-41)")
        sub("u.slope=-major;", "u.slope=I(.1875,.1875);")
        sub("u.dlambda=3079*lam*(1-lam)*I(.5,.5);", "u.dlambda=I(1.,1.);")
        sub("u.drad=I(0.,loss*rmax);", "u.drad=I(-1.,0x1p-35); (void)rmax;")
        # Disable relative-log-L growth bookkeeping on this solver.
        sub("double loss=1540.;", "double loss=0.;")
        sub("u.weight=std::ldexp(1.,-expon/4);", "u.weight=0.;")
        sub("a[4].hi()>1./2048", "a[4].hi()>1./65536")
        lo = s.index("  double d=max(der[0]")
        hi = s.index("}", lo)
        s = (
            s[:lo]
            + """  double d=(-t[2]).lo();
  return d>0&&der[0].mag()<=d&&der[1].mag()<=d/4&&der[2].mag()<=d/4&&
         t[4].mag()<=d/64;
"""
            + s[hi:]
        )
    else:
        raise ValueError(case)
    return s


def tiles():
    for i in range(16):
        yield (0, 2, 40, 1023, i)
    yield (1, 2, 40, 1023, 0)
    yield (2, 2)


def audit(lines):
    pending = set(tiles())
    totals = [[] for _ in LABELS]
    for row in lines:
        z = tuple(map(int, row.split()))
        key = z[:-5]
        if key not in pending or min(z[-5:]) < 0:
            raise ValueError(row)
        pending.remove(key)
        cells, good, drops, steps, depth = z[-5:]
        if (
            cells != 2 * (good + drops) - 1
            or steps < good + drops
            or depth > (26 if key[0] == 2 else 38)
        ):
            raise ValueError(row)
        totals[key[0]].append(z[-5:])
    if pending:
        raise ValueError(pending)
    for case, rows in enumerate(totals):
        print(
            "PASS",
            LABELS[case],
            len(rows),
            *[sum(a) for a in list(zip(*rows))[:-1]],
            max(r[-1] for r in rows),
        )
        print("Source", case, sha256(source(case).encode()).hexdigest())
    print(
        "Total",
        len(lines),
        "tiles",
        sum(r[-2] for rows in totals for r in rows),
        "trial steps",
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    mode = p.add_mutually_exclusive_group()
    for label in ("audit", "record", "sample", "source"):
        mode.add_argument("--" + label, type=Path)
    opt = p.parse_args()
    keys = list(tiles())
    if opt.audit or opt.sample:
        lines = (opt.audit or opt.sample).read_text().splitlines()
        audit(lines)
        if opt.audit:
            return
        saved = {tuple(map(int, s.split()[:-5])): s for s in lines}
        keys = [keys[7], keys[-2], keys[-1]]
    with TemporaryDirectory(prefix="pc3461-g-end-") as tmp:
        if opt.source:
            opt.source.mkdir()
        bins = []
        for case, label in enumerate(LABELS):
            f = (opt.source or Path(tmp)) / (label + ".cpp")
            f.write_text(source(case))
            bins.append(f.with_suffix(""))
            if not opt.source:
                compile_cpp(f, bins[-1])
        if opt.source:
            return

        def one(key):
            proc = run(
                [bins[key[0]], *map(str, key[1:])], capture_output=True, text=True
            )
            if proc.returncode:
                raise RuntimeError((key, proc.stdout, proc.stderr))
            return vertex_flow.record(key, proc.stdout)

        order = sorted(keys, key=lambda k: -k[0])
        with ThreadPoolExecutor(opt.jobs) as pool:
            answers = dict(zip(order, pool.map(one, order)))
        if opt.sample:
            for key in keys:
                if saved[key] != answers[key]:
                    raise ValueError(key)
                print("PASS sample", answers[key])
            return
        rows = [answers[k] for k in keys]
        audit(rows)
        if opt.record:
            with opt.record.open("x") as f:
                f.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
