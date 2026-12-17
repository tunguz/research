"""Conical exclusions for the projected curvature test of bend_normal.md."""

from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction as Q
from collections import Counter
from subprocess import run
from tempfile import TemporaryDirectory
from hashlib import sha256
import core_graph
from halfline_vertex import compile_cpp, section, sub


def source(quick=False):
    s = core_graph.source()
    assert (
        sha256(s.encode()).hexdigest()
        == "c82e30283b6fbf3e624a8a82119bfcb7abf0a057a16a790b98f2669303e46bce"
    )
    # The center Taylor polynomial is independent of the input direction.
    # Propagate the componentwise maximum derivative weights only once.
    s = section(
        s,
        "  u.slope=0.;u.dlambda=1.;",
        "  for(int i=0;i<6;i++){",
        """  u.h={major.r,lam.r,rad.r};
  for(int j=0;j<4;j++)
   for(int i=0;i<3;i++)u.w[i]=max(u.w[i],dirs[j][i].mag());
""",
    )
    s = sub(s, "Box seed(I major", "I dirs[4][4];\nBox seed(I major")
    s = section(
        s,
        "  if (D.hi()<1./512",
        "  D=impose(D,I(.5,.5));",
        """  I S=2*(1-g)*(P-g)-D;
  if(g.hi()<.0312 || g.lo()>.3335 || P.hi()<.248 || P.lo()>.5 ||
     (P-g).hi()<.029 || D.hi()<.134 || D.lo()>.5 || S.hi()<-.205 || S.lo()>.268 ||
     (g+D).hi()<.365 || (g+D).lo()>.532 || (g+P+D).hi()<.746 ||
     (g*g*P).lo()>=7./128){excluded++;return true;}
""",
    )
    s = sub(s, "  if(kv.lo()>.04388929", "  if(kv.hi()<1./140 || kv.lo()>.04388929")
    s = section(s, "  if(usable){\n   int j=max", "  Pars c(m, 0.);", "")
    s = section(
        s,
        "  I dK = 2*g*(D+2*(1-g)*P);",
        "  auto q=seed(g,P,s,28",
        """  I w=2*(1-g);
  for(int j=0;j<4;j++){
    I dg=(j&1?1.:-1.)*(37./128)*g;
    double a=(j&2?1.:-1.)*(17./64);
    I dp=1-w*a, dd=w+a;
    dirs[j][0]=dg;dirs[j][1]=dp;dirs[j][2]=dd-fg*dg-fp*dp;
    dirs[j][3]=2*(dg*P*D+g*(dp*D+P*dd));
  }
  int mask=0;
""",
    )
    s = section(
        s,
        "      if (usable && cone(q, dK, c)) {",
        "    } catch (Bad &) {",
        """      for(int j=0;j<4;j++)if(usable && !(mask&(1<<j))){
        q.slope=dirs[j][0]; q.dlambda=dirs[j][1]; q.drad=dirs[j][2];
        if(dirs[j][3].lo()>0 && cone(q,dirs[j][3],c))mask|=1<<j;
      }
      if(mask==15){ proved++; return true; }
""",
    )
    s = section(
        s,
        "  constexpr double q=",
        '  printf("%d %d %d %ld',
        """  assert(mode>=0 && mode<=16);
  if(mode)g=I((i+(mode-.5)/16)/32.,1./1024);
  bool ok=cover(g,P,I(3./16384,13./16384));
""",
    )
    s = sub(s, "cells>400000", "cells>180000")
    s = section(
        s, " I &a=s.r>", "?s:g.r>=P.r", " I &a=s.r>min(.15*h,max(.02*h,.12*abs(s.x)))"
    )
    s = sub(s, "kv.hi()<1./140", "kv.hi()<1./140 || (g.lo()>1./16 && kv.lo()>7./512)")
    if quick:
        s = section(
            s,
            "  assert(mode>=0 && mode<=16);",
            "  bool ok=cover(g,P",
            "  assert(mode==0);\n",
        )
        s = sub(s, "cells>180000", "cells>30000")
        s = sub(s, "(g.lo()>1./16 && kv.lo()>7./512)", "kv.lo()>1./128")
    else:
        # On the common seam g=1/16 take the low-warp tile i=1.
        s = sub(s, "g.lo()>1./16 && kv.lo()", "g0>1./16 && kv.lo()")
        # HIGHER_CONE also allows negative radial velocity.
        s = sub(
            s,
            "r.hi() < 0 && c.d.lo()<=.65",
            "r.hi() < 0 && c.d.lo()<=(mode>=11?.62:.65)",
        )
    expected = (
        "a3de87c7a26aceca1c2ae0f0d8ef7e884d7126fa9dabec23ee7c6c4b0a44ab07"
        if quick
        else "e60c344fd4a3771968d42ff9d986b7c0e59e747b6e4a8ca1f56f457b90024a6b"
    )
    assert sha256(s.encode()).hexdigest() == expected
    return s


def algebra():
    assert 15 * Q(37, 64) ** 2 > 5 and 15 * Q(17, 64) ** 2 > 1
    assert 1 - Q(1, 4) ** 2 < Q(31, 32) ** 2
    assert Q(3 - 13, 16384) == -Q(5, 8192)
    assert Q(3 + 13, 16384) == Q(1, 1024)
    assert Q(17, 64) * 2 < 1
    assert Q(37, 128) < 2 * (1 - 2 * Q(17, 64))
    m = (1 + Q(81, 1024) ** 2) / 3
    assert m > Q(".3335")
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) < Q(".04388929")
    assert Q(1, 140) < Q(15, 2048) < Q(1, 128) < Q(7, 512)


def keys(quick=False):
    full = []
    for i in range(11):
        for j in range(3, 8):
            split = not quick and i == 1 and j in (4, 5)
            for mode in range(1, 17) if split else [0]:
                full.append((i, j, mode))
    assert len(set(full)) == len(full) == (55 if quick else 85)
    return sorted(full, key=lambda r: (r[2], r[0], r[1]))


def check(exe, key):
    res = run([exe, *map(str, key)], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    i, j, mode, cells, positive, excluded, steps, depth = map(int, res.stdout.split())
    if (i, j, mode) != key or cells != 2 * (positive + excluded) - 1:
        raise RuntimeError((key, res.stdout))
    return (
        Counter(cells=cells, positive=positive, excluded=excluded, steps=steps),
        depth,
    )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--quick", action="store_true", help="Cover only K <= 1/128")
    p.add_argument("--source", action="store_true")
    p.add_argument("--algebra", action="store_true")
    opt = p.parse_args()
    if not __debug__ or opt.jobs < 1:
        p.error("Enable assertions and use a positive job count")
    algebra()
    code = source(opt.quick)
    if opt.source:
        print(code, end="")
        return
    group = keys(opt.quick)
    if opt.algebra:
        print("PASS angle inequality and solver hash for", len(group), "boxes")
        return
    with TemporaryDirectory() as root:
        path = Path(root) / "finite_angle.cpp"
        exe = path.with_suffix("")
        path.write_text(code)
        compile_cpp(path, exe)
        core_graph.replay(exe, group, opt.jobs, check)


if __name__ == "__main__":
    main()
