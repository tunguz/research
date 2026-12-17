"""Replay both finite-profile tests on the whole angular slab [7/160,K_e]."""

from collections import Counter
from fractions import Fraction as Q

import scale_top
import scale_upper
from effective_shadow import margins, options, pad, replay
from halfline_vertex import section, sub

HASH = {
    "X": "244db402463b2c2857d35f15d86c7ad62a09cf20ed19fa5209a93ea52f33fcff",
    "K": "12a8fedec0dd4fc69f399dcb7f510238b5f3561f5abbb13a182eda1578e526d6",
}
EXPECTED = {
    "X": (5360, 2191498, 109243, 989186, 54615721, 18),
    "K": (5360, 2272562, 139707, 999254, 58535036, 18),
}


def fixed(s):
    s = section(
        s,
        "  u.slope=0.;u.dlambda=1.;",
        "  u.h={major.r",
        """  u.slope=1.;u.dlambda=1.; u.drad=0.;
""",
    )
    s = sub(s, "  I dK = 2*g*(D+2*(1-g)*P);", "  I dK = 0.;")
    s = section(
        s,
        "      if (usable && cone(q, dK, c)) {",
        "    } catch (Bad &) {",
        """      if(usable && G.lo()>.24 && L.lo()>.55 && L.hi()<1.5 && F.lo()<.1){
        for(int l=0;l<4;l++){
          q.slope=l<2?1.:0.;q.dlambda=l>=2?1.:0.;
          if(l%2){q.slope=-q.slope;q.dlambda=-q.dlambda;}
          if(cone(q,dK,c)){proved++;return true;}
        }
      }
""",
    )
    return s


def source(kind):
    # Use all axis jets and the direct angular chart.
    s = pad(scale_top.checked("flow"))
    s = section(
        s,
        "  if((g*g*P).lo()>=7./128",
        "  I floorK=",
        """  if((g*g*P).lo()>.125 || kv.hi()<.04375 || D.lo()>4.){
    excluded++;return true;
  }
""",
    )
    s = section(s, "  if(usable){", "  Pars c(m, 0.);", "")
    s = section(s, " if(cells%4000", " int k=0;", "")
    s = section(
        s,
        "  assert(i>=160",
        "  bool ok=cover",
        """  assert(i>=0&&i<64&&j>=0&&j<88);
  g0=(i+.5)/64;P0=(j+.5)/32; C=surf[0];
  I g(g0,1./128),P(P0,1./64);
""",
    )
    s = sub(
        s,
        "  I D=kv/(2*g*P);",
        """  if((8*g*P-kv).hi()<0 || (g*g*P).lo()>.125){excluded++;return true;}
  I D=kv/(2*g*P);""",
    )
    s = sub(
        s, "auto q=seed(g,P,s,24,.375);", "auto q=seed(g,P,s,28,P.lo()>.75?.125:.375);"
    )
    if kind == "K":
        s = fixed(s)
    s = sub(s, "  assert(argc == 3);", "  assert(argc == 4);")
    s = sub(
        s,
        "  bool ok=cover(g,P,",
        """  int z=atoi(argv[3]);assert(z>=0&&z<=128);
  if(z){g=I((i+((z-1)%8+.5)/8)/64,1./1024);P=I((j+((z-1)/8+.5)/16)/32,1./1024);}
  bool ok=cover(g,P,""",
    )
    s = section(
        s,
        '  printf("power %d',
        "  return !ok;",
        """  printf("%d %d %d %ld %ld %ld %ld %d\\n",i,j,z,cells,proved,excluded,steps,depth);
""",
    )
    # Use the radial bound and wide cone valid at both starting cuts.
    z = pad(scale_upper.source())
    s = section(
        s,
        "  I cm=-U/c.z;",
        "  if (R.lo() < -1.1",
        z[z.index("  if ((R*(1-2*U/") : z.index("  if (R.lo() < -1.1")],
    )
    s = section(
        s,
        "  if (R.hi()<1.20",
        "  if ((U/c.z).lo()<-.299999",
        z[z.index("  if (R.hi()<1.20") : z.index("  if ((U/c.z).lo()<-.299999")],
    )
    s = sub(s, "I(5./131072,5./131072)", "I(5./65536,5./65536)")
    s = sub(s, "s.r>.008*h", "s.r>.016*h")
    return s


def keys():
    for i in range(64):
        for j in range(88):
            if i * i * j > 16384 or (i + 1) * (j + 1) * 8 <= 89:
                continue
            for z in (
                range(1, 129)
                if i in [18, 19, 20, 21, 22] and j in [12, 13, 14, 15, 16]
                else [0]
            ):
                yield i, j, z


def partition():
    low = Q(7, 160)
    m = (1 + Q(81, 1024) ** 2) / 3
    high = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert Q(0.0438893) - Q(10, 65536) < low < high < Q(0.04388929) < Q(0.0438893)
    assert Q(0.04375) <= low and 89 < Q(2048) * low < 90
    assert 1 - low * 729 / 32 == Q(17, 5120)
    assert low / (8 * Q(11, 4)) > Q(1, 1024)
    assert low / 8 > Q(1, 1024)
    # Mark every fine spatial cell once. Omitted cells fail a raw bound.
    hits = Counter()
    for i, j, z in keys():
        assert 0 <= z <= 128
        for a in range(8) if z == 0 else [(z - 1) % 8]:
            for b in range(16) if z == 0 else [(z - 1) // 8]:
                hits[8 * i + a, 16 * j + b] += 1
    for i in range(64):
        for j in range(88):
            excluded = (
                Q(i, 64) ** 2 * Q(j, 32) > Q(1, 8)
                or 8 * Q(i + 1, 64) * Q(j + 1, 32) < low
            )
            for a in range(8):
                for b in range(16):
                    assert hits[8 * i + a, 16 * j + b] == int(not excluded)
    assert len(list(keys())) == 5360
    # With d >= exp(-10^12), n >= 10^(10^12), use log(10)>2.3.
    assert 220 * Q(24, 10) + 10 * 10**12 < 11 * 10**12
    assert Q(23, 10) * 10**12 - 2 * 10**12 >= 3 * 10**11
    from math import factorial

    t = Q(23, 10)
    assert sum(t**i / factorial(i) for i in range(16)) + 2 * t**16 / factorial(16) < 10
    assert 10**6 * (21 * 10**12 + 2100 * 11 * 10**12) < 10**24


if __name__ == "__main__":
    opt = options(__doc__, HASH)
    if not opt.source:
        margins()
        partition()
    for kind in [opt.source] if opt.source else HASH:
        work = sorted(keys(), key=lambda v: (not (16 <= v[0] <= 23), v[2], -v[1]))
        replay(
            opt,
            {kind: source(kind)},
            {kind: HASH[kind]},
            [(kind, *t) for t in work],
            EXPECTED[kind],
        )
