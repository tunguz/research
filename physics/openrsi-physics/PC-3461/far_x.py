"""Interval replay for FAR_X.md on the large-X side with S at least two."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from typing import NamedTuple

from middle_flow import compile_cpp
from thirteen_x import children
import thirteen_x
from large_x import exp_bounds
from ten_x import audit


class Band(NamedTuple):
    n: int
    lower: int
    upper: int
    lo: str
    hi: str
    kmax: str
    bmin: str
    bmax: str
    dmax: int
    pmin: str
    tg: str
    pg: str
    first: int
    count: int


BANDS = {
    "upper": Band(
        500,
        2048,
        768,
        ".00048828125",
        ".001303",
        ".00572",
        ".000058",
        ".000163",
        50,
        ".00023",
        ".0003",
        ".00015",
        1,
        1031,
    ),
    "middle": Band(
        506,
        8192,
        2048,
        ".0001220703125",
        ".00048828125",
        ".00290",
        ".0000149",
        ".0000611",
        98,
        ".000058",
        ".00008",
        ".00003",
        0,
        1074,
    ),
    "lower": Band(
        509,
        65536,
        8192,
        ".0000152587890625",
        ".0001220703125",
        ".00146",
        ".00000188",
        ".0000153",
        256,
        ".000007",
        ".000005",
        ".000005",
        0,
        1076,
    ),
}


def margins_for(b):
    eps = Q(1, 2**50)
    m = Q(b.n, 1024)
    A = 2 * m**3 * (1 - m)
    K = 4 * A * (1 - m) * (1 - 2 * m)
    td = (1 - 2 * m) ** 2 * (1 - m) / (2 * m**3)
    t0, t1 = Q(1, b.lower), Q(1, b.upper)
    assert b.n == 500 or 2 * td > t1
    assert Q(str(b.n / 1024)) == m
    assert t0 > Q(81, 2**32) > Q(1, 2**48)
    assert Q(float.fromhex(b.lo) if b.lo.startswith("0x") else b.lo) == t0
    if b.upper == 768:
        assert t1 + eps < Q(b.hi)
    else:
        assert Q(float.fromhex(b.hi) if b.hi.startswith("0x") else b.hi) == t1
    assert K + eps < Q(b.kmax)
    assert Q(b.bmin) + eps < A * t0 < t1 / 8 < Q(b.bmax) - eps
    assert Q(1, 4) <= t0 * b.dmax**2
    assert 4 * Q(b.bmin) > Q(b.pmin) + eps > Q(b.pg) + eps
    assert t0 > Q(b.tg) + eps
    assert Q(b.bmin) / Q(".223") > Q(b.first, 64) ** 2
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") - eps
    assert Q(1, 3) - Q(5, 16) == Q(1, 48)
    assert exp_bounds(Q(11, 4))[1] ** 4 < 65536
    assert 4 * Q(2, 3) < 10  # 4 log(5/3) < 8/3


def source_for(b, k):
    s = thirteen_x.source(True, k)
    digests = [
        "3e2ecb4e9a611b7071dd3f39587c8eb115b73b62fbf71406ca6a6d6cff5c08da",
        "a41d9c2058da90b0e40ce54a672e84b8f9e98d750554d91aa1dd6a0ff4a3f637",
        "19007d48e55957a76212814e341fadeb9826531d01e1eb5039ab540f3e6bd160",
        "0ca8e105ac6c9e4da1fb5bb036adc694d20068097f4fea8140dba0e58963fe0d",
    ]
    if sha256(s.encode()).hexdigest() != digests[k]:
        raise ValueError("Parent solver changed")

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.0006 || P.lo()>.223 || K.lo()>.0162 || (D-52*G).lo()>0",
        f"P.hi()<{b.pmin} || P.lo()>.223 || K.lo()>{b.kmax} || (D-{b.dmax}*G).lo()>0",
    )
    sub(
        "(G*G*P).lo()>.00049 || (G*G*P).hi()<.000158",
        f"(G*G*P).lo()>{b.bmax} || (G*G*P).hi()<{b.bmin}",
    )
    sub("double l=.46484375,r=.5;", f"double l={str(b.n / 1024)[1:]},r=.5;")
    sub(
        "t.lo()>.00390625 || t.hi()<.00146",
        f"t.lo()>{b.hi} || t.hi()<{b.lo} || (P*D*D-2*A*A).lo()>0",
    )
    budget = [2200, 6500, 24000, 120000] if b.first else [1800, 5200, 18000, 120000]
    sub(
        "++restarts > " + str([5000, 7500, 30000, 150000][k]),
        "++restarts > " + str(budget[k]),
    )
    sub("t.lo() > .0005 && P.lo() > .0003", f"t.lo() > {b.tg} && P.lo() > {b.pg}")
    sub("(V-11*z).hi()<0", "(V-14*z).hi()<0")
    if not b.first:
        sub("|| i<" + str(2**k) + " || i>=", "|| i<0 || i>=")
        sub(
            "    I &v = prefer == 0",
            """    if(!sh.a && !sh.b){
      if(G.lo()<=0)prefer=1;
      else if(P.lo()<=0 || (t.lo()<=@T@ && a.G.r*G.x>P.x*G.r*2) )
        prefer=0;
    }
    I &v = prefer == 0""".replace("@T@", b.tg),
        )
        sub("start(j, t, 18, .125, sh)", "start(j, t, 24, .375, sh)")
    return s


def basic_jobs(b):
    lo, hi, k = map(Q, (b.bmin, b.bmax, b.kmax))
    prod = 32 * 64**2
    return {
        (n, i, j)
        for n in range(8)
        for i in range(b.first, 32)
        for j in range(32)
        if (n + 1) * (i + 1) ** 2 * lo.denominator >= lo.numerator * prod
        and n * i**2 * hi.denominator <= hi.numerator * prod
        and 2 * n * i * j * k.denominator <= k.numerator * 32 * 64 * 8
        and j * 64 <= b.dmax * (i + 1) * 8
        and n * j * j <= 64
    }


def check_grid(b):
    direct = set()
    for n in range(8):
        p, P = Q(n, 32), Q(n + 1, 32)
        for i in range(b.first, 32):
            g, G = Q(i, 64), Q(i + 1, 64)
            if g * g * p > Q(b.bmax) or G * G * P < Q(b.bmin):
                continue
            for j in range(32):
                d = Q(j, 8)
                if (
                    2 * g * p * d <= Q(b.kmax)
                    and d / G <= b.dmax
                    and p * d * d <= Q(1, 32)
                ):
                    direct.add((n, i, j))
    assert basic_jobs(b) == direct and len(direct) == b.count
    return direct


REFINE = {
    "upper": [
        {
            (0, 5, 10),
            (0, 6, 11),
            (2, 2, 5),
            (0, 11, 7),
            (0, 12, 6),
            (0, 3, 3),
            (0, 23, 6),
            (3, 2, 1),
            (0, 23, 15),
            (0, 23, 24),
            (4, 1, 2),
            (0, 10, 8),
            (0, 13, 7),
            (0, 24, 7),
            (0, 14, 6),
            (6, 1, 1),
            (0, 11, 9),
            (0, 24, 28),
            (0, 23, 8),
            (0, 3, 5),
            (0, 23, 17),
            (1, 3, 2),
            (0, 23, 26),
            (0, 24, 0),
            (0, 10, 10),
            (0, 5, 5),
            (5, 1, 1),
            (0, 16, 5),
            (0, 4, 9),
            (0, 6, 6),
            (2, 2, 0),
            (0, 20, 5),
            (0, 21, 4),
            (0, 23, 1),
            (0, 26, 0),
            (0, 24, 30),
            (0, 23, 10),
            (0, 3, 7),
            (0, 23, 19),
            (3, 1, 0),
            (1, 3, 4),
            (0, 24, 2),
            (5, 1, 3),
            (0, 6, 8),
            (2, 2, 2),
            (0, 24, 23),
            (0, 23, 3),
            (0, 23, 12),
            (3, 1, 2),
            (1, 3, 6),
            (0, 8, 8),
            (0, 9, 7),
            (0, 4, 4),
            (0, 20, 0),
            (0, 24, 16),
            (0, 6, 10),
            (2, 2, 4),
            (0, 24, 25),
            (0, 23, 5),
            (0, 23, 14),
            (1, 2, 1),
            (3, 2, 3),
            (0, 22, 0),
            (0, 10, 7),
            (0, 24, 9),
            (0, 4, 6),
            (0, 15, 6),
            (0, 18, 5),
            (6, 1, 0),
            (0, 24, 18),
            (0, 24, 27),
            (0, 12, 7),
            (2, 1, 1),
            (0, 23, 7),
            (1, 3, 1),
            (1, 2, 3),
            (0, 10, 9),
            (0, 23, 28),
            (5, 1, 0),
            (7, 1, 2),
            (0, 24, 11),
            (0, 4, 8),
            (0, 5, 7),
            (6, 1, 2),
            (0, 23, 0),
            (0, 24, 20),
            (0, 24, 29),
            (2, 1, 3),
            (0, 27, 0),
            (1, 3, 3),
            (1, 2, 5),
            (0, 3, 9),
            (0, 19, 5),
            (0, 23, 21),
            (0, 23, 30),
            (0, 24, 4),
            (0, 24, 13),
            (0, 4, 10),
            (0, 6, 7),
            (0, 5, 9),
            (0, 24, 22),
            (0, 24, 31),
            (0, 3, 2),
            (3, 1, 1),
            (0, 8, 7),
            (0, 23, 23),
            (4, 1, 1),
            (0, 13, 6),
            (0, 4, 3),
            (0, 24, 6),
            (0, 24, 15),
            (0, 6, 9),
            (0, 5, 11),
            (0, 7, 8),
            (0, 24, 24),
            (0, 11, 8),
            (1, 2, 0),
            (0, 3, 4),
            (3, 1, 3),
            (3, 2, 2),
            (0, 23, 16),
            (0, 9, 8),
            (0, 23, 25),
            (4, 1, 3),
            (0, 24, 8),
            (0, 4, 5),
            (0, 21, 0),
            (0, 24, 17),
            (0, 24, 26),
            (0, 25, 0),
            (1, 2, 2),
            (0, 3, 6),
            (0, 17, 5),
            (0, 23, 9),
            (0, 23, 18),
            (0, 23, 27),
            (0, 22, 4),
            (0, 24, 1),
            (0, 24, 10),
            (0, 4, 7),
            (5, 1, 2),
            (0, 5, 6),
            (0, 16, 6),
            (0, 24, 19),
            (2, 1, 2),
            (2, 2, 1),
            (0, 23, 2),
            (1, 2, 4),
            (0, 3, 8),
            (0, 23, 11),
            (0, 23, 20),
            (1, 3, 5),
            (0, 23, 29),
            (0, 24, 3),
            (0, 24, 12),
            (0, 5, 8),
            (0, 24, 21),
            (2, 1, 4),
            (2, 2, 3),
            (0, 23, 4),
            (0, 3, 1),
            (1, 2, 6),
            (0, 23, 13),
            (0, 23, 22),
            (4, 1, 0),
            (1, 3, 7),
            (0, 23, 31),
            (0, 24, 5),
            (0, 4, 2),
            (0, 24, 14),
        },
        {
            (0, 38, 10),
            (0, 36, 11),
            (0, 39, 10),
            (0, 37, 11),
            (2, 7, 17),
            (0, 31, 12),
            (2, 8, 17),
            (0, 32, 12),
        },
    ],
    "middle": [
        {
            (0, 18, 4),
            (0, 11, 7),
            (0, 1, 6),
            (0, 12, 6),
            (0, 2, 4),
            (0, 14, 6),
            (0, 20, 3),
            (0, 1, 8),
            (0, 3, 5),
            (0, 19, 4),
            (0, 22, 3),
            (0, 13, 0),
            (0, 24, 0),
            (0, 2, 6),
            (0, 16, 5),
            (0, 4, 9),
            (0, 26, 0),
            (0, 3, 7),
            (0, 24, 2),
            (1, 1, 4),
            (0, 2, 8),
            (0, 6, 8),
            (0, 23, 3),
            (0, 8, 8),
            (0, 9, 7),
            (0, 16, 0),
            (0, 2, 10),
            (0, 15, 4),
            (0, 20, 0),
            (0, 1, 5),
            (0, 12, 5),
            (0, 17, 4),
            (0, 22, 0),
            (0, 10, 7),
            (0, 2, 3),
            (0, 14, 5),
            (0, 15, 6),
            (0, 12, 7),
            (0, 19, 3),
            (0, 2, 5),
            (0, 4, 8),
            (0, 21, 3),
            (0, 23, 0),
            (1, 2, 5),
            (0, 3, 9),
            (0, 2, 7),
            (0, 18, 0),
            (1, 1, 6),
            (0, 5, 9),
            (2, 1, 5),
            (0, 11, 6),
            (0, 3, 11),
            (0, 8, 7),
            (0, 13, 6),
            (0, 6, 9),
            (0, 7, 8),
            (0, 1, 7),
            (0, 3, 4),
            (0, 19, 0),
            (0, 9, 8),
            (0, 15, 5),
            (0, 16, 4),
            (0, 21, 0),
            (0, 25, 0),
            (0, 1, 9),
            (0, 3, 6),
            (0, 14, 0),
            (1, 1, 3),
            (0, 4, 7),
            (0, 16, 6),
            (0, 23, 2),
            (1, 2, 4),
            (0, 3, 8),
            (0, 15, 0),
            (1, 1, 5),
            (0, 2, 9),
            (0, 5, 8),
            (2, 1, 4),
            (0, 1, 4),
            (0, 17, 0),
            (1, 2, 6),
            (0, 3, 10),
            (0, 13, 5),
            (1, 1, 7),
            (0, 2, 11),
        },
        {
            (2, 4, 18),
            (2, 3, 18),
            (0, 52, 0),
            (0, 21, 15),
            (2, 3, 17),
            (0, 23, 14),
            (0, 20, 15),
            (0, 24, 14),
        },
    ],
    "lower": [
        {
            (0, 18, 4),
            (6, 0, 0),
            (0, 31, 1),
            (4, 0, 1),
            (0, 31, 10),
            (0, 1, 6),
            (0, 31, 19),
            (0, 1, 15),
            (0, 31, 28),
            (0, 0, 7),
            (0, 7, 0),
            (0, 20, 3),
            (0, 11, 0),
            (0, 31, 3),
            (0, 31, 12),
            (0, 1, 8),
            (0, 31, 21),
            (0, 19, 4),
            (0, 22, 3),
            (0, 13, 0),
            (0, 0, 0),
            (0, 24, 0),
            (0, 0, 9),
            (0, 2, 6),
            (0, 16, 5),
            (0, 4, 9),
            (0, 31, 5),
            (0, 1, 1),
            (0, 26, 0),
            (0, 31, 14),
            (0, 1, 10),
            (0, 0, 2),
            (0, 0, 11),
            (1, 1, 4),
            (0, 2, 8),
            (2, 0, 5),
            (0, 6, 8),
            (0, 31, 7),
            (0, 1, 3),
            (0, 31, 16),
            (0, 1, 12),
            (0, 8, 8),
            (0, 9, 7),
            (0, 0, 4),
            (0, 16, 0),
            (0, 2, 10),
            (0, 15, 4),
            (0, 20, 0),
            (0, 31, 0),
            (4, 0, 0),
            (0, 31, 9),
            (0, 1, 5),
            (0, 22, 0),
            (0, 9, 0),
            (0, 31, 30),
            (0, 10, 7),
            (0, 0, 6),
            (0, 14, 5),
            (0, 2, 12),
            (1, 0, 3),
            (2, 0, 0),
            (0, 31, 2),
            (0, 31, 23),
            (0, 19, 3),
            (0, 10, 0),
            (0, 0, 8),
            (0, 2, 5),
            (1, 0, 5),
            (0, 4, 8),
            (0, 21, 3),
            (0, 1, 0),
            (0, 12, 0),
            (0, 23, 0),
            (0, 3, 9),
            (0, 31, 25),
            (0, 0, 1),
            (0, 0, 10),
            (0, 2, 7),
            (3, 0, 0),
            (0, 5, 0),
            (1, 0, 7),
            (0, 18, 0),
            (1, 1, 6),
            (0, 5, 9),
            (0, 11, 6),
            (0, 31, 18),
            (0, 1, 14),
            (0, 3, 11),
            (0, 31, 27),
            (0, 0, 3),
            (0, 0, 12),
            (1, 0, 0),
            (0, 13, 6),
            (0, 6, 0),
            (0, 6, 9),
            (0, 7, 8),
            (0, 31, 11),
            (0, 1, 7),
            (0, 31, 20),
            (0, 8, 0),
            (0, 19, 0),
            (0, 31, 29),
            (0, 0, 5),
            (0, 15, 5),
            (0, 16, 4),
            (0, 21, 0),
            (0, 31, 4),
            (0, 25, 0),
            (0, 31, 13),
            (0, 1, 9),
            (0, 31, 22),
            (0, 31, 31),
            (0, 14, 0),
            (1, 0, 4),
            (1, 1, 3),
            (2, 0, 4),
            (5, 0, 0),
            (0, 31, 6),
            (0, 1, 2),
            (0, 31, 15),
            (0, 1, 11),
            (0, 3, 8),
            (0, 31, 24),
            (0, 15, 0),
            (1, 0, 6),
            (1, 1, 5),
            (0, 2, 9),
            (0, 31, 8),
            (0, 1, 4),
            (0, 17, 0),
            (0, 31, 17),
            (0, 1, 13),
            (0, 3, 10),
            (0, 31, 26),
            (0, 10, 6),
            (0, 13, 5),
            (0, 2, 11),
        },
        {
            (0, 63, 27),
            (0, 2, 20),
            (0, 34, 0),
            (0, 45, 0),
            (0, 63, 36),
            (0, 63, 45),
            (0, 63, 54),
            (0, 49, 0),
            (0, 3, 21),
            (0, 47, 0),
            (1, 2, 20),
            (0, 63, 11),
            (0, 63, 20),
            (0, 51, 0),
            (0, 63, 29),
            (0, 63, 38),
            (0, 63, 47),
            (0, 24, 0),
            (0, 35, 0),
            (1, 3, 20),
            (0, 63, 13),
            (1, 4, 19),
            (0, 63, 22),
            (0, 63, 31),
            (0, 63, 40),
            (0, 26, 0),
            (0, 63, 49),
            (0, 30, 0),
            (0, 41, 0),
            (0, 52, 0),
            (0, 63, 6),
            (3, 1, 18),
            (0, 63, 15),
            (0, 63, 24),
            (0, 43, 0),
            (0, 63, 33),
            (0, 63, 42),
            (0, 4, 20),
            (2, 1, 15),
            (0, 63, 63),
            (0, 63, 8),
            (0, 63, 17),
            (0, 63, 26),
            (0, 31, 0),
            (0, 63, 35),
            (0, 6, 19),
            (2, 1, 17),
            (0, 63, 56),
            (0, 33, 0),
            (0, 63, 1),
            (1, 2, 19),
            (0, 63, 10),
            (0, 37, 0),
            (0, 48, 0),
            (0, 63, 19),
            (0, 63, 28),
            (2, 3, 17),
            (1, 1, 20),
            (0, 39, 0),
            (0, 50, 0),
            (2, 1, 19),
            (2, 2, 18),
            (0, 63, 58),
            (0, 63, 3),
            (1, 2, 21),
            (0, 63, 12),
            (0, 63, 21),
            (0, 63, 30),
            (0, 23, 0),
            (1, 1, 22),
            (0, 27, 0),
            (0, 63, 51),
            (0, 63, 60),
            (0, 63, 5),
            (3, 1, 17),
            (0, 63, 14),
            (0, 63, 23),
            (0, 29, 0),
            (0, 40, 0),
            (0, 44, 0),
            (0, 63, 44),
            (2, 1, 14),
            (0, 42, 0),
            (0, 63, 53),
            (0, 63, 62),
            (0, 63, 7),
            (0, 3, 20),
            (0, 46, 0),
            (0, 63, 16),
            (0, 2, 21),
            (0, 5, 20),
            (0, 63, 37),
            (0, 63, 46),
            (2, 1, 16),
            (0, 63, 55),
            (0, 63, 0),
            (0, 63, 9),
            (1, 3, 19),
            (1, 1, 19),
            (0, 63, 39),
            (0, 25, 0),
            (0, 36, 0),
            (0, 63, 48),
            (2, 1, 18),
            (0, 63, 57),
            (1, 2, 11),
            (0, 63, 2),
            (0, 38, 0),
            (2, 3, 18),
            (0, 63, 32),
            (1, 1, 21),
            (0, 63, 41),
            (0, 63, 50),
            (2, 1, 20),
            (2, 2, 19),
            (0, 63, 59),
            (0, 63, 4),
            (0, 63, 25),
            (0, 63, 34),
            (0, 63, 43),
            (0, 28, 0),
            (0, 63, 52),
            (0, 63, 61),
            (0, 32, 0),
            (0, 63, 18),
        },
        {(0, 97, 0), (0, 99, 0), (0, 100, 0), (0, 101, 0), (0, 98, 0)},
    ],
}


def partition(name):
    active = basic_jobs(BANDS[name])
    refine = REFINE[name]
    for k in range(len(refine) + 1):
        replace = refine[k] if k < len(refine) else set()
        if not replace <= active:
            raise ValueError(f"Missing parent at {name} level {k}")
        yield name + str(k), sorted(active - replace)
        active = set(children(replace))


def jobs(part):
    return dict(partition(part[:-1]))[part]


def grid_checks():
    for name, b in BANDS.items():
        margins_for(b)
        direct = check_grid(b)
        refine = REFINE[name]
        for k, (part, active) in enumerate(partition(name)):
            assert part == name + str(k)
            split = refine[k] if k < len(refine) else set()
            assert not set(active) & split and direct == set(active) | split
            direct = set(children(split))
            assert len(direct) == 16 * len(split)
            assert {(a // 4, b // 2, c // 2) for a, b, c in direct} == split
            assert all(
                0 <= a < 8 * 4**k
                and b.first * 2**k <= i < 32 * 2**k
                and 0 <= c < 32 * 2**k
                for a, i, c in active
            )
        assert not direct
    print("PASS exact margins, rational grid and subdivisions")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = [part for name in BANDS for part, rows in partition(name)]
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--part", choices=choices)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = ap.parse_args()
    grid_checks()
    parts = (args.part,) if args.part else choices
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts, jobs)
        return

    with TemporaryDirectory(prefix="pc3461-axis-volume-") as tmp:
        folder = Path(tmp)
        if args.source:
            args.source.mkdir()
        for part in parts:
            cpp = (args.source or folder) / (part + ".cpp")
            cpp.write_text(source_for(BANDS[part[:-1]], int(part[-1])))
            if not args.source:
                compile_cpp(cpp, folder / part)
        if args.source:
            return

        def attempt(job):
            part, key = job
            res = run([folder / part, *map(str, key)], text=True, stdout=-1)
            if res.returncode or res.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(
                    f"Unresolved {job}, exit {res.returncode}\n{res.stdout}"
                )
            return part + " " + res.stdout.strip()

        def priority(job):
            part, (n, i, j) = job
            k = int(part[-1])
            return (-k, abs(n / 4**k - 4) + abs(i / 2**k - 5) + abs(j / 2**k - 4))

        targets = [(p, k) for p in parts for k in jobs(p)]
        ordered = sorted(targets, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(ordered, pool.map(attempt, ordered)))
        rows = [results[k] for k in targets]
        audit(rows, parts, jobs)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
