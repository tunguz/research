"""Rebuild the complete F9 identity census and certify a boundary example."""

import json
import os
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from geometry import geometries, option_rows

HERE = Path(__file__).resolve().parent
ALICE = (0, 6, 8, 11, 13, 15, 17, 19, 21)
BOB = (
    3,
    4,
    5,
    10,
    16,
    18,
    20,
    22,
    23,
    24,
    25,
    26,
    27,
    28,
    29,
    30,
    31,
    32,
    33,
    34,
    35,
    36,
    37,
    38,
    39,
    40,
    41,
    42,
    43,
    44,
    45,
    46,
    47,
    48,
    49,
    50,
    51,
    52,
    53,
    54,
    55,
    56,
    57,
    58,
    59,
    60,
    61,
    62,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_control():
    rays, bases = geometries()
    require(len(rays) == len(bases) == 63, "wrong plane")
    rows = list(option_rows([bases[i] for i in ALICE], bases))
    mask = sum(1 << i for i in BOB)
    require(
        len(rows) == 3**9 and len(BOB) == 48 and all(row & mask for row in rows),
        "9-by-48 control misses a word",
    )
    # Singleton option sets force their Bob bases. Exhaustively try every
    # three-element supplement among the remaining 19 bases.
    forced = {r for r in rows if r and not (r & (r - 1))}
    require(len(forced) == 44, "changed forced-basis count")
    residual = {r for r in rows if not (r & sum(forced))}
    other = [1 << i for i in range(63) if (1 << i) not in forced]
    require(
        all(any(not (r & (a | b | c)) for r in residual) for a, b, c in combinations(other, 3)),
        "a 47-basis cover exists",
    )
    print("For the nine-setting control, the exact projective Bob minimum is 48.")


def main():
    expected = json.loads((HERE / "census.json").read_text())
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "census"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", HERE / "census.cpp", "-o", exe],
            check=True,
        )
        got = json.loads(subprocess.check_output([exe], text=True))
    require(got == expected, "finite census differs from receipt")
    require([r["all_viable"] for r in got["rows"]] == [0, 0, 0, 0, 21546], "wrong threshold")
    print("F9 identity census: zero viable Alice sets through eight settings, 21,546 at nine.")
    check_control()


if __name__ == "__main__":
    main()
