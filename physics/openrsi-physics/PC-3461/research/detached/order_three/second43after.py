"""Right comparison at either side of the second left zero. See second43after.md."""

from pathlib import Path
import second43

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent


def reverse_source():
    """Check the right cut before exclusions that require a later target."""
    s = second43.reverse_source()
    i = s.index("          if (G.lo() > .8 && r.lo() > 2.35")
    j = s.index("           }\n          }", i)
    cut = s[i:j] + "           }\n"
    s = s[:i] + s[j + len("           }\n") :]
    marker = "          elapsed = 0;"
    assert s.count(marker) == 1
    return s.replace(
        marker,
        marker
        + """
          if (nv == 1) {
"""
        + cut
        + """
            if (u.hi() > 0 && !(G.lo() > .34 && A.hi() < 0 && V.lo() > .15))
              return OPEN;
          }
""",
    )


def source():
    """Retain the original comparison and allow a later high sample."""
    s = second43.source()
    marker = '\n#include "middle_return.hpp"'
    assert s.count(marker) == 1
    return s.replace(
        marker,
        """
if (leftCut && tracked && flips == 2 && v.lo() > 0 && u.lo() > 0 && (c*v).hi() < .15 &&
    c.lo() > 0 && G.lo() > .8 && A.lo() > 0 && r.hi() < -1.9 &&
    (G * H0).hi() < 3./128)
  return HIT;
"""
        + marker,
    )


def records():
    import flux

    seen = set()
    rows = []
    for line in (HERE / "second43after_reverse.txt").read_text().splitlines():
        tag, *d = line.split()
        assert tag == "PASS" and min(map(int, d)) >= 0
        (
            i,
            a,
            j,
            b,
            roots,
            splits,
            bound,
            escape,
            node,
            end,
            hit,
            depth,
            states,
            gates,
        ) = map(int, d)
        assert 0 <= i < a <= 120 and 0 <= j < b <= 128
        cells = flux.rectangle(i, a, j, b)
        assert not seen & cells
        seen.update(cells)
        assert roots == 56 * (a - i) * (b - j)
        assert roots + splits == bound + escape + node + end + hit
        assert gates == hit and depth <= 34 and 49 * 256 * 2**depth < 2**53
        assert states <= 200 * (roots + 2 * splits)
        rows.append((states, d[:4], [tag, *d]))
    assert seen == flux.rectangle(0, 120, 0, 128)
    states = sum(r[0] for r in rows)
    comparisons = sum(int(r[2][-1]) for r in rows)
    assert (len(rows), states, comparisons) == (24, 104485595, 1044278)
    print(
        "PASS comparisons after the second left zero,",
        len(rows),
        "reverse panels,",
        states,
        "states,",
        comparisons,
        "quadratic comparisons",
    )
    return rows


def sample():
    """Run the same two input boxes with and without the added comparison."""
    import flux
    import middle
    import subprocess
    import tempfile

    s = source()
    marker = "if (leftCut && tracked && flips == 2"
    assert s.count(marker) == 1
    s = "bool use_after;\n" + s[: s.index("int main(")].replace(
        marker, "if (use_after && leftCut && tracked && flips == 2"
    )
    s += r"""
int main(){
  checkEnvironment();
  one::lengthFactor=.295;
  one::wWeight=350;
  one::qWeight=.375;
  one::gd=32768;
  one::qd=4096;
  one::low=1./524288;
  one::high=1./262144;
  const orderzero::Axis narrow{
    I(0x1.3c7ep-17,0x1p-32),
    I(0x1.8b5ffffp-1,0x1p-29),
    I(0x1.842b231c9cp-1,0x1p-39)};
  const orderzero::Axis wide{
    I(0x1.8p-17,0x1p-18),
    I(0x1.8b5ep-1,0x1p-16),
    I(0x1.842b23p-1,0x1p-25)};
  for (auto ax : {narrow,wide}) {
    for (bool enabled : {false,true}) {
      use_after=enabled;
      one::Middle run;
      run.g0=1./65536;
      run.q0=3162.5/4096;
      run.s=-0x1.12c1p+0;
      run.t=0x1.6d2p-3;
      int status=run.test(ax);
      assert(status==(enabled ? orderzero::HIT : orderzero::OPEN));
      assert(run.steps==(enabled ? 63 : (ax.g.r == 0x1p-32 ? 94 : 89)));
      printf("PASS g radius %a, after %d, status %d, states %ld\n",
             ax.g.r,enabled,status,run.steps);
    }
  }
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "sample"
        subprocess.run(
            [
                "clang++",
                *middle.FLAGS,
                *flux.FLAGS["edge"],
                "-x",
                "c++",
                "-",
                "-o",
                exe,
            ],
            input=s,
            text=True,
            cwd=second43.HERE,
            check=True,
        )
        subprocess.run([exe], cwd=second43.HERE, check=True)


def check(jobs=None):
    from fractions import Fraction as Q
    from math import nextafter, inf

    second43.constants()
    assert Q(0.34) > Q(1, 3)
    assert Q(nextafter(0.15, -inf)) < Q(".15") < Q(nextafter(0.15, inf))
    src = reverse_source()
    assert (
        src.index("if (nv >= 2) return OPEN;")
        < src.index("return ++gates, HIT;")
        < src.index("if (u.hi() > 0 && !(G.lo() > .34")
        < src.index("if (r.hi() <= -2")
    )
    assert "leftCut && tracked && flips == 2 && v.lo() > 0 && u.lo() > 0" in source()
    rows = records()
    if jobs:
        second43.replay(src, rows, jobs)
        sample()


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--records-only", action="store_true")
    group.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    args = parser.parse_args()
    check(args.jobs)
