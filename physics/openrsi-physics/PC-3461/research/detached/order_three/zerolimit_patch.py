"""Add the first-node test from the opposite end to a flux solver.

See zerolimit.md. The fixed-K direction is now the fixed-axis variation
chi. This applies only to input with high <= 1/256.
"""


def gate(source):
    assert source.count("namespace one {") == 1
    source = (
        "#define PC3461_FACE_SLOPE\n#define PC3461_SLOPE_STRIP\n"
        '#include "../positive_orders/limit_extended.hpp"\n' + source
    )
    source = source.replace(
        "namespace one {",
        """namespace one {
using Vec = std::array<I, 5>;
#include "../order_two/axis_quad.hpp"
""",
    )
    start = source.index("      X x;")
    end = source.index("      int stage = 0;", start)
    assert "initialDir" in source[start:end]
    source = (
        source[:start]
        + """      assert(high <= 1. / 256);
      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16, tilt, s, t);
      bool leftCut = false;
"""
        + source[end:]
    )
    loc = '#include "middle_return.hpp"'
    assert source.count(loc) == 1
    return source.replace(loc, '#include "zerolimit_gate.hpp"\n' + loc)


def replay():
    """Same dyadic tilted box with and without the extra test."""
    from pathlib import Path
    import subprocess
    import tempfile
    import flux
    import middle
    import rowtwo

    here = Path(__file__).resolve().parent
    source = gate(rowtwo.solver())
    source = source[: source.index("int main(")]
    marker = '#include "zerolimit_gate.hpp"'
    assert source.count(marker) == 1
    source = source.replace(
        marker,
        """
    if (enable_test) {
      #include "zerolimit_gate.hpp"
    }
    """,
    )
    source = (
        "bool enable_test;\n"
        + source
        + r"""
int main() {
  checkEnvironment();
  one::lengthFactor = .31;
  one::wWeight = 180;
  one::qWeight = .75;
  one::cutoff = 1024;
  one::low = 0;
  one::high = 1. / 512;
  for (bool use : {false,true}) {
    enable_test = use;
    one::Middle run;
    run.g0 = .5 / 1024;
    run.q0 = 630.5 / 1024;
    run.s = -62535. / 65536;
    run.t = -2131. / 32768;
    auto result = run.test(orderzero::Axis{
      I(0x1.cp-24,0x1p-26), I(0x1.3b0001p-1,0x1p-25), I(0x1.809a0dd6p-1,0x1p-33)});
    assert(result == (use ? orderzero::HIT : orderzero::OPEN));
    assert(run.steps == (use ? 73 : 91));
  }
  puts("PASS one tilted box in (0,78), OPEN to HIT");
}
"""
    )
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
            cwd=here,
            input=source,
            text=True,
            check=True,
        )
        subprocess.run([exe], cwd=here, check=True)


if __name__ == "__main__":
    replay()
