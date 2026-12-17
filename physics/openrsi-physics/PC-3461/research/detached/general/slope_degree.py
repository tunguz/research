"""Enclose radial thresholds for the signed solution count. See slope_degree.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_order import source as order_source, compile_cpp


def source():
    # Reuse the rigorous event loop, including the strict positivity check
    # on the axis segment. Here m=1/2 and exactly one of P,D is zero.
    base = order_source()
    return (
        base[: base.index("const char *compare(")]
        + """
const char *compare(I g,I z,int face) {
  I A=I(.125), P=face==0 ? z*g : I(0), D=face==1 ? z*g : I(0);
  if(g.lo()<=0 || g.hi()>=1 || z.lo()<=0)return "unknown";
  if((g*g*P-A).lo()>0)return "above";
  if((g*g*P-A).hi()>=0)return "unknown";
  if(face==0 && (6*g+z).hi()<4)return "below";
"""
        + base[
            base.index("  Box q;", base.index("const char *compare(")) : base.index(
                "int main()"
            )
        ]
        + """
int main(){
  assert(std::fegetround()==FE_TONEAREST);
  volatile double half=std::numeric_limits<double>::min()/2;
  assert(half>0 && half+half==std::numeric_limits<double>::min());
  long i,j,k,l; int f;
  while(scanf("%ld %ld %ld %ld %d",&i,&j,&k,&l,&f)==5){
    for(long a:{i,j,k,l})assert(0<a && a<0x1p50);
    assert(f==0 || f==1);
    try { puts(raw::compare(raw::I(i)/j,raw::I(k)/l,f)); }
    catch(raw::Bad&){puts("unknown");}
  }
}
"""
    )


def check(binary, tests):
    data = ""
    for g, z, face in tests:
        for n in [g, z]:
            if n <= 0 or max(n.numerator, n.denominator) >= 2**50:
                raise ValueError("Input exceeds exact integer conversion range")
            data += f"{n.numerator} {n.denominator} "
        data += f"{face}\n"
    result = run([binary], input=data, capture_output=True, text=True, check=True)
    labels = result.stdout.splitlines()
    if len(labels) != len(tests) or not set(labels) <= {"above", "below", "unknown"}:
        raise RuntimeError(result.stdout)
    return labels


def enclose(binary, rays, bits):
    # Keep only strict comparisons, even on a ray with a dyadic threshold.
    n = 2**bits
    brackets = {key: [0, n] for key in rays}
    for k in range(bits + 2):
        tests = []
        for (face, z), (l, h) in brackets.items():
            if h - l > 2:
                m = (l + h) // 2
                tests.append((Q(m, n), z, face))
        if not tests:
            break
        for (g, z, face), label in zip(tests, check(binary, tests)):
            l, h = brackets[face, z]
            m = int(g * n)
            if label == "unknown":
                probes = [
                    (g + Q(d, n), z, face) for d in (-1, 1) if 0 < g + Q(d, n) < 1
                ]
                for (x, _, _), result in zip(probes, check(binary, probes)):
                    if result == "below":
                        l = max(l, int(x * n))
                    if result == "above":
                        h = min(h, int(x * n))
            elif label == "below":
                l = m
            else:
                h = m
            brackets[face, z] = [l, h]
    for (face, z), (l, h) in brackets.items():
        if not 0 < l < h < n or h - l > 2:
            raise RuntimeError(f"Unresolved {face=} {z=} {l=} {h=}")
        if check(binary, [(Q(i, n), z, face) for i in (l, h)]) != ["below", "above"]:
            raise RuntimeError("Unconfirmed threshold")
        print("DP"[face], z, l, h, n)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--bits", type=int, default=24)
    parser.add_argument(
        "--ratios", type=Q, nargs="+", default=[Q(2) ** k for k in range(-4, 5)]
    )
    opt = parser.parse_args()
    if opt.source:
        print(source())
        return
    if not __debug__ or not 3 <= opt.bits <= 48:
        parser.error("Enable assertions and choose 3 to 48 bits")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "degree"
        path = exe.with_suffix(".cpp")
        path.write_text(source())
        compile_cpp(path, exe)
        rays = [(face, z) for face in range(2) for z in opt.ratios if face or z != 1]
        enclose(exe, rays, opt.bits)


if __name__ == "__main__":
    main()
