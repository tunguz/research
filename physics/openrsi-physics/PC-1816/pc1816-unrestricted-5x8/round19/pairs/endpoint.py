"""Check the S1 polynomial and explicit open-slack estimates at the orthogonal endpoint."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
S1 = ROOT / "round5/rigidity4/verify_universal_4state.py"
T5 = ROOT / "round7/t5_step6/verify_universal_section1.py"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def main():
    check(__debug__, "prior proof requires assertions")
    check(sha256(S1.read_bytes()).hexdigest()=="a9841acdcc8489bd186e3bd9308d02520c202db07ac66ebacb2aea3dd5876e22",
          "wrong four-setting proof")
    check(sha256(T5.read_bytes()).hexdigest()=="3476fe92756c4b01d1ffa77bdf8c22781fd7cbf5dc16be4fe0e90f9c118fec83",
          "wrong five-setting conditioning proof")
    star = runpy.run_path(str(S1))["verify_shared_ray_theorems"]()["s1_t"]
    coeffs = tuple(star[(("t",i),)] for i in (1,2,3))
    check(len(star)==3 and coeffs==(Q(219,8),Q(85,2),Q(27,2)), "star polynomial")
    row = runpy.run_path(str(T5))["verify_t5_all_steps"]()["by_k"]["5"]
    check("2/19" in row.values(), "five-setting Schmidt ratio")
    h = Q(1,75)
    check(12*2*4*Q(19,2)==912 and Q(912,70000)<h,"propagated overlap error")
    lower = Q(28,9)-(coeffs[0]*h+coeffs[2]*h**3)/(9*(Q(1,2)-h))
    check(lower>3+h, "star contradiction lost its margin")
    print(f"Type 6 all-state orthogonal end: p <= (1/70000)^2; strict averaged margin >= {lower-3-h}.")


if __name__ == "__main__":
    main()
