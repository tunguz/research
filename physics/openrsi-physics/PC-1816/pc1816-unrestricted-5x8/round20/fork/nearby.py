"""Exact checks for two close free settings, including the inherited S1 polynomial."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from runpy import run_path


def root_interval(q):
    unit = 10**9
    n = isqrt(q.numerator*unit**2//q.denominator)
    return F(n,unit), F(n+1,unit)


def main():
    assert __debug__
    project = Path(__file__).resolve().parents[2]
    star = project/"round5/rigidity4/verify_universal_4state.py"
    assert sha256(star.read_bytes()).hexdigest() == "a9841acdcc8489bd186e3bd9308d02520c202db07ac66ebacb2aea3dd5876e22"
    polynomial = run_path(str(star))["verify_shared_ray_theorems"]()["s1_t"]
    coeff = [polynomial[(("t",i),)] for i in (1,2,3)]
    assert len(polynomial)==3 and coeff==[F(219,8),F(85,2),F(27,2)]
    assert F(99,70)**2 > 2
    h3 = 4*F(99,70)/360
    h4 = 3*F(99,70)/360
    lower = F(28,9)-(coeff[0]*h3+coeff[2]*h3**3)/(9*(F(1,2)-h3))
    assert lower-3-h4 == F(614171,996660000) > 0

    # At s=1/sqrt(2), q=(1-s)/(1+s)=3-2 sqrt(2).
    lo,hi = root_interval(F(2))
    qlo,qhi = 3-2*hi,3-2*lo
    assert 0 < qlo < qhi < F(1,5)
    plo = (1+qlo*qlo)/3
    angle_bound = root_interval(plo*(1-qhi))[0]-root_interval(qhi*(1-plo))[1]
    assert angle_bound > F(197,1000)
    # Nine-word direct sum with a constant padding block.
    root3_lo,root3_hi = root_interval(F(3))
    Llo,Lhi = F(4,3)+2/root3_hi,F(4,3)+2/root3_lo
    A,T = F(8,9),F(2,3)
    k = (root_interval(A*(Llo-T))[0]-root_interval(T*(Lhi-A))[1])/Lhi
    assert k > 0 and (1-k*k)/(1+k*k) < F(491,500)
    print("Repeated ray in two settings: third-setting amplitude >= 491/500 excluded at I/3.")
    print(f"Type 2 nearby free bases: all states at 1/360, strict S1 margin {lower-3-h4}.")
    print(f"At I/3 the matched free-basis distance is at least {angle_bound} > 197/1000.")


if __name__ == "__main__":
    main()
