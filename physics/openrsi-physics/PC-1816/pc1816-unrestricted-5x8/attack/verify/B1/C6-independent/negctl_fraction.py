"""Negative controls for fraction_check.py: perturbed identities must be rejected."""
import time, random, importlib.util, sys
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("fc", sys.argv[1])
fc = importlib.util.module_from_spec(spec); spec.loader.exec_module(fc)
t0 = time.perf_counter()
ok = fc.part1(N=300, seed=1)
print("part1 genuine run ok:", ok, " wall %.2fs" % (time.perf_counter() - t0))
# perturbation 1: drop the m01|B02|^2 term from the RHS  -> must mismatch
random.seed(3)
G = fc.G
bad = {"drop_m01": 0, "flip_sign_Rb": 0, "r0_conj": 0}
for t in range(200):
    d0, d1, d2 = fc.rnd(), fc.rnd(), fc.rnd()
    a01, b01, a02, b02, a12, b12 = [fc.rnd() for _ in range(6)]
    B01, B02, B12 = G(a01, b01), G(a02, b02), G(a12, b12)
    B = [[G(d0), B01, B02], [B01.conj(), G(d1), B12], [B02.conj(), B12.conj(), G(d2)]]
    dB = fc.det3(B)
    r0 = fc.mat_mul(B, B)[0][2]
    n01, n02, n12 = (B01 * B01.conj()).r, (B02 * B02.conj()).r, (B12 * B12.conj()).r
    r2 = (G(d1 * d1 + n01) * G(d0 * d2 - n02) + G(d1) * B01 * B12 * B02.conj() - G(d0 * d1 * n12))
    m01 = d0 * d1 - n01
    lhs = d1 * a02 * r0.r + d1 * b02 * r0.i + r2.r
    rhs_drop = d1 * dB.r + d1 * d2 * (n01 + n02) + d0 * d2 * n01
    if lhs != rhs_drop: bad["drop_m01"] += 1
    rhs = rhs_drop + m01 * n02
    lhs_conj = d1 * a02 * r0.r - d1 * b02 * r0.i + r2.r   # wrong sign on Im r0 multiplier
    if lhs_conj != rhs: bad["r0_conj"] += 1
print("negative controls (number of 200 samples where the WRONG identity is rejected):", bad)
