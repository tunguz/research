"""Side check of the remark 'the factor 2 was lost in the relaxation sum (p_i n.h_i)^+ <= s3'.

R = {n in H : sum_i (n.P_i)^+ <= s3} contains the bad set B (A1's relaxation; A1 proved mu_H(R) <= 2 s3/s1).
Examples: (a) frame E: R = B = zone, mu = s3/s1.  (b) icosahedral P's (s1 = s2, 12 outcomes,
sum P_i = 0, sum |P_i| = 2 s1; realizable since K >= 3): R = H once s3/s1 >= max_n F(n)/s1,
giving mu_H(R)/(s3/s1) close to 2.  Grid evaluation (numerical).
"""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
Nz, Nph = 1500, 3000
zt, zw = np.polynomial.legendre.leggauss(Nz); z = 0.5 * (zt + 1); zw = 0.5 * zw
ph = (np.arange(Nph) + 0.5) * 2 * np.pi / Nph
Z, PH = np.meshgrid(z, ph, indexing='ij'); RHO = np.sqrt(1 - Z ** 2)
N = np.stack([RHO * np.cos(PH), RHO * np.sin(PH), Z], -1)
W = zw[:, None] * np.ones((1, Nph)) / Nph   # mu_H weights (sum = 1)

def mu_R(P, s3):
    F = np.clip(N @ P.T, 0, None).sum(-1)
    return float((W * (F <= s3)).sum()), float(F.max()), float(F.min())

out = {}
s1, s2 = 1.0, 1.0
g = (1 + 5 ** 0.5) / 2
ico = []
for a in (-1, 1):
    for b in (-g, g):
        ico += [(0, a, b), (a, b, 0), (b, 0, a)]
ico = np.array(ico, float); ico /= np.linalg.norm(ico, axis=1)[:, None]
P = (2 * s1 / 12) * ico
print('ico sum P', P.sum(0), 'sum|P|', np.linalg.norm(P, axis=1).sum())
rows = []
for c in (0.3, 0.4, 0.45, 0.5, 0.55):
    m, Fmax, Fmin = mu_R(P, c * s1)
    rows.append({'s3_over_s1': c, 'mu_H_R': m, 'ratio_mu_over_c': m / c, 'Fmax': Fmax, 'Fmin': Fmin})
    print(rows[-1])
out['icosahedral_s1_eq_s2'] = rows
# E frame
for (S1, S2, S3) in [(1, 0.9, 0.1), (1, 1, 0.05)]:
    PE = np.array([[0, 0, S1 / 2], [0, 0, S1 / 2], [0, 0, -S2]])
    m, _, _ = mu_R(PE, S3)
    out['E_%g_%g_%g' % (S1, S2, S3)] = {'mu_H_R': m, 'ratio': m / (S3 / S1)}
    print('E', S1, S2, S3, m / (S3 / S1))
json.dump(out, open(os.path.join(HERE, 'results', 'relaxed_set.json'), 'w'), indent=1)
