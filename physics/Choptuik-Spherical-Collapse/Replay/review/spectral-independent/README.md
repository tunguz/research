# Independent Stage 2 spectral certificate

**17 December 2026 · PASS_GIVEN_RT_AND_CONTINUUM_IDENTITIES**

[Certificate](certificate.json) · [Isolated build receipt](receipt.json) · [Rebuilder](rebuild.py) · [Continuum proof](continuum.md)

For the signed, fixed-duration linear return at the specified rising turn, the
circle \(|z|=0.9\) lies in the resolvent set. There are **three exterior
spectral dimensions**, counted with algebraic multiplicity. With the gauge
identities they consist of the simple gauge multipliers \(1,\rho^{-1}\) and
one simple real growing multiplier \(\mu\). For
\(m=100.15346556405219474910905\) the computation gives
\[
 |\mu-m|<3.69\times10^{-14},\qquad
 \|v-D\|_H<1.85\times10^{-17},\qquad
 |\Lambda D-1|<1.12\times10^{-15}.
\]
Here \(D\) is the prescribed physical trial in the optical chart,
\(Av=\mu v\), and \(\Lambda v=1\).
Outward rounded intervals from the certificate are

| Quantity | Lower | Upper |
|---|---:|---:|
| \(\mu\) | 100.15346556405215788852 | 100.15346556405223160970 |
| \(T/\log\mu\) | 0.37396071601257404878 | 0.37396071601257410855 |

The estimate of \(\mu\) uses only forward bounds and the independently
verified trial residual. The count and the forced resolvent estimate use a
separate inner-circle argument.

## What changed

The [Stage 2 review](../four-stage-independent-2026-12-16/agents/s2/REPORT.md)
listed six conditional numerical inputs. This directory supplies fresh
calculations for the five beyond the residual, then integrates the
[earlier independent trial proof](../trial-independent/README.md).
The mathematical equations, spaces and control identities are shared with
the [project proof](../../output/verification/reduced/continuum_spectral.md).
The calculation starts at the true phase, constructs its own comparison
operator, and proves the needed conclusions directly. The numbers for the
new comparison do not authenticate individual entries of older packets.

| Obligation | Fresh calculation | Certified result |
|---|---|---|
| Full output including the radial tail | [Spatial](spatial.md) and [continuous time](temporal.md) | Band errors below \(3.95\cdot10^{-7},1.317\cdot10^{-4},0.013718\) on degrees 0–48, 49–64, 65–80 |
| Infinite high input and whole operator | [High source](high.md) | \(\|NQ\|\le .085351774\), \(\|N\|_{L^2\to H}\le140.849448102\), \(\|N\|_{H\to H}\le172.504639202\) |
| Six twisted Green gains and contour | [Polynomial calculation](finite.md) | 78 finite interior roots, 3 exterior, full feedback below .450032 |
| Weighted finite endpoints | [Midpoint integration](evolution.md) | Both weights, 2,048 panels, 256 blocks. Maximum endpoint entry radius below \(9.75\cdot10^{-28}\) |
| Forward observations, controls and causal gains | [Finite data](finite.json) and [transfer](continuum.md) | Forward feedback below .112284, \(\|A\|_H<2009\) |
| Signed trial | [Residual](../trial-independent/certificate.json) and [normalization](../trial-independent/normalization.json) | \(\|(A-m)D\|_H<6.104\cdot10^{-16}\), both normalization allowances below \(10^{-18}\) |

The uniform high bound allows one energy estimate at every phase. The
phase-dependent integrating factor, the logarithmic norm estimate and the
short cut adjustment are all unnecessary here. The [high calculation](high.json)
also proves the optional logarithmic norm bound 0.011927694.

The three rows acting on unit low and high inputs are
\[
 R=(1946.651,496.581),\qquad
 M=\begin{pmatrix}38.836&129.413\\ .632&6.023\end{pmatrix}.
\]
They fit the existing six interface ceilings. In the anchored norm the
new estimates give
\[
 \|A^j-\mu^jv\Lambda\|\le3378(41.25)^j,\quad
 \|A^j\|\le3438\mu^j,\quad
 \sup_{|z|=.9}\|(zI-A)^{-1}\|<1.506\cdot10^8 .
\]
The rate 41.25 is a quantitative bound for powers on the complement of
the growing line. The spectral count separately puts all nongauge
spectrum other than the growing line strictly inside radius 0.9.

## Rebuild and checks

The 32-worker isolated build reproduced all six spectral and six trial
JSON reports byte-for-byte, including the final certificate. Its SHA-256 is
`ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1`.
The combined test run passed all 72 cases, including 41 spectral tests.

From the repository root, with Python 3.12, NumPy and python-flint
(the recorded run used python-flint 0.9.0), choose an unused output
directory. The multiprocess high-mode calculation uses POSIX fork.

~~~sh
.venv/bin/python -B review/spectral-independent/rebuild.py --workers 32 --out tmp/stage2-rebuild
cmp review/spectral-independent/certificate.json tmp/stage2-rebuild/certificate.json
.venv/bin/python -S -B review/spectral-independent/rational.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/spectral-independent review/trial-independent
~~~

The rebuild creates a temporary tree containing only the new calculation
scripts, selected earlier independent trial scripts, the compressed RT
dyadics, the integer anchor, the prescribed physical trial and its 645
raw polynomial candidates. For the candidates it can alternatively take
the released upstream.zip via `--archive /path/to/upstream.zip`.
No old spectral code, sample matrices, Fourier fits, Gram data, trial
reports, trajectory estimates or legacy Stage 4 kernels are staged.
The candidates are untrusted witnesses checked from their defects.
The only project data the new spectral calculations use directly are the
RT table and the anchor. The trial proof additionally uses the physical
mode and the candidates. No external data download is required.

The large arrays are regenerated scratch data. The durable records contain
the grid sizes, individual knot ceilings, file identities, bounds and
polynomial witness. The rebuilder hashes the exact code and data and
checks the ordered numerical joins. The [integer checker](rational.py)
confirms the dyadic root count and several scalar implications with only
the Python standard library. It assumes the input enclosures. Likewise
[close.py](close.py) alone uses the reported estimates. A full independent
verification runs the rebuilder.

Other checks include the changed-degree spatial calculation at 16 phases,
7,182 comparisons with the trial chart, a higher-precision high calculation
on a different mesh, and direct forward and adjoint probes of all 256
blocks. Details and separate commands are in the linked proofs. These
provide consistency checks in addition to the interval estimates.

## Scope and trust

The conclusion assumes the regular RT solution and the joint weighted
\(2^{-277}\) correction theorem with its parity and gauge conventions.
It also assumes the analytic optical and clock identities, the continuum
linearization, the smoothing property, and for the names of the two other
multipliers the gauge identities. The [transfer note](continuum.md)
derives the comparison, rank, fixed-point and power implications.
The code trusts Python, NumPy integer and binary data handling, the
standard-library decimal calculations of the trial proof, python-flint,
FLINT, Arb/Acb, and their runtime and hardware. The rebuild establishes
implementation independence from the original Stage 2 checkers. It still
shares arithmetic libraries with the project. It is a computer-assisted
proof with explicit analytic hypotheses, without formalization or external
peer review.

This review covers the reduced Stage 2 spectral claim. It leaves the
issued four-stage receipt unchanged. It does not address the legacy
Stage 4 cold rebuild failure, nonlinear dynamics, spacelike realization
or global threshold claims.
