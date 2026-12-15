# A slowly growing biaxial mode on Kerr and three deformed exteriors

The [independent continuum proof](../kerr_evans/README.md) now establishes a growing biaxial mode at $s=7/5$ on Kerr. The survey and reconstructed profiles below are numerical.

**Numerical result, 14 December 2026.** The earlier [global spectrum](../qnm/README.md) sampled damped modes invariant under both rotations. A search on the positive growth axis finds a growing mode preserving both rotations **already on the Kerr control**. It occurs in the even reflection sector and at angular degree $j=2$ on Kerr. It consequently lies outside the [positive-potential homogeneous Kerr sector](../qnm_kerr/README.md), which has $j=0$.

On all three deformed exterior candidates we find a growing mode with a very similar angular profile. The evidence favors continuation of the Kerr instability. We found no clear second instability in this test. A finite search cannot establish that none exists.

| Background | Growth $\sigma$ | Time to multiply by $e$ | Horizon angular overlap with Kerr | Einstein residual | Ward residual |
|---|---:|---:|---:|---:|---:|
| Kerr $s=7/5$ | 0.00282020 | 354.58 | 1 | 2.0e−5 | 6.2e−10 |
| $\tau=+0.10$ | 0.00268250 | 372.79 | 0.99999863 | 4.9e−5 | 3.6e−7 |
| $\tau=-0.10$ | 0.00295988 | 337.85 | 0.99999864 | 1.4e−5 | 1.7e−6 |
| $\tau=+0.25$ | 0.00248009 | 403.21 | 0.99999142 | 1.3e−5 | 1.9e−4 |

Frequencies are $\omega=i\sigma$ for $e^{-i\omega T}$ and $m_\psi=m_\phi=0$. These are nonoscillatory candidates. Each calculation fixes its own conformal source. Different backgrounds have different boundary metrics and generally different charges. The control is the equal-spin bifurcation seed. A comparison at matched spin would be a different experiment.

[Mode table](modes.csv) · [Independent residual replay](audit.csv) · [Second eigensolver](arpack_check.csv) · [Angular overlaps](overlap.csv)

## Growth-axis search

We use the [same tensor equations, regular angular harmonics and normalizable falloff](../qnm/README.md#how-the-modes-were-obtained) as in the global search. The time conversion in [the ingoing chart](../qnm_ingoing/README.md) gives a real exponential $e^{C\sigma v}$. For positive growth the leading outgoing factor $e^{2C\sigma\Gamma/\rho}$ diverges. We impose the finite ingoing rows at $z=0$ on the real radial axis. Small growth rates require many samples close to this irregular endpoint. For example, a single 50-point Radau panel produced spurious positive roots even in the homogeneous Kerr sector.

[axis.py](axis.py) assembles a real matrix $P(\sigma)=A+\sigma B$. The unknowns are all retained tensor amplitudes at all radii, counting a shared endpoint only once. Continuity of the first derivatives across panel boundaries supplies the interface equations. Eliminate the panel interiors to form the matrix $W$ of derivative mismatches at the interfaces. The determinant we track is
$$
 \det P=\det W\prod_i\det P_{ii},
$$
where $P_{ii}$ are interior blocks. This includes all local elimination factors, so a pole in the interface representation alone need not produce a sign change. We accumulate signs and log absolute values by pivoted LU.

[flow.py](flow.py) samples 25 geometrically spaced rates from 0.001 to 0.005 and 129 from 0.005 to 50, sharing one endpoint. Two grids give 4,590 determinant evaluations in total. The [coarser grid](flow_coarse_summary.csv) uses 8 points per panel, three more at infinity and degrees through 7. The [second grid](flow_fine_summary.csv) uses 11 points per panel, three more at infinity, degrees through 9, another radial scale and an extra trace term that vanishes on traceless data. Kerr degrees are tested separately, the non-Kerr degrees together within each parity. Both grids give one sign change for Kerr $j=2$ and for each deformed even sector. Neither finds a further sign change. For $\sigma\ge0.005$ all observed second differences of $\log|\det P|$ on the log-spaced mesh are positive, and absolute fourth differences stay below 0.018. These are smoothness diagnostics. Sign changes can miss even-multiplicity zeros and closely spaced pairs.

As a check for missed crossings, [qr.py](qr.py) computes the full discrete spectrum on the coarse grid by real QR applied to
$$
 X=(A+s_*B)^{-1}B,\qquad s_*=0.2 .
$$
A nonzero eigenvalue $\mu$ of $X$ gives $\sigma=s_*-1/\mu$. We count eigenvalues with real part in $[0.001,50]$ and $|\operatorname{Im}\sigma|<10^{-7}$. [The counts and locations](qr.csv) agree with the sign changes. The coarse rates can miss the refined values by 15 percent. This pencil is nonnormal and the transformation is sensitive to roundoff near zero $\mu$. In preliminary tests shifts very near zero and large shifts gave inconsistent extra roots. We use QR only to cross-check the sign survey. No count of continuum modes is inferred.

## Reconstruction and physical checks

[modes.py](modes.py) refines each positive rate by a scalar root solve on the real determinant. We divide by a positive exponential with log linear between the bracket ends. The refined brackets use previous numerical estimates. We extract a right singular vector of the scaled mismatch matrix, recover the panel interiors and undo the tensor scalings. The saved calculations have 13 radial panels and 226 distinct nodes extending down to a first panel of width 0.000065. Deformed angular degrees run through 14. The [intermediate refinement](modes_coarse.csv) differs in radial scale and mesh, angular cutoff, trace term and, when available, background degree.

[arpack_check.py](arpack_check.py) instead solves the generalized pencil by complex shifted inverse Arnoldi with a different partition, scalar trace term, tensor scaling and angular truncation. At $\tau=\pm0.10$ the two runs also use different stationary background degrees, 28 and 20. For $\tau=0.25$ they share the less accurate degree-16 background. The maximum difference between the two spectral calculations is $7.4\,10^{-10}$ in frequency. Fixing just one complex multiplier by normalizing the boundary stress, the resulting metric perturbations agree within $6.5\,10^{-7}$ in peak frame norm on the horizon and on the inner and outer samples. The implementations share the wave operator and background construction.

The [independent coordinate residual test](../qnm_ingoing/charged_check.py) rebuilds all 15 components of $\delta\mathrm{Ric}+4h$ at 13 shifted points per panel, plus the horizon, and 43 angles. The table uses the maximum positive frame norm divided by the peak perturbation norm. The Ward test divides the divergence by the peak normalizable stress. Across the four saved modes the Lorenz residual is below $3.9\,10^{-11}$ and the trace below $3.3\,10^{-14}$. The peak metric is concentrated near the horizon. On a separate outer mesh $0.08\le z\le0.98$ with its **own** normalization, the Einstein residual is below $1.1\,10^{-7}$ in [modes.csv](modes.csv). The Ward residual is appreciably larger at $\tau=0.25$. All of these are sampled numerical tests.

For an additional [physical signal](../qnm_alternate/README.md), let $G$ be the background Gram matrix of the two rotational Killing fields. In this angular Fourier sector a pure gauge variation of $G$ belongs pointwise to the span of its two spatial derivatives. In an orthonormal basis for $G$, identify a symmetric matrix with $(h_{11},\sqrt2 h_{12},h_{22})$. [compare.py](compare.py) projects onto the unit normal to the two transformed derivatives and compares the resulting scalar functions between backgrounds. The normalized absolute $L^2(d\mu)$ overlap at the horizon, in the common near-horizon volume coordinate, is above 0.99999. At eight fixed compact radii it stays above 0.99976 using the assigned chart. This is evidence for identifying the same mode. It does not prove continuous tracking or equality of boundary sources.

The search does not exclude oscillatory instabilities, other angular degrees, roots approaching the extremal cut, multiple nearby poles, or instabilities outside the indicated range. No rigorous spectral enclosure or existence theorem for the numerical exteriors follows from this calculation.

## Reproduction

Use the dependencies of the [global solver](../qnm/README.md#reproduction). In this directory, the first command below replays all saved tensors and checks the sign and QR tables. It also tests the elimination code against explicit dense matrices on a small example. The second command regenerates the overlap table.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B verify.py
python3 -B compare.py
~~~

The following commands regenerate the larger calculations and replace the corresponding files.

~~~sh
python3 -B flow.py
python3 -B flow.py --fine
python3 -B qr.py
python3 -B modes.py --coarse > modes_coarse.csv
python3 -B modes.py > modes.csv
python3 -B arpack_check.py
python3 -B compare.py
python3 -B verify.py
~~~

To sample an archived perturbation in this directory, import the sibling loader after the path setup in axis.py.

~~~python
from axis import HERE
from sweep import read
m = read(HERE / 'axis_0.1.npz')
print(m.om)
h, dh, ddh = m.jet([0., 0.0003, 0.1, 0.9], [-0.6, 0., 0.6])
~~~
