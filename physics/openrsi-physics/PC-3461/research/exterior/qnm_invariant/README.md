# Does the non-Kerr branch add a biaxial instability?

**14 December 2026 · Global perturbations of the reflection-symmetric order-one family**

The [subsequent interval proof](../kerr_evans/README.md) establishes the growing mode at the exact Kerr seed $s=7/5$. The other Kerr sizes and deformed exteriors below retain numerical status.

We find one exponentially growing gravitational mode preserving both rotations on all three [numerical non-Kerr exteriors](../qnm/README.md). **The Kerr seed already has this mode.** The growth rates and invariant profiles vary smoothly in the samples through Kerr. We found no second growing mode in the global search. We have no proof of spectral completeness.

There is a distinct effect in the isolated throat. At $\tau=-0.10$ a third angular eigenvalue is negative while its counterpart on Kerr at equal angular momenta is positive. That changes a horizon curvature power for a particular class of initial data. All three exact non-Kerr throats tested here satisfy the angular AdS₂ bound in this symmetry sector.

![Growth rates across the order-one branch and differences relative to Kerr at equal spins](trajectory.png)

## Global frequencies

Use $(m_\psi,m_\phi)=(0,0)$ and $e^{-i\omega T}$ with $\omega=i\sigma$. Real positive $\sigma$ means exponential growth without oscillation. We fix each background's conformal metric, select the normalizable response at infinity and require a regular ingoing solution at the future extremal horizon. The outgoing exponential diverges there for growth. The boundary time $T$ uses the [unit mean lapse convention](../qnm_ingoing/README.md#time-and-rotation), in AdS units. For Kerr $s=r_+^2/L^2$. The seed has $s=7/5$ and $\sigma\simeq0.00282020$.

| $\tau$ | Non-Kerr $\sigma$ | Time for amplitude to grow by $e$ | Kerr $s$ at equal spins | Kerr $\sigma$ | Rate change |
|---:|---:|---:|---:|---:|---:|
| −0.10 | 0.00295988 | 337.85 | 1.39969434 | 0.00281745 | +5.06% |
| +0.10 | 0.00268250 | 372.79 | 1.40029854 | 0.00282289 | −4.97% |
| +0.25 | 0.00248009 | 403.21 | 1.40073306 | 0.00282680 | −12.27% |

The matched Kerr comparisons use the two angular momenta of the corresponding horizon, checked by [interval arithmetic](../qnm_throat/README.md#certified-intervals). Each exterior has its own stationary boundary source. These comparisons do not establish a preference between states in the same boundary theory. Nor can the changes in growth rate be attributed solely to horizon shape. The larger deformation has the weakest stationary and boundary conservation checks.

### Why we identify one inherited mode

- The [real growth-axis calculation](../qnm_axis/README.md) finds a sign change in the even sector and reconstructs a physical metric perturbation. At Kerr it belongs to the $j=2$ harmonic. The earlier positive-potential theorem covers $j=0$ alone. The earlier [damped modes](../qnm/damped.csv) came from a targeted search away from this very small imaginary frequency.
- [Two searches](branch_fine.csv) at ten amplitudes, including [a coarser grid](branch_coarse.csv), follow the pole using constant targets $0.0027i$ and $0.0029i$. They use different radial and angular resolutions and different trace terms. The maximum change in growth rate is $2.76\,10^{-7}$. Near zero the centered difference with step 0.01 gives $d\sigma/d\tau\simeq-0.001387$. The sampled rates decrease monotonically from $-0.10$ to $+0.25$. This does not prove monotonicity or continuation between samples.
- We computed [six intermediate exteriors](branch/) by a fresh nonlinear outward evolution using the corresponding horizons. At each amplitude we compared the angular perturbation of the Gram matrix projected off coordinate displacements with the seed signal. At eight radii the minimum normalized angular correlation exceeds 0.99976, including across Kerr. At $+0.25$ an [alternate stationary solution at degree 20](alternate.csv) changes the rate by less than $5\,10^{-11}$ on the common fine continuation grid. That comparison alone does not bound background errors.
- The selected [high-resolution modes](../qnm_axis/modes.csv) in the table above use a further grid. The [off-grid replay](../qnm_axis/audit.csv) tests the ungauged Einstein equations, trace, Lorenz condition, orbit signal, boundary response and Ward identity. The peak normalized Einstein defect is below $5\,10^{-5}$. The Ward defect reaches $1.94\,10^{-4}$ at $+0.25$. A [separate canonical energy calculation](../qnm_energy/README.md) finds a positive odd kinetic term and a negative even potential term. They cancel to relative error below $1.2\,10^{-5}$ on the final grids. The total canonical energy of a growing eigenmode should vanish. The negative direction is in the potential part.

### Separate Kerr reconstruction test

[direct_kerr.py](direct_kerr.py) tests the Kerr seed and all three matched Kerr backgrounds without the tensor wave eigenvalue pencil. We change to $u=1-\sqrt{s/x}$ and use the corotating advance time normalized at infinity. With $w=1-u$, $b=1+2s$, $\eta=d\psi+\mu\,d\phi/2$ and $\Omega_H=\sqrt{1+1/(2s)}$, the compactified Kerr metric is
$$
 w^2 g=\tfrac12(1-w^2)^2dv^2+
 \frac{2\sqrt{s}}{\sqrt{1+bw^4}}\,dv\,du+
 2s\Omega_H(1-w^4)\,dv\,\eta+
 s(1+bw^4)\eta^2+
 \frac s4\left(\frac{d\mu^2}{1-\mu^2}+(1-\mu^2)d\phi^2\right).
$$
At fixed growth rate take all 15 components of $\delta\mathrm{Ric}+4h$, five Lorenz rows and the trace as a rectangular system. The [coordinate Ricci variation](../qnm_alternate/filter_mode.py) used for the independent residual check is the actual operator here. It includes the first and second time derivatives with factors $\sigma$ and $\sigma^2$. We share the tensor harmonics and background conventions with the other solver. At Kerr the angular representations decouple. At a generic latitude the three harmonic factors of spins zero, one and two are nonzero, so the projected equations can be checked there. Repeating at a second latitude changes the weighting.

Expand $h=w^2 H$ with independent Chebyshev polynomials per panel. Use more sample rows than coefficients, including $u=0$ and excluding $u=1$. Express each polynomial in terms of endpoint values, slopes and bubbles. QR eliminates the bubbles in least squares. The remaining endpoint unknowns enforce value and slope continuity exactly. Search for a dip of the smallest singular value over $0.0025<\sigma<0.00315$. At the seed, order 21 gives $0.002820201640$ with minimum $4.3\,10^{-13}$ and next singular value $7.9\,10^{-5}$. The independently assembled [square determinant](../qnm_axis/modes.csv) gives $0.002820201411$. Their discrepancy is below $2.3\,10^{-10}$. See [the direct tests](matched.csv) for lower resolutions and the spin-matched rates. The absolute singular values depend on the row and column units.

## Search for additional frequencies

The [energy argument](../qnm_energy/README.md) explains why an exponentially growing biaxial separated mode must have real growth rate on an exact circular exterior satisfying the specified regularity, gauge and end assumptions. These hypotheses remain conditional for the numerical backgrounds. We also searched at complex growth rates.

**Positive real axis.** The [two real determinant surveys](../qnm_axis/README.md#growth-axis-search) sample $0.001\le\sigma\le50$ through $j=7$ and $j=9$, with an additional dense spectrum check. Each finds the even mode and no additional sign change. A sign scan alone can miss pairs and zeros of even multiplicity.

**Complex annuli.** Write $p=-i\omega$, so growth is in $\operatorname{Re}p>0$. For a fixed grid in each reflection sector, [count.py](count.py) evaluates the determinant of the full discretized reduced equations, including every eliminated interior pivot and the interface determinant. The latter is block tridiagonal. We rescale covariant components separately in each panel, applying the exact change of basis at interfaces. This changes the determinant only by a factor independent of $p$.

We follow the phase of the deformed determinant divided by the Kerr determinant around a right half-annulus. The argument principle would give the difference of zero counts, with multiplicity, if the continuous phase were known and the contour free of zeros. The matrices are real at real $p$. Hence we use the upper half of the contour from positive real outer radius to positive real inner radius and divide the phase increment by $\pi$. We sum principal phase increments between samples and repeat on every other sample. These finite sums cannot certify the absence of phase aliasing.

| Angular cutoff, even / odd | Panel order | Ranges of $\lvert p\rvert$ | Observed change from Kerr |
|---|---:|---|---|
| [4](ring4.csv) / [5](ring5.csv) | 9 | $10^{-5}$ to $10^{-3}$, $10^{-3}$ to $0.1$, $0.1$ to $10$ | 0 in all 18 comparisons |
| [6](ring6.csv) / [7](ring7.csv) | 10 | Same three ranges, changed radial scale, trace term and background resolution | 0 in all 18 comparisons |
| [4](stable4.csv) / [5](stable5.csv) | 10 | Three decades from $10^{-8}$ to $10^{-5}$ | 0 in the 18 deformed comparisons, exploratory |

The main 36 comparisons have maximum sampled phase increment below 0.37 radians and agree on the subsampled contours. On Kerr we independently count each angular block by direct eigenvalues of the finite pencil. [Order 9](reference9.csv) and [order 10](reference10.csv) find just one growing root in the middle band at $j=2$. We used an equilibrated generalized Schur solve for the ill-conditioned $j=0,1$ blocks in the two low bands. Product checks on the reference eigenvalues against the determinant ratios have relative errors up to 1.5%. These grids suffice for a search. They shift the individual rate appreciably and were not used for the physical frequencies above.

As a positive control we split the middle band across the moving pole. [The measured count differences](stagger.csv) are $(+1,-1,0)$ for positive amplitudes and $(0,-1,+1)$ for negative amplitude, exactly the changes expected when the pole moves across the two chosen boundaries. This tests the sensitivity of the relative count. Equal counts alone cannot distinguish a disappearing Kerr pole replaced by a different pole. The profiles and continuation were checked for this reason.

**Low-frequency warning.** An initial [odd-sector sweep](slow5.csv) gave a relative count of $-4$ below $10^{-7}$ for all three backgrounds. The original Kerr evaluation forms $w^2(x-s)$ by subtraction of nearly equal numbers. [near_zero.py](near_zero.py) integrates the small difference from its horizon value and factors the difference of squares. Comparing the original Kerr determinant with this regularized version itself gives $+4$ in the same window, while comparison to each non-Kerr exterior then gives zero. The row labelled zero amplitude in the stable tables is this Kerr-to-Kerr diagnostic. We regard the discrepant count as a numerical artifact. We make no absolute count claim below $10^{-5}$. No interval in this scan supplies a continuum exclusion. Higher angular orders, unresolved scales and the extremal zero-frequency limit remain open.

## A change confined to the throat calculation

The [angular certificate](../qnm_throat/README.md) combines interval arithmetic with a high-angular-order estimate for the three exact near-horizon solutions. It finds three low eigenvalues and bounds all remaining invariant angular eigenvalues below by 0.20. The lowest is above $-0.244$ in each case. At $-0.10$ the third is $-0.00014350\pm10^{-7}$ compared to $+0.00014198\pm10^{-7}$ at matched Kerr. The signs switch in the opposite direction at both positive amplitudes. For specific fast-falloff data on the isolated throat this gives a third channel of very slow power-law growth of horizon curvature at negative amplitude. It does not imply an additional exponential instability of a whole exterior.

This coexistence of a global growing mode and a throat spectrum above the Breitenlohner–Freedman bound is compatible with the direction of [Durkee and Reall's conjecture](https://arxiv.org/pdf/1012.4805#page=18). They propose a sufficient condition for instability. The [literature notes](../qnm_energy/README.md#compatibility-with-earlier-stability-work) discuss the limitations of previous numerical surveys. These results are unrefereed and outside Lean. The angular certificate concerns the throat alone. The global instability evidence relies on numerical exteriors and perturbations.

## Reproduction

Use the [global solver dependencies](../qnm/README.md#reproduction), plus python-flint for the angular proof. Run each script as a separate Python process, with assertions on. From this directory the short checks are

~~~sh
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B verify.py
python3 -B ../qnm_axis/verify.py
python3 -B ../qnm_energy/check.py
python3 -B ../qnm_throat/derive.py
python3 -B ../qnm_throat/certify.py
~~~

The first script checks the complex determinant against direct LU of the uncondensed system, compares the two Kerr metric evaluators, verifies consistency of the tables, and repeats the independent Kerr minimization. See the [mode reconstruction](../qnm_axis/README.md#reproduction) and [canonical integrals](../qnm_energy/README.md) for the underlying calculations. These commands regenerate the local tables and figure, replacing the files named on the right.

~~~sh
python3 -B sample_branch.py -.05 -.01 .01 .05 .15 .20
python3 -B continuation.py > branch_coarse.csv
python3 -B continuation.py --fine > branch_fine.csv
python3 -B continuation.py --fine --alternate > alternate.csv
python3 -B direct_kerr.py > matched.csv
python3 -B baseline.py 9 > reference9.csv
python3 -B baseline.py 10 > reference10.csv
for j in 4 5 6 7
do
    python3 -B contours.py "$j" > "ring$j.csv"
done
for j in 4 5
do
    python3 -B slow.py "$j" > "slow$j.csv"
    python3 -B near_zero.py "$j" 10 > "stable$j.csv"
done
python3 -B stagger.py > stagger.csv
python3 -B verify.py
python3 -B plot.py
~~~

The continuation tables record the sampled compact background Einstein error in **bg_error**. The maximum is $1.57\,10^{-5}$ at $+0.25$. The **ein** column gives the linearized residual relative to peak perturbation amplitude. In the contour tables **turn** is the sampled relative count, **coarse** uses every other point, **largest** is the maximum phase increment in radians, and **dl** is the largest change in log modulus. Columns **lo** and **hi** of those tables bound sampled log moduli. Only the reference tables use those two column names for radii.
