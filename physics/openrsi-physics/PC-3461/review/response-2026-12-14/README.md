# PC-3461 review response and verification record

**Review of 14 December 2026, updated 15 December 2026.**

The [current manuscript](../../output/pdf/PC-3461-biaxial-horizons.pdf) and [LaTeX source](../../output/pdf/PC-3461-biaxial-horizons.tex) incorporate the corrections below. The [14 December review PDF](../../output/pdf/PC-3461-biaxial-horizons-revision.pdf) and [its source](../../output/pdf/PC-3461-biaxial-horizons-revision.tex) preserve the version examined here. The 13-page draft in [PR 4](https://github.com/tunguz/research/pull/4) is superseded. The manuscript remains anonymous and unrefereed.

## Main correction

The original abstract overstated the area comparison. Write \(u=G'(0)\), \(\tau=G'''(0)/G(0)\) in the normalized order-zero family. At each point compare with the unique extremal Kerr–AdS throat of the **same two spins**. The matched spins can vary along a path.

For \(u=\alpha\tau\), the leading relative area difference is
\[
 \frac{A_H}{A_K}-1
 =\left(\frac{3683}{1805895000}-\frac{13\alpha}{123750}\right)\tau^4+O(\tau^6).
\]
The leading coefficient vanishes at \(\alpha=40513/2086812\). No sign at that specific slope follows from the quartic term alone. At \(\alpha=0\) it is positive and at \(\alpha=0.03\) it is negative. The equal-spin curve has \(u=-3\tau/140+O(\tau^3)\) and positive coefficient \(53269/12415528125\). Equation (8.5) gives a separate expansion for the location of the matched Kerr solution relative to its tilted resonance. The review's positive value of \(\sigma/\tau^2\) on the original path is recovered as \(181543/16891875\). At \(\alpha=0.01\) this coefficient has become negative while the area coefficient is still positive.

[The exact calculation](area_sign.py) solves the undifferentiated equation by polynomial coefficient matching through degree five, keeps the slope symbolic and integrates the Komar densities directly. [The numerical calculation](area_numerical.py) uses the original independent collocation solver with modified slope data and matches both spins. Its [six samples](numerical.txt) approach the predicted coefficients. See [the exact outputs](exact.txt). These are local calculations near one seed. No stability claim or assertion along the entire bifurcation curve follows.

## Other review findings

- The [historical notes patch](notes.patch) attributes [Symmetries of extremal horizons](https://arxiv.org/abs/2512.10200) to Alex Colling and uses [Durkee and Reall (B.8)](https://arxiv.org/pdf/1012.4805#page=30) for the normalization. It also corrects the entropy and exterior summaries. The [literature review](../../research/literature.md) and [physics note](../../research/physics.md) now incorporate these corrections. The patch records the proposed edits against the earlier files.
- The determinants in the follow-up agree for a structural reason. [Symbolic block reduction](block_check.py) verifies similarity of the homogeneous five-component transverse matrix \(T\) and \((M-2aI)/8\) for \(\kappa\ge2\), with \(a=4+12X\). At order 49 the transverse kernel and the bifurcation occur at different harmonics. Appendix A compares the two operators. The algebra does not supply metric reconstruction, a perturbation spectrum on the new family, or an exterior.
- [The sample check](sample_brackets.py) reproduced the stratified sample indices and checked every row against the published [table](../../research/census_roots.csv.gz). All 120 rounded input triples were reconciled with the printed follow-up sample. The row numbers in [the result](sample_brackets.csv) start at one after the CSV header. None of the sampled rows belonged to the 40 earlier reverse-check discrepancies.
- Keeping \(g,K\) at their exact binary64 values and centering \(p\) at the sum of its high and low words gave opposite open-side tests for \(p\pm10^{-20}\) in all 120 cases, including the 28 unresolved in double precision. The run used 64,398 verified Taylor steps. The initial amplitude is strictly increasing in \(p\) on the admissible domain, so matching nonzero endpoint signs persist across each bracket. Existence in each bracket uses the [open-side partition](../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order). This uses the project's interval routines. It does not prove uniqueness, exclude unsampled profiles or constitute another census.

## Internal review record

This record was reconstructed from the session messages. The earlier referee pass was an internal AI-agent reading. No external expert has reviewed the draft through this process. The agent checked the angular-integral derivative, fixed-spin Kerr Jacobian, some Taylor and harmonic calculations, and identified wording issues about multiple roots, nonzero boosts, endpoint regularity and the flat-limit crossing. The agent also identified the order-49 kernel. The 13-page draft incorporated these points. Neither that review nor the subsequent spot-checks establish priority or journal-level peer review.

The 15-page revision adds the tilted order-zero calculation and spectral comparison. They are written and symbolic arguments outside Lean. The calculations in this review did not address the non-affine perturbation spectrum or the connectivity question. Later work on perturbations is recorded in the [research guide](../../research/README.md).

## Replay

Use the Python environment described in the [research guide](../../research/README.md) with assertions enabled. Run from the PC-3461 root.

~~~sh
python3 -B review/response-2026-12-14/area_sign.py
python3 -B review/response-2026-12-14/block_check.py
python3 -B review/response-2026-12-14/area_numerical.py
python3 -B review/response-2026-12-14/sample_brackets.py
tectonic output/pdf/PC-3461-biaxial-horizons.tex
~~~

The scripts read the published project files and do not require the local follow-up review folder. The sample check rewrites its CSV in this directory.
