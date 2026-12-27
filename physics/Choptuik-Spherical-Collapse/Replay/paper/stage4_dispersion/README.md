# Dispersion and future completeness below threshold

[Read the 20-page supplement](../../output/pdf/stage4_dispersion/stage4-dispersion.pdf) · [LaTeX source](stage4-dispersion.tex) · [Review manuscript](../four_stage_review/paper.tex) · [Signed transfer supplement](../stage4_transfer/README.md)

This supplements Theorem 1.1(1) of the illustrated review manuscript at commit `4018f4be1425d0a515e81c9872af8cadaa803331`. The published paper, original certificates and referee materials are unchanged.

## Result

For a regular spherical Einstein–scalar evolution from an outgoing cone with smooth compactly supported $h=(r\psi)_r$, a single later complete cone with $\sup_r |rh_r|<1/\sqrt{8}$ suffices for future dispersion. The scalar can have a nonzero $1/r$ tail. The proof allows $h$ to have lost compact support by the weak cut.

For $a=1+t-t_w$, in half central proper time, the bounds include

$$
 |h_r|\le C(a+r)^{-3},\qquad
 |\psi|\le \frac{C}{a(a+r)},\qquad
 M_B\le Ca^{-3},\qquad
 \|g_U\|_\infty+\|b_U\|_\infty\le Ca^{-5}.
$$

For the particular family, **the application is conditional on the stated inputs**. The signed transfer and joint edge enclosures imply a complete weak cone with $\sup|rh_r|\le 7/20$ for $-3.39\cdot10^{-90}\le p<0$. The time and decay constants are for each fixed member. No smallness in a weighted norm at infinity is assumed at the weak cut.

## Review guide

| Part | Question |
| --- | --- |
| [§2. Finite cones](local.tex) | Why does control of the first radial derivative suffice for smooth continuation and a regular axis? |
| [§3. Reaching the weak cone](weak.tex) | How do the physical core, phase bins, initial taper and joint edge strips control the full exterior, including contact at the moving edge? |
| [§4. Barrier](barrier.tex) | Why is the comparison strict, and why can the outer truncations be exhausted without boundary data from infinity? |
| [§5. Decay](decay.tex) | Where is the original compact support used, and how do the powers improve from 1 to 7/3 to 3? |
| [§6. Null infinity](infinity.tex) | Why do all derivatives extend on finite intervals of cuts? How are the Bondi clock, mass and radiation flux normalized? |
| [§7. Geodesics](geodesics.tex) | How does the time vector field extend through the center and bound radial, angular and temporal speeds in affine time? |
| [§8. Spacelike data](slice.tex) | What happens to geodesics that stay before the original cone? Why does timelike completeness imply the reverse inclusion in the maximal Cauchy future? |
| [Appendix A](checks.tex) | Which calculations are exact given the enclosures? Which parts still rely on the upstream implementations? |

The general dispersion proof can be read independently of the numerical application by reading §§1–2 and 4–7. The negative Cauchy argument in §8 uses smooth Cauchy existence and the universal property of the maximal development. It proves equality of futures on this branch. It does not reprove smooth parameter dependence or all orders of spacelike asymptotic flatness, or address the reverse inclusion for the other two branches.

## Run the checks

Run from the repository root with Python 3.10 or newer. The record, contact and control checks use the standard library. The optional symbolic verification uses SymPy. The reviewed run used Python 3.12.16 and SymPy 1.14.0.

```sh
s=paper/stage4_dispersion
python3 -B -S "$s/check_cuts.py"
python3 -B -S "$s/check_strips.py"
python3 -B -S "$s/test_cuts.py" -v
python3 -B "$s/check_identities.py"
```

| Program | Observed result |
| --- | --- |
| [check_cuts.py](check_cuts.py) | All 14 closed groups, 56 predecessor applications, 112 negative paths and 42,080 logged slab visits passed, counting repeated prefix visits. The largest error divided by the guard was at most 0.647370705174. The terminal core bound was at most 0.108707046151 and the scaled derivative bound at most 0.793156633072. |
| [check_strips.py](check_strips.py) | The exact Bernstein test gave 2,119,680 strictly negative shifted ordinates on 320 boxes. The five normalized margins exceed 0.0078, 0.0170, 0.0174, 0.0177 and 0.0179 respectively. |
| [test_cuts.py](test_cuts.py) | All 24 tests passed, including 21 deliberate changes. The coefficient check rejects a first-strip margin of 0.0080. |
| [check_identities.py](check_identities.py) | Exact symbolic identities passed for the metric, reduced field equations, mass, wave transport, geodesic energy and earlier null constraint. |

The record check reads data pinned through the [evidence manifest](../../review/chain-audit/evidence.sha256) and the [strict guard trace](../stage4_transfer/strict-guards.csv.gz). The contact check constructs samples from the formulas in §3 and uses the [integer transform](../stage4_mass/check_contact.py) from the positive-branch supplement. It reads no stored contact coefficients. The symbolic checker uses no repository inputs.

The remaining numerical dependencies include the RT and linearized section data, early induction and face enclosures, nominal profile and physical response estimates, and the actual interval sweeps generating the tube bounds and joint edge flags. Summaries and recorded guard comparisons cannot verify each interior operation in those sweeps. The five-strip test proves a sign **given** the joint boxes. No full numerical rebuild was performed for this supplement.

## Build the PDF

```sh
mkdir -p output/pdf/stage4_dispersion
tectonic -X compile -o output/pdf/stage4_dispersion paper/stage4_dispersion/stage4-dispersion.tex
```

The reviewed build used the cached Tectonic bundle with `--only-cached`. The final PDF compiled without warnings and all pages were rendered for inspection.
