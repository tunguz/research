# PC-3461 research package

**15 December 2026 · Local research drafts**

Start with the [paper](../output/pdf/PC-3461-biaxial-horizons.pdf) or its [LaTeX source](../output/pdf/PC-3461-biaxial-horizons.tex). Sections 1–6 give the sign-dependent result, local bifurcations and isometry rules. Sections 7–8 compare the perturbation spectrum and the horizon area at fixed angular momenta. At order zero, the equal-spin curve and the slice $G'(0)=0$ both have an area excess near the seed. Other nearby solutions have a deficit. See the [calculation and review record](../review/response-2026-12-14/README.md). This leaves stability open. The negative-sign classification is implicit. No exterior solution is claimed in this paper.

For the independent Kerr result, see the [short note](../output/pdf/PC-3461-Kerr-instability.pdf), [TeX](../output/pdf/PC-3461-Kerr-instability.tex) and [literature review](exterior/kerr_evans/literature.md). Earlier work covers instability without fixing this harmonic. The specific result here is an exponentially growing neutral mode with a certified rate. Priority for that result is unconfirmed.

| Material | What to check |
|---|---|
| [Intrinsic positive-Λ reduction](../lean/POSITIVE_GLOBAL.md) | Static alternative, lens model, free-orbit pullback, and both directions of the local isometry test for horizon pairs. |
| [Second search for detached families](detached/README.md) | Numerical sweeps at orders 0–5 and the [computer-assisted order-zero proof](../ORDER_ZERO_CONNECTIVITY.md). For every \(0<K<K_0\), each sign gives one arc approaching Kerr at fixed \(K\). See also the [partial Lean verification](../lean/ZERO_CONE.md). |
| [Order one](detached/positive_orders/README.md) and [reflection symmetry](detached/positive_orders/symmetric.md) | Order-one angular counts at all levels for [positive](detached/positive_orders/sections.md) and [negative](detached/positive_orders/negative.md) signs. Complete counts for reflection-fixed profiles at orders 1, 3, 5, 7 and 9. |
| [Order two](detached/order_two/README.md) | One open arc per sign on \(0<K<K_2\). The [negative inward proof](detached/order_two/axis.md) and [positive inward proof](detached/order_two/pos_flux.md) with the [first-zero comparison](detached/order_two/pinch.md) exclude all detached components. |
| [Order three](detached/order_three/README.md) | One open arc per sign on \(0<K<K_3\) with free ratio. The [last 43 squares](detached/order_three/next43.md), [middle-zero proof](detached/order_three/middle.md) and upper bands exclude all detached components at this order. |
| Order-zero prescribed slopes | [All levels](detached/zero_strip.md) for \(7/25\le k_R/k_L\le25/7\). [Every ratio](detached/slope_counts/local.md) from \(K_0/4\) upwards and [near zero](detached/zero_faces.md). [Calculator](detached/zero_ratio.md) and [Lean estimates](../lean/ZERO_SLOPE.md). |
| [Kerr instability proof](exterior/kerr_evans/README.md) | A growing biaxial mode on the exact extremal equal-spin Kerr–AdS₅ seed at $s=7/5$. Includes a [Lean proof in exterior and endpoint charts](../lean/EVANS.md), [independent shooting](exterior/kerr_master/README.md) and a [negative-energy certificate](exterior/kerr_variation/README.md). |
| [Biaxial instability search](exterior/qnm_invariant/README.md) | Numerical evidence for continuation to three non-Kerr exteriors. Includes a matched-spin comparison, complex frequency counts and a [separate angular certificate](exterior/qnm_throat/README.md). |
| [Global gravitational modes](exterior/qnm/README.md) | Numerical growing rotating modes and damped biaxial modes with a fixed conformal metric and an ingoing extremal horizon. Includes [Kerr controls](exterior/qnm_kerr/charged.md) and gauge checks. |
| [Finite-amplitude numerical exteriors](exterior/finite/README.md) | Matched horizon and outer metrics, tests of the nonlinear boundary data and two independent radial continuations. |
| [Fixed-source perturbations](exterior/fixedsource/README.md) | Stationary linearized matching and a [short-time gravitational pulse](exterior/finite/pulse.md). |
| [Deformed conformal boundary](exterior/driven/README.md) | A formal exterior at three seeds, the required boundary geometry and quadratic rotation on the first two branches. Matching both spins still leaves different applied sources. |
| [The small eigenvalue relative to zero](spectrum/zero_sign/README.md) | A local three-horizon comparison, an exact relation between a zero mode and the spin map, and a [408-point sign map](spectrum/zero_sign/map.png). |
| [Direct gravitational spectra](spectrum/README.md) | Two interval-certified non-Kerr violations of the effective AdS₂ bound, matched-spin Kerr comparisons, exact local shifts, and a numerical Fourier scan. These results are separate from the draft. |
| [Metric reconstruction](reconstruction/README.md) | Smooth gravitational packets, negative canonical energy, and growth for special data under a specified reflecting end condition. Includes independent linearized Einstein checks. |
| [AdS exteriors](exterior/README.md) | Exact boundary obstruction to smooth transverse branches through equal-spin Kerr, a stronger result at three seeds, and local radial expansions for two finite examples. Global existence remains open. |
| [Nonlinear exterior matching](exterior/nonlinear/README.md) | Both finite-amplitude candidates have persistent jumps in normal derivatives at the join to the computed round-boundary exterior. Includes fields, data and independent checks. |
| [Additional exterior branches](exterior/nonlinear/branches/README.md) | Three numerical roots at a common cut for each profile. None joins smoothly. Includes a conditional obstruction for restricted frame dragging and a near-Kerr estimate. |
| [Degree-four scalar obstruction](exterior/nonlinear/branches/degree4/README.md) | Both rotations allowed. A sign theorem near Kerr, finite-amplitude tests on the joining surface and a short normal slab, and a limitation of boundary-only arguments. |
| [Literature review](literature.md) | The prior polynomial result, the precise conjecture, and the spectral correspondence. Priority remains unconfirmed. |
| [Physical calculations](physics.md) | Exact Taylor comparisons for orders 0–5, numerical examples and the separate linear transverse test through order 48. At order 49 the inverse used in that test fails. |
| [Interactive atlas](census.html) and [methods](census.md) | Open the HTML locally. There are 39 sampled angular levels. The 33,912 plotted points are numerical candidates for ordered profiles. The finite search makes no global inference. |
| [Selected checks](checks.txt) | Local run output for the symbolic tests, full numerical census and interval follow-up on the 40 difficult cases. |

## Reproduce

Run from the PC-3461 root. The checks used Python 3.9.6 with SymPy 1.14.0, NumPy 2.0.2, mpmath 1.3.0 and python-flint 0.6.0. Use a C++17 compiler for the census and a TeX installation such as Tectonic for the paper. Leave Python assertions enabled. The HTML contains its own data. The scripts below run offline once dependencies are present.

~~~sh
python3 -B research/durkee_reall.py
python3 -B research/physics_series.py
python3 -B research/charge_audit.py
python3 -B research/physics_transverse.py
python3 -B review/response-2026-12-14/area_sign.py
python3 -B review/response-2026-12-14/block_check.py
python3 -B research/physics.py 32 48 > physics-replay.csv
python3 -B research/census.py --mesh 1152 --jobs 6 --out census-replay
python3 -B research/census_brackets.py
python3 -B research/detached/search.py --jobs 8
tectonic output/pdf/PC-3461-biaxial-horizons.tex
~~~

The bracket check uses the saved reverse sample. The two numerical replay commands write to new paths for comparison with [the charge data](physics.csv) and [the census table](census_levels.csv). Floating-point results can vary by platform. Exact calculations check consequences of the stated equations. They do not independently verify the derivation of every equation from geometry.

The [review archive](../output/PC-3461-review.zip) contains the main horizon paper, scripts for these checks and selected background notes. Run `python3 -B research/package_review.py` from the full checkout to rebuild it. The separate Kerr paper, the broader project, Lean builds and access-controlled task files are outside the archive. Some links in these notes refer to that larger project.

For the separate Kerr checks, follow the [Lean proof guide](../lean/EVANS.md). The [exterior theorem](../lean/EvansKerrInstability.lean) includes matching, field equations, the gauge exclusion and both endpoint conditions. The [throat calculation](../lean/KerrThroatBF.lean) checks the algebra of the stated angular equations at one size. The tilted area calculation, transverse test and numerical scans remain outside Lean.
