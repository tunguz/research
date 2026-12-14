# PC-3461 research package

**14 December 2026 · Draft for review**

Start with the [paper](../output/pdf/PC-3461-biaxial-horizons.pdf) or its [LaTeX source](../output/pdf/PC-3461-biaxial-horizons.tex). Sections 1–6 give the sign-dependent result, local bifurcations and isometry rules. Sections 7–8 compare the perturbation spectrum and the horizon area at fixed angular momenta. The negative-sign classification is implicit. No exterior solution is claimed.

| Material | What to check |
|---|---|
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
python3 -B research/physics.py 32 48 > physics-replay.csv
python3 -B research/census.py --mesh 1152 --jobs 6 --out census-replay
python3 -B research/census_brackets.py
tectonic output/pdf/PC-3461-biaxial-horizons.tex
~~~

The bracket check uses the saved reverse sample. The two numerical replay commands write to new paths for comparison with [the charge data](physics.csv) and [the census table](census_levels.csv). Floating-point results can vary by platform. Exact calculations check consequences of the stated equations. They do not independently verify the derivation of every equation from geometry.

The review archive includes the files needed for these checks and selected background notes. Some links in the older background notes refer to the larger project. The Lean build and access-controlled original task are separate. The analytic paper stands on its own. The new spectral, area and transverse computations have not been verified in Lean.
