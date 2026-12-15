# Independent check of the perturbation, reconstruction and exterior packages

**14 December 2026, third pass.** Covers everything added after the [follow-up review](../independent-2026-12-14-followup/README.md): the [review response](../response-2026-12-14/README.md) with the 15-page manuscript revision, and the new folders [spectrum](../../research/spectrum/README.md), [reconstruction](../../research/reconstruction/README.md) and [exterior](../../research/exterior/README.md) (with its `nonlinear`, `branches` and `degree4` subfolders). At the time of this check none of that material was committed: 170 new files and one modified file (`research/README.md`) exist only in the working folder.

## What I recomputed myself

The operator in [dr_operator.py](dr_operator.py) is derived by SymPy from the coordinate metric of the horizon section and from the printed formula (2.20) of [Durkee and Reall](https://arxiv.org/abs/1012.4805). It shares no code or hand-derived connection with `research/spectrum`. Backgrounds come from my own collocation solver in [the first review](../independent-2026-12-14/branch_check.py).

| Claim | Source value | My value | Script |
|---|---|---|---|
| Validation: torus-invariant spectrum on homogeneous (Kerr) sections equals Durkee–Reall (B.58) | — | 20 lowest eigenvalues agree to 1.5e-12 at two sizes | [bf_check.py](bf_check.py) |
| Order-one horizon τ = −6, lowest eigenvalue in sector (0,0) | −0.250467180644 | −0.250467180644 | same |
| Order-one horizon τ = +4, lowest eigenvalue in sector (2,−2) | −0.250789084149 | −0.250789084149 | same |
| τ = +4, sector (0,0) | −0.237939332686 | −0.237939332686 | same |
| Backgrounds: K, area, spin at τ = −6 | 0.0381073531370, 3.48227934034, 10.35771131771 | identical digits | same |
| Kerr throat with the same spins, τ = −6: m, eigenvalue, area change | 0.26802678662712, −0.240830975822, +7.692 ppm | 0.26802678662712, −0.240830975822, +7.6921 ppm | [shift_check.py](shift_check.py) |
| Same for τ = +4 | 0.26947633363258, −0.243311196531, −0.296 ppm | 0.26947633363258, −0.243311196531, −0.2964 ppm | same |
| Crossings of the bound on the order-one family | τ ≈ −5.631808 and 3.618671 | −5.631808 and 3.618671 | same |
| Eigenvalue that vanishes at the n = 0 seed, on the branch with slope a | (910a/5973 − 1033847/205459254) τ² | −5.0317e-3 τ² at a = 0 (formula −5.0319e-3), −3.5082e-3 at a = 0.01 (−3.5084e-3) | same |
| Same eigenvalue on Kerr with the same two spins | (1003/1135134 − 910a/5973) τ² | +8.8361e-4 at a = 0, −6.3998e-4 at a = 0.01 | same |
| n = 1 seed: ±(4050/2887027) τ on branch and Kerr | ±1.4028e-3 τ | mean of τ = ±0.2: 1.4029e-3 and −1.4029e-3 | same |
| Tilted area formula of the revision, (3683/1805895000 − 13a/123750) τ⁴ | 2.03943e-6, 9.88927e-7 | 2.0395e-6 at a = 0, 9.8893e-7 at a = 0.01 (τ = 0.05) | same |
| Horizon exponents of the stationary exterior problem (`matching.md` §4) | roots of t·A(t)·B(t), t = p(p+1) | equal to the five (B.58) eigenvalues for κ = n+3 at X = s, to 1e-14, for n = 0…7 | [indicial_check.py](indicial_check.py) |

The last row links two calculations that share nothing: the reduction of the full Kerr–AdS exterior in Maison variables, and the near-horizon matrix typed from the paper. It confirms the horizon end of the exterior system. It does not test the boundary coefficient.

## Replays of the package's own scripts

Run on a copy of the folder, with Python 3.13, SymPy 1.14, NumPy 2.5, SciPy 1.18, mpmath 1.3 and python-flint 0.9 (the package used flint 0.6). All exit cleanly with their assertions on.

| Script | Result |
|---|---|
| `review/response-2026-12-14/area_sign.py`, `block_check.py`, `area_numerical.py`, `sample_brackets.py` | outputs identical to `exact.txt` and `numerical.txt`; 120 brackets, 64,398 verified steps |
| `research/spectrum/verify.py`, `transverse_shift.py` | PASS; Rayleigh upper bounds −0.2504572 and −0.2507874 |
| `research/reconstruction/verify.py` | PASS |
| `research/exterior/verify.py` (nine programs, including `bulk_check.py`) | PASS |
| `research/exterior/nonlinear/audit.py`, `verify.py` (stored fields, no new solves) | PASS; equatorial jumps −0.13774547 and +0.07940434 |
| `research/exterior/nonlinear/branches/verify.py`, `degree4/verify.py` (no `--solve`) | PASS |

## Reading of the results

1. **The two violations of the effective bound are real and small.** The margins are 4.7e-4 and 7.9e-4. On Kerr itself the same harmonic (κ = 3) dips below −1/4 for 11/7 < X < 1.943 and never by more than 0.002 (minimum −0.251957 at X ≈ 1.74; table at the end of [indicial_check_replay.txt](indicial_check_replay.txt)). The same-spin Kerr throats at X ≈ 1.37 and 1.41 sit at −0.241 and −0.243. So the non-Kerr deformation moves an eigenvalue that is already within 4% of the bound across it. It is a shift of an onset that Kerr reaches at 12% larger X, in the same shallow window.
2. **The negative-energy packets are correspondingly wide.** With β = √(−λ − 1/4) ≈ 0.022 and 0.028, the packet of `energy.md` has support e^−81 ≤ z ≤ e^81, about 70 orders of magnitude in radius. That is forced: one half-oscillation takes π/β ≈ 110–145 e-folds. The construction is mathematically sound as far as I checked (the energy quotient λ + 1/4 + ‖w′‖²/‖w‖² follows from one integration by parts, and gives −8.2e-5 and −4.0e-4 with the plain cosine), but any actual throat of finite extent would not see it.
3. **The sign relative to zero is the more informative number.** A stationary deformation scales like ρ^p with p(p+1) = λ, so λ < 0 means both exponents are negative. On the n = 0 family the eigenvalue that vanishes at the seed is negative on the branch for slope a < 0.0330 and positive beyond, while on same-spin Kerr it is positive for a < 0.0058 and negative beyond. For a > 0.033 the non-Kerr throat is the one without the small negative mode. This is my inference from the confirmed coefficients, not a statement in the package.
4. **The round-boundary obstruction is what the analogy with Horowitz, Kolanowski and Santos predicts.** There the new throats are reached when the boundary is deformed. The exact linear solution in `response.md` is exactly that: a regular stationary perturbation with a latitude-dependent rotation at infinity. Read that way it is a positive first-order result for the deformed-boundary problem.
5. **The nonlinear matching tests only smooth horizons.** The inner piece is the Taylor development of the horizon data, which has no free constants. The horizon exponents are not integers (0.88, 1.67, 2.38, 3.06 in the ℓ = 4 channel at the n = 1 seed; `indicial_check.py` lists the others). At finite amplitude each positive exponent carries a free coefficient, and extremal horizons in AdS are generically of finite differentiability. `axes_transfer.md` covers fractional powers only for the linear problem at the Kerr seed. A mismatch for the constant-free inner solution is therefore the expected outcome and says little about exteriors with a non-smooth horizon.

## Not checked

- The boundary coefficient 3(1+3s)√((1+2s)/(2s)) beyond replaying `response.py`, `lift.py` and `bulk_check.py`.
- The written arguments in `families.md`, `global.md`, `local_seeds.md`, `obstruction.md`, `quadratic.md`, `tube.md`, `flux.md`, `boundary.md`, `response_bound.md`.
- The Einstein–DeTurck solves. I replayed the stored fields only and did not rerun with `--solve`.
- The interval proofs line by line. I ran them and compared their central values with my floating-point results.
- The metric reconstruction formula, beyond the package's own linearized Einstein residuals.
- The sector (1,−1) crossing at τ ≈ 10.43 and the order-zero crossing at s₀ ≈ 0.09097.

## Reproduce

Needs NumPy, SciPy, SymPy and mpmath. Run in this folder. Each takes one to three minutes.

~~~sh
python3 -B bf_check.py 40 40
python3 -B shift_check.py
python3 -B indicial_check.py
~~~
