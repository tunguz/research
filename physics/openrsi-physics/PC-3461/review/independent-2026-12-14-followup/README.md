# PC-3461 · Independent check of the follow-up research package, 14 December 2026

These scripts test the claims in [research/](../../research/README.md) and the [13-page draft](../../output/pdf/PC-3461-biaxial-horizons.pdf). They were written from scratch and reuse only the collocation solver from [the earlier review](../independent-2026-12-14/README.md).

**Every number tested was reproduced.** Two of the physical readings are weaker than the notes suggest, and the census cannot exclude small isolated components. Details follow.

These are symbolic identities and floating-point numerics. They are not proofs.

## Results

| Claim in the package | Check | Result | Record |
|---|---|---|---|
| On the slice Γ′(0) = 0 of the first branch, area exceeds extremal Kerr–AdS at the same spins by (3683/1805895000)τ⁴ | [entropy_check.py](entropy_check.py): direct quadrature of area and both Komar integrals, Kerr matched by Newton iteration, coefficient by Richardson extrapolation | Coefficient agrees to 18 digits. The excess at τ = 1 and τ = 2 matches the table in [physics.md](../../research/physics.md). | [Output](entropy_check_replay.txt) |
| Endpoint formulas for the area and spins | Same script, against quadrature | Agree to the discretisation error at every amplitude | Same |
| The Durkee–Reall matrix (B.58) has determinant [S(S−8)]²(S−24−40x) | [spectrum_crosscheck.py](spectrum_crosscheck.py): matrix re-typed from the paper's PDF | Confirmed. The transcription in [durkee_reall.py](../../research/durkee_reall.py) matches the paper entry by entry. | [Output](spectrum_crosscheck_replay.txt) |
| The transverse-deformation matrix has determinant l²(l−6t)(l²−14tl+21t²+3)/32 | Same script: compared with the Durkee–Reall characteristic polynomial at λ = 2 | The two determinants agree identically up to the constant 32768 | Same |
| The even order-one maximum at 81 points and 100 digits lies in the certified interval | [order1_max_hires.py](order1_max_hires.py) | 0.03849163513575257036640495644222638393124163459, inside the interval. Largest constraint residual 7.7·10⁻⁴⁷, as reported. | [65 points](order1_max_hires_N64_replay.txt), [81 points](order1_max_hires_N80_replay.txt) |
| 33,912 census candidates, two per occupied (K, g, n) line | [census_check.py](census_check.py): statistics recomputed from the table, then 120 random candidates re-integrated from both axes | Statistics reproduced. 92 candidates confirmed with mismatch below 2·10⁻¹⁰ and the recorded order. None refuted. 28 could not be tested in double precision. | [Output](census_check_replay.txt) |

## Why the two determinants should agree

A first-order transverse deformation is a perturbation scaling like r¹. In Durkee and Reall's separation a perturbation scaling like r^γ has γ(γ+1) = λ, so γ = 1 means λ = 2. The transverse matrix must therefore be singular exactly where (B.58) has the eigenvalue 2(4+12x). The two matrices were derived from different papers by different routes, so the exact agreement is a real check on both.

## What the checks add to the interpretation

- **The area comparison is local and the excess is small.** It was computed on one slice through the equal-spin seed. The relative excess is 2·10⁻⁶ at τ = 1 and 3·10⁻⁵ at τ = 2.
- **The first branch lies on the small side of the resonance curve.** For each new solution the script finds the Kerr throat with the same two spins and evaluates σ = E₀(t) − 10/(3b) there. This is the eigenvalue of the resonant mode on that Kerr throat, up to a positive factor. It is positive for every amplitude tested, with σ/τ² → 0.010747. So the new solutions share their spins with Kerr throats that have *not* yet reached the bifurcation. In a standard pitchfork this is the side on which the bifurcating branch inherits the negative eigenvalue. That inference is heuristic and should be tested by computing the spectrum on the new branch.
- **The Kerr throat already has a negative eigenvalue at every size.** For κ = 2 the determinant of (B.58) is −5898240x. At the first bifurcation, x = 3/5, the lowest κ = 2 eigenvalue is λ = −0.248.
- **"Passes through order 48" is a statement about Kerr seeds.** The kernel at order 49 occurs because two unrelated sequences of sizes coincide there: the bifurcation sizes (n+1)(n+6)/10 and the sizes (r−2)(r+3)/12 at which a Kerr throat has a mode with λ = 2. Unique solvability near every other seed follows from invertibility at the seed. It says little about whether an exterior exists.
- **The census samples 39 levels of K.** The largest gap between levels is 0.002, about 4.6% of the range, and the uniform part of the grid in g has spacing 1/200. An isolated component lying wholly between sampled levels or axis values could be missed. The stationary-point search proposed beforehand was not carried out.

## Smaller points

- The follow-up review corrected the attribution of arXiv:2512.10200 to Alex Colling in [literature.md](../../research/literature.md).
- Durkee and Reall's equation (B.8), together with (3.9) and (3.10), gives r₊²/E² = 2+4x. The literature notes now cite (B.8) for this value.
- The arXiv identifiers cited in the literature review and the draft were opened and match their titles. The one exception is hep-th/0404008, which I did not open.
- The review archive [PC-3461-review.zip](../../output/PC-3461-review.zip) contains 37 files and no access-controlled task material, home-directory paths or email addresses.
- I found no record of the referee pass mentioned in the hand-over note.

## What was not checked

- The proof that the Kerr comparator is unique.
- The Taylor recurrence in `physics_series.py` beyond the order-zero coefficient. Orders one to five were not recomputed.
- The interval follow-up on the 40 difficult census points, which needs python-flint.
- The 28 unresolved census candidates. Their profiles pass close to the unstable homogeneous solution, and a 16-digit value of p is not enough to follow them.
- The written proofs in the draft, including the argument that no spacetime isometry maps the new solutions to Kerr–AdS.

## Reproduce

The runs used Python 3.13 with SymPy 1.14.0, NumPy 2.5.5, SciPy 1.18.1 and mpmath 1.3.0.

~~~sh
python3 -B spectrum_crosscheck.py
python3 -B entropy_check.py 32
python3 -B order1_max_hires.py 80 100
python3 -B census_check.py 20
~~~

Run them from this folder. The first and last are quick. The other two take a few minutes each.
