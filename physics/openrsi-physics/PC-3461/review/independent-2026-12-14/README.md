# PC-3461 · Independent spot-checks, 14 December 2026

These three scripts were written from scratch during a review of this folder. They share no code with the repository's proofs or verifiers. Their purpose is to test the headline claim by different means, and one downstream constant.

**All three agree with the repository.** The reduction to ODEs is exact, the non-affine solutions at Λ = −1 exist and extend far from Kerr, and the order-one maximum matches the certified enclosure to 19 digits.

These are a symbolic identity check and floating-point numerics. They are not proofs and are not part of the proof chain.

## What was checked

| Script | Question | Result | Record |
|---|---|---|---|
| [check_reduction.py](check_reduction.py) | Do the reduced equations imply the horizon equation Ric(γ) = ½hh − ∇h + Λγ for the metric and one-form in [SOLUTION.md](../../SOLUTION.md), equation (2)? | Yes. Five components vanish identically. The sixth equals E/(2Q), and QE is conserved, so it vanishes once the axes are regular. | [Output](check_reduction_replay.txt) |
| [branch_check.py](branch_check.py) | Do non-affine solutions exist, and how far does the first branch go? | Yes. At amplitude 10⁻⁴ the values match [COUNTEREXAMPLE.md](../../COUNTEREXAMPLE.md). The branch continues to amplitude 2, where Γ ranges from 0.148 to 0.292 with Γ‴ > 0 throughout. | [Output](branch_check_replay.txt) |
| [order1_max.py](order1_max.py) | What is the largest angular constant on the even order-one branch? | 0.0384916351357525703771…, against the enclosure 0.03849163513575257036640… in [ONE_GLOBAL.md](../../ONE_GLOBAL.md). | [Output](order1_max_replay.txt) |

The symbolic check also confirms ⋆(h∧dh) = −k/Γ³. The warp factor is therefore an invariant of the horizon data up to a constant factor, which is what makes "Γ is not affine" a coordinate-independent statement.

## How the numerical checks work

Both use Chebyshev collocation on [−1, 1] with 33 points and 60-digit arithmetic, solving

    Q″ = −2 + 6Γ,  Q(±1) = 0,
    Q(Γ⁗ − Γ‴Γ′/Γ) + 3Q′Γ‴ + 10ΓΓ″ = 0

by Gauss–Newton. Two side conditions select one member of the two-parameter family. P, K and the constraint E are then computed from their definitions. A genuine solution has constant K and zero E.

| Amplitude Γ‴(0)/Γ(0) | Γ range | K | Largest deviation of K from constant | Largest \|E\| |
|---:|---|---|---:|---:|
| 10⁻⁴ | 0.214282 to 0.214289 | 0.0277690418 | 2·10⁻⁵⁷ | 9·10⁻⁵⁶ |
| 0.1 | 0.2107 to 0.2179 | 0.0277640027 | 4·10⁻²⁷ | 2·10⁻²⁵ |
| 1 | 0.1799 to 0.2515 | 0.0272664151 | 1.5·10⁻¹⁵ | 1.1·10⁻¹³ |
| 2 | 0.1481 to 0.2919 | 0.0257741895 | 1.2·10⁻¹¹ | 8.5·10⁻¹⁰ |

The residuals grow with amplitude because 33 points resolve a strongly deformed profile less well. The difference of 1.1·10⁻²⁰ between the order-one maximum and the repository's enclosure is of the same size as the discretisation error at that profile.

## What was not checked

- The claim that no *other* order-one component reaches a larger angular constant. Only the value on the even branch was computed.
- The written and interval-arithmetic proofs about the topology of the solution space.
- The argument that a spacetime isometry moving the horizon cannot map these solutions to Kerr–AdS.

Two further checks were made the same day and left no file here.

- `python3 -B lean/verify.py`, run from the PC-3461 folder, passed in 38 seconds. It reported `not_affine_target : ¬AffineTarget` with only `propext`, `Classical.choice` and `Quot.sound`, and the kernel replay succeeded. The [existing transcript](../../lean/results/existence.txt) records the same output.
- The homogeneous seeds are the throats of extreme Myers–Perry–AdS black holes with equal spins. For Γ = m the horizon is a Berger sphere whose base-to-fibre ratio is r₊² = (1−3m)/(2(1−2m)), and Λ times the fibre coefficient equals 4/r₊² − 2/r₊⁴. This is the extremality relation (A.5) of [Bahuaud, Gunasekaran, Kunduri and Woolgar](https://arxiv.org/abs/2409.00910). This was a hand calculation.

## Reproduce

The runs used Python 3.13 with SymPy 1.14.0, NumPy 2.5.5 and mpmath 1.3.0.

~~~sh
python3 -B check_reduction.py > fresh_reduction.txt
python3 -B branch_check.py 32 > fresh_branch.txt
python3 -B order1_max.py 32 > fresh_order1.txt
~~~

Run them from this folder. The first takes about a second. The other two take several minutes each. Compare the outputs with the saved records.
