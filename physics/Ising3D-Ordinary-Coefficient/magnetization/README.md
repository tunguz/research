# Spontaneous magnetization from a single ordinary coefficient

This project formalizes the [ordinary-coefficient paper](../LaTeX/main.tex) for the simple cubic Ising model. Start with [Results.lean](Magnetization/Results.lean). All names below are in the `Magnetization` namespace unless otherwise indicated.

The [Appendix A guide](AppendixA.md) follows the random-current and Fourier arguments used by the main theorem. The [current dictionary](RandomCurrents.md) gives their exact graph normalizations.

The [correspondence audit](audit/README.md) maps all 15 numbered results to Lean, identifies proof differences, and gives a reproducible external type check. Its supplemental theorems live outside the main project's imports.

For every fixed $K>0$, `spontaneous_magnetization` proves

$$
\lim_{n\to\infty}
\frac{2[Y^{k_n}]P_n(Y)}
{\binom{2n}{n}\binom{n+k_n-1}{k_n}}
=m(K,0^+),\qquad
k_n=\left\lfloor\frac{n}{e^{4K}-1}\right\rfloor.
$$

`main_theorem` gives both uniform inequalities with constants independent of
the order and the temperature. For every $n\ge1$,

$$
\sup_{0\le y<1}|B_{n,\lfloor ny/(1-y)\rfloor}-M(y)|
\le A_1\Delta(1/\sqrt n)
\le A_2 n^{-1/10}(1+\log n)^{2/5}.
$$

`grid_estimate` applies the bound to **every** column $k\ge0$ at
$y=k/(n+k)$. The other consequences are `uniform_limit`, `continuous_spontaneous`,
`moving_limit`, `ordered_positivity` and `wang_limit`. Positivity is eventual
on compact subsets of the ordered region. The sign problem for arbitrary
finite orders remains open.

## Build and audit

From this directory, with [elan](https://github.com/leanprover/elan) and Git
installed, run

```sh
./check.sh
```

The first run downloads Mathlib's compiled cache with `lake exe cache get`
and compiles a large part of the Ising library from source. Later checks reuse
the local Lake cache. The script uses eight Lean threads by default.
Set `LEAN_NUM_THREADS` to change this. The pinned Lean version is in `lean-toolchain`.

[check.sh](check.sh) runs `lake build` followed by `lake env lean Audit.lean`.
[Audit.lean](Audit.lean) checks that the umbrella imports every source file
in `Magnetization/`. It then collects the transitive axioms of every project
declaration, including private lemmas. It fails on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`. It also prints the axiom
lists for selected results. The audit follows dependencies into the imported
library. It makes no claim about unrelated parts of that library.
The audit also follows the proof terms of `main_theorem` to check that
they use switching, the current mass bound and the Fourier estimates.
To rebuild the project from source and check exported proofs in the
independent Nanoda type checker, run `./audit/run.sh --fresh` here.

For a further check, run `lake env leanchecker -v Magnetization` to replay
the compiled declarations in Lean's kernel. Run `python3 scripts/intervals.py --check`
to verify that the manuscript's rational data reproduce the checked Lean
identities byte for byte.

For interactive use, open this directory as a Lean project and try

```lean
import Magnetization

#check Magnetization.RC.torus_covariance
#check Magnetization.RC.torus_test_green
#check Magnetization.Fourier.infrared
#check Magnetization.Fourier.green_tendsto
#check Magnetization.Fourier.D_decay
#check Magnetization.AppendixA.response_estimate
#check Magnetization.main_theorem
#check Magnetization.spontaneous_magnetization
#check Magnetization.spontaneous_magnetization_counting
#print axioms Magnetization.spontaneous_magnetization
#eval (List.range 6).map (Magnetization.torusCoefficient 2)
-- [3, 6, 9, 8, 7, 0]
```

## Model and normalization

The [Lake configuration](lakefile.toml) pins the
[Li, Li, Qi and Sun formalization](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/tree/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean)
at `3c6e9293`. Its Lean version is `4.37.0-rc1`. The
[manifest](lake-manifest.json) also fixes Mathlib and the other dependencies.
The repository's older Lean 4.19 projects can still be built separately.

The definitions of the pressure, magnetization, polynomial and torus come
from [the upstream model](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII/Results/Definitions/Model.lean).
The pressure takes the thermodynamic limit of the logarithm of the spin
partition function per site. The field derivative gives the magnetization,
and its right limit at zero gives `IsingGalois.spontaneousMag`.

| Paper | Lean | Convention |
|---|---|---|
| $P_n$ | `IsingGalois.Bpoly n` | Rational polynomial with a proved integral lift of degree at most $2n$ |
| $a_{n,k}$ | `ordinary n k` | Signed coefficient, cast to the reals |
| $B_{n,k}$ | `entry n k` | Divided by `central n * multiplicity n k` |
| $\beta_n$ | `row n` | Normalized polynomial with the factor $(1-Y)^n$ |
| $u_j$ | `-IsingGalois.G j` | The opposite sign in the Newton sum makes `amplitude j` equal to $-2u_j$ |
| $M(y)$ | `M y` | The zero-temperature value at $y=0$ is set to one. The high-temperature value at $y=1$ follows from `hot`. |
| $\Delta(h)$ | `response h` | [Coupling.lean](Magnetization/Coupling.lean) identifies the supremum over $0<y\le1$ with the one over $K\ge0$. |

## Guide to the proof

* **Sections 1 and 2.** [Model](Magnetization/Model.lean), [Bridge](Magnetization/Bridge.lean) and [Identity](Magnetization/Identity.lean) give the high-field series, polynomial identities and endpoint calculations. [NegativeBinomial](Magnetization/NegativeBinomial.lean) identifies the normalized row as an average and the selected column as the floor of its mean. [Pairs](Magnetization/Pairs.lean) and [PairLimit](Magnetization/PairLimit.lean) prove the conditional sampling formula and the forward implication for general arrays. [OrderTwoWeights](Magnetization/OrderTwoWeights.lean) and [Example](Magnetization/Example.lean) check the weights and the three different answers at order two. [Bernoulli](Magnetization/Bernoulli.lean) proves the independent marking law, its conditional probabilities and the full tail assigned to the failure outcome.
* **Section 3.** [Marked](Magnetization/Marked.lean) identifies the ordinary coefficient with a finite integer calculation on the side-$2n+1$ torus. [MarkedCounts](Magnetization/MarkedCounts.lean) implements the counts. The enumeration is intended for small orders. [HolField](Magnetization/HolField.lean) proves local uniform convergence of every field derivative in the complex right half-plane. [PlusField](Magnetization/PlusField.lean) identifies the positive-field plus state, spatial mean and activity series. [RealRow](Magnetization/RealRow.lean) proves the positive residual measure comparison and the real row bound. [Qualitative](Magnetization/Qualitative.lean) and [Main](Magnetization/Main.lean) isolate the Dini argument that gives convergence from continuity alone.
* **Section 4.** [GroupModel](Magnetization/GroupModel.lean) supplies the real frequency estimates. [Localization](Magnetization/Localization.lean) combines them with complex growth and interpolation. [Cauchy](Magnetization/Cauchy.lean), [Inversion](Magnetization/Inversion.lean) and [Transfer](Magnetization/Transfer.lean) recover one column and sum the errors over scales. [WangComparison](Magnetization/WangComparison.lean) proves the comparison of exponents near the positive saddle.
* **Section 5.** [CertificateCubicDisk](Magnetization/CertificateCubicDisk.lean) gives the zero-free disk and the frequency bound for every nonempty finite cubic set with plus exterior. [CertificateTheorem](Magnetization/CertificateTheorem.lean) proves stabilization and the bulk bound with exponent $0.99$. Lean checks the real polynomial inequalities in [CertificateIntervals](Magnetization/CertificateIntervals.lean). [The generator](scripts/intervals.py) can recreate the candidate identities. The proof builds without running Python. [PrintedPoly](Magnetization/PrintedPoly.lean) and [Printed](Magnetization/Printed.lean) also check the printed minima and tangent margins.
* **Appendix A.** [RCMain](Magnetization/RCMain.lean) proves the ghost, mass, covariance and susceptibility identities on the torus. [CurrentTests](Magnetization/CurrentTests.lean) and [Fourier](Magnetization/Fourier.lean) combine the variance test with the inverse Laplacian. [AppendixA](Magnetization/AppendixA.lean) proves the response estimate using every even side from four onwards. [Response](Magnetization/Response.lean) retains the alternative proof on dyadic tori with an explicit constant. [Rate](Magnetization/Rate.lean) handles the substitution at $h=1/\sqrt n$.
* **Appendix B.** [Counterexample](Magnetization/Counterexample.lean) proves `Separation.separation` and `Separation.both_evaluated_limits`. The perturbation starts at multiples of eight from order 128. A finite doubling estimate replaces the asymptotic comparison of factorials. [Order64](Magnetization/Order64.lean) verifies the separate raw perturbation example before the cutoff.

[Figure](Magnetization/Figure.lean) verifies both sets of rounded cumulative
probabilities and the two legend percentages from the probability laws.
The [manuscript verifier](../LaTeX/check_certificate.py)
checks numerical data directly against the TeX.
