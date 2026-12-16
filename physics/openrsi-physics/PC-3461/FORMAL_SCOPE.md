# PC-3461 · Does the proposed counterexample satisfy the Lean hypotheses?

**Yes. Lean proves the existence of a non-affine solution satisfying all the registered hypotheses.** The official theorem includes
\(\Lambda=-1\). The [contraction argument](EXISTENCE.md) gives a solution with
\(\Gamma'''(0)=10^{-4}\Gamma(0)>0\). Affine functions have third derivative zero
at every interior point. This is the precise conflict with the registered conclusion.
The [Lean audit](lean/README.md) gives the precise logical dependencies and [compiler transcript](lean/results/existence.txt).

## Proposed replacement for the registered target

**Local proposal, 15 December 2026. No submission has been made.** Keep
the original orbit data, interval, regularity and vacuum predicates.
For each fixed \(\Lambda\ne0\), let \(A(\Lambda)\) mean that for every
interval and all regular spherical data satisfying those equations
at that value of \(\Lambda\), the warp is affine on the closed interval.
The proposed theorem is
\[
             A(\Lambda)\ \Longleftrightarrow\ \Lambda>0 .
\]

[The Lean statement and proof](lean/SignCriterion.lean) put the
universal quantifier over solutions **inside** the equivalence.
For each negative \(\Lambda\) a single non-affine solution suffices
to disprove \(A(\Lambda)\). Affine Kerr solutions still exist there.
Placing the quantifier outside would incorrectly rule them out.
The proof combines [positive affineness](lean/PositiveReduction.lean)
and [existence at each negative value](lean/NegativeClassification.lean).
This proposal leaves the original classification up to isometry as
a separate question.

With the authorized challenge set up as in the [Lean guide](lean/README.md),
run `python3 -B lean/verify_negative.py --sign` from the project
root. The [local verification log](lean/results/sign-criterion.txt)
records the fresh comparison build and the replay of
`PC3461.affineness_iff_positive`. Changing the target would require
a new benchmark version. The V1 files and its checker are unchanged.

## What the checker asks

I compared the [Physics Commons task PC-003461](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461)
with the construction on 12 December 2026. The 19 local files match the sizes and Git
object IDs at that revision. The two copies of `Challenge.lean` are byte-identical. The text of the original catalog question appears verbatim in both official task descriptions. The original theorem ends with `by sorry`. Lean 4.35.0 reports a dependency on `sorryAx` and rejects the template when warnings are errors.

The sole V1 target is `biaxial_horizon_gamma_affine_of_regular_spherical_data`.
It requires affine \(\Gamma\) on the **whole closed interval** for every permitted
set of data at either sign of nonzero \(\Lambda\). The checker compares the submitted
theorem and its definitions with that target. A proof of the negation would require
a separate target. A proof restricted to \(\Lambda>0\) would also have a different type.

The [full physics question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3461)
asks for classification up to isometry, including compatible quotients.
The formal target does not test the Kerr comparison, the global identifications or
the enumeration of all solutions. None of those results is needed for this test.

## The data and interval

Take \(a=-1,\ b=1,\ \Lambda=-1,\ c=1\) and the fixed point with
\(\epsilon=10^{-4}\) in [the construction](COUNTEREXAMPLE.md). Set
\[
 k=\sqrt K,\qquad \omega(x)=\int_0^x\frac{k}{G P^2}\,dy,\qquad
 D=Q/G,\qquad H=\begin{pmatrix}P&P\omega\\P\omega&P\omega^2+D/P\end{pmatrix}.
\]
Here the integrand is evaluated at \(y\). Use \(G\) for the field `gamma` and
the three entries of \(H\) for `g11`, `g12`, `g22`. In particular \(\det H=D\).
The one-form in the challenge then has radial component \(-G'/G\) and angular
column \(\beta=H(1,0)^{\mathsf T}/G\).

* **Regularity.** The fixed point is smooth up to both ends by the two half-interval
  integral formulas. The bounds \(0.21<G<0.22,\ 0.32<P<0.35,\ K>0.02\)
  give the same smoothness for \(\omega\) and all entries of \(H\). Values outside
  the interval can be assigned arbitrarily. The ordinary derivatives are taken in
  the interior and the endpoint conditions use derivatives within the interval.
* **Positivity and simple zeros.** We have \(H_{11}=P>0\) and \(Q/(1-x^2)>1/3\)
  in the interior. At the endpoints \(Q=0\) and
  \(\lvert Q'+5x/7\rvert\le 6\cdot10^{-4}\). Thus \(D=0\) there, with
  \(D'(-1)>0>D'(1)\) since \(D'=Q'/G\) at either zero.

## Both axes

For each \(e\in\{-1,1\}\), write a subscript \(e\) for evaluation there and set
\[
 t_e=\frac{2\sqrt{P_e}}{|D'_e|},\qquad z_e=t_e(-\omega_e,1)^{\mathsf T}.
\]
Then \(\mathrm{tr}\,H_e=P_e(1+\omega_e^2)>0\) and \(H_e z_e=0\).
Holding the vector fixed when differentiating gives
\[
 N_e(x)=z_e^{\mathsf T}H(x)z_e
      =t_e^2\left[P(x)(\omega(x)-\omega_e)^2+\frac{D(x)}{P(x)}\right],
 \qquad D'_e N'_e(e)=\frac{t_e^2(D'_e)^2}{P_e}=4 .
\]
This also gives \(+4\) at the right endpoint, where both derivatives are negative.
Finally \(\det(z_{-1},z_1)=t_{-1}t_1(\omega_1-\omega_{-1})>0\) since
\(\omega'>0\). This verifies the two independent collapse directions.
[GEOMETRY.md](GEOMETRY.md) explains how to use them in a common period lattice.

## Interior equations

Write \(u=G'/G,\ v=P'/P,\ R=Q'\). The sign of the radial one-form component
is **minus** \(u\). The definitions of \(P,K\) and the conservation of \(K\)
in [the reduction](GEOMETRY.md) give
\[
 R'=-2c-6\Lambda G,\qquad
 (Qu)'=H_1=P/G-2c-2\Lambda G,\qquad
 (Qv)'=H_2=k^2/(GP^2)-P/G-2\Lambda G .
\]
For \(S=H^{-1}H'\), the angular Ricci block reduces by the product rule to
\(-H(DS)'/2\). The radial block reduces to \(-D''/(2D)+\det(S)/2\),
using \(\mathrm{tr}\,S=D'/D\) and
\(\mathrm{tr}(S^2)=(\mathrm{tr}\,S)^2-2\det S\).

Substituting the flow above and \(\omega'=k/(GP^2)\) into the challenge's
component formulas gives zero for all four angular residuals. The radial
residual, left side minus right side, is \(E/(2Q)\), where
\[
 E=R(2u+v)-Q(u^2+uv+v^2)-2H_1-H_2,\qquad (QE)'=0 .
\]
All terms of \(E\) remain bounded at the axes. Since \(Q\) vanishes there,
the constant \(QE\) is zero. Hence \(E=0\) throughout the interior.

## What has been verified

The [verification script](lean/verify.py) asks Lean to compare the registered theorem type with the proposition used in the comparison. The types are definitionally equal. The local proof compiles separately, using the original definitions without the challenge's placeholder. Kernel replay passed and all 35 printed dependency lists contain only permitted axioms.

[The existence proof](lean/Existence.lean.inc) proves `AnalyticExistence` by applying Banach's theorem with a contraction factor of \(0.96\) and proving smoothness up to the axes. The [reconstruction](lean/Integral.lean.inc) then supplies a regular vacuum solution on \([-1,1]\) whose third derivative at zero is strictly positive. The final theorem, `PC3461.not_affine_target`, has type `¬ AffineTarget` without additional assumptions. Lean's kernel and Nanoda both accepted [the exported proof](lean/results/export.txt).

Lean also verifies [the zero-amplitude example](lean/Seed.lean.inc) unconditionally. The [positive-sign proof](lean/PositiveReduction.lean) now derives the scalar equation from the original hypotheses and proves affineness on any interval. The [orbit classification](lean/PositiveClassification.lean) checks the parameter range and both directions at positive Λ. The negative-sign example disproves the universal milestone.

For negative Λ, [Negative.classification](lean/NegativeClassification.lean) proves both directions between the original orbit data and the scalar two-axis system. Lean verifies uniqueness from the initial triple, interval reversal, the criterion \(K=4gp(1-g)(p-g)\) for affinity in the normalized data, and existence of a triple off this locus. It also checks the section, scalar matching implication, smooth overlap and arithmetic of the lens labels. The [additional Lean verification](ADS_VERIFICATION.md) constructs analytic germs, proves joint parameter dependence and local chart inversion, and derives the regular spacetime isometry result directly from the metric. The [global proof](GLOBAL_VERIFICATION.md) gives [isometry classes](lean/CatalogResolution.lean) for the negative sign. The [combined Lean entry point](lean/NegativeBranches.lean) also includes exact matching, topology of the components attached to Kerr and fixed-level bifurcation results. See the [status report](NEGATIVE_PROGRESS.md) for the limits of the replay. The physics classification and isometry arguments in [SOLUTION.md](SOLUTION.md) extend beyond that milestone.

The [lens-space verification](LENS_SPACES.md) uses the original regular-axis conditions to prove transport of the normalized generators. It also verifies the discrete lattice classification, freeness on the sphere, label equivalences, local interval rigidity and the pointwise curvature argument. The [transcript](lean/results/lens.txt) records the precise hypotheses and results. For negative Λ, [the smooth reduction and global descent](GLOBAL_VERIFICATION.md) are now in Lean. The positive-sign global arguments use written proofs.

[check_statement.py](check_statement.py) and [check_bounds.py](check_bounds.py) provide independent symbolic and rational arithmetic checks. There is no official V1 verdict or submission.

For background see [Kunduri and Lucietti, §4.4](https://arxiv.org/abs/1306.2517)
and [Lucietti, equations (4)–(9)](https://arxiv.org/html/1808.02727).
