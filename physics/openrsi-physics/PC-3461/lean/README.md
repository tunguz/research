# PC-3461 · Lean verification

**The existence proof is complete.** Lean proves the existence of non-affine regular vacuum data at \(\Lambda=-1\) on \([-1,1]\). The proof has no unproved premises. Lean and Nanoda also accepted the exported proof and its dependencies. See the [mathematical argument](../EXISTENCE.md), [final Lean theorems](Existence.lean.inc), [compilation log](results/existence.txt) and [export replay log](results/export.txt).

## Main theorems

| Lean declaration in the PC3461 namespace | Conclusion |
|---|---|
| [analytic_existence](Existence.lean.inc) | The centered integral equations have a smooth bounded solution with both Dirichlet boundary conditions. |
| [non_affine_exists](Existence.lean.inc) | There are orbit data satisfying the original regularity and vacuum hypotheses with \(\Gamma'''(0)=\Gamma(0)/10000>0\) and no affine representation on the interval. |
| [not_affine_target](Existence.lean.inc) | The exact universal affine-rigidity proposition in the registered task is false. |
| [homogeneous_seed](Seed.lean.inc) | The constant profile \(\Gamma=3/14\) at \(\Lambda=-1\) also admits data with the required properties. |
| [reduced_affine_of_positive](Positive.lean.inc) | For \(\Lambda>0\), the reduced scalar equation, boundary conditions and regularity imply the affine conclusion. The derivation from arbitrary orbit data is outside this lemma. |

Lean checked that `AffineTarget` is definitionally equal to the type of the [original theorem](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461/environment/task/files/lean). The local proof uses the original definitions and omits the placeholder theorem. It proves `¬ AffineTarget`. No benchmark submission was made. The [full physics question](../FORMAL_SCOPE.md) also asks for classification up to isometry and compatible global identifications.

## Existence proof

[AnalyticExistence](Integral.lean.inc) asks for four real functions \(G,Q,w,T\) satisfying the [centered integral identities](Restore.lean.inc), positivity, the two zeros of \(Q\), smoothness of \(G,Q,w\) through the ends, \(|G-3/14|\le10^{-4}\) and \(1/2\le w\le3/2\). The construction below proves this proposition.

1. [Solve](Solve.lean.inc) gives the Dirichlet operator, comparison estimates and regularity of integral operators. [Smooth](Smooth.lean.inc) factors out the endpoint zeros and proves regularity of the quotient defining \(T\).
2. [Mean](Mean.lean.inc) and [Control](Control.lean.inc) handle the changes of weight in the two centered averages. [TBounds](TBounds.lean.inc) and [Beta](Beta.lean.inc) bound the integral terms and their differences.
3. [Mapping](Mapping.lean.inc) proves that the update preserves the closed set and has Lipschitz constant at most \(0.96\). It also proves that a fixed point is smooth at every order. [Banach](Banach.lean.inc) applies the contraction theorem to pairs of continuous functions on the compact interval.
4. [Existence](Existence.lean.inc) combines these results, discharges the input to [the reconstruction theorem](Integral.lean.inc) and proves the final counterexample.

## From the fixed point to the challenge

1. [Restore](Restore.lean.inc) proves the weighted mean cancels, differentiates the integral identities and recovers the integration constant at zero.
2. [Dirichlet](Dirichlet.lean.inc), [Estimates](Estimates.lean.inc) and [Bounds](Bounds.lean.inc) prove the estimates needed for the simple endpoint zeros, positive \(P\) and positive angular constant.
3. [Profile](Profile.lean.inc), [Reduction](Reduction.lean.inc) and [Flow](Flow.lean.inc) reconstruct the scalar derivatives, prove conservation of \(K\) and obtain the first-order system.
4. [Primitive](Primitive.lean.inc), [Data](Data.lean.inc), [Axis](Axis.lean.inc) and [Interior](Interior.lean.inc) construct the angular primitive and Gram matrix, verify the two independent axes with the correct one-sided derivatives and prove every required vacuum equation.
5. [Main](Main.lean.inc) combines those results. [Conflict](Conflict.lean.inc) shows that affineness on the closed interval forces the third derivative at zero to vanish.

## Reproduce the audit

1. With authorized access to the [pinned Physics Commons task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-003461), copy the complete `tasks/PC-003461` directory to `official/PC-003461` under this problem directory. The file `official/PC-003461/instruction.md` should be present. The task and generated files that incorporate its definitions stay in the ignored `official/` directory.
2. Use the [pinned Lean and Mathlib versions](#environment). The Lean toolchain must provide `lean`, `leanchecker`, `leanexport` and `nanoda_bin`. Set `PC3461_CACHE` to the parent directory of the Mathlib checkout if using a different cache location.
3. Run the following commands from the PC-3461 directory. The stored logs use paths relative to this directory.

~~~sh
python3 -B lean/verify.py
python3 -B lean/replay_export.py
~~~

The [first script](verify.py) checks the 11 files in the original research package, the wording in both official task descriptions and the registered theorem name and scope. It checks both copies of the challenge against a pinned SHA-256 digest. Its initial diagnostic intentionally tests the original template. The reported `sorryAx` and strict compilation error apply only to that template. The narrower command `python3 -B lean/verify.py --challenge` returns a nonzero status for it.

In a separate Lean process the script assembles the original definitions and the ordered `.lean.inc` fragments into `official/audit/Comparison.lean` in the Git-ignored task directory. It treats warnings as errors, checks the 35 printed dependency lists against the permitted axioms and uses `leanchecker` to replay the new declarations. All final results use only `propext`, `Classical.choice` and `Quot.sound`.

The [second script](replay_export.py) uses `leanexport` to export the two final theorems and all their dependencies. Lean's kernel replays the export starting with an empty environment. Nanoda checks the same export independently with the same axiom allowlist. The 301,586,946-byte export is temporary. The [replay log](results/export.txt) records the SHA-256 digest of the source and both exit codes.

### Environment

The local run used native macOS ARM64 Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The compiler and Mathlib checkout are cached under `~/Library/Caches/pc3461-lean`. The runner also accepts `PC3461_CACHE` pointing to a directory with a `mathlib` checkout and Lean 4.35.0 on PATH. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`, with all Git dependencies pinned by the challenge's Lake manifest and their compiled modules available from `lake exe cache get` in the checkout.

The challenge imports Mathlib. The official Linux V1 comparator additionally expects its prescribed container environment and a proof of the positive universal claim in `Solution.lean`. No such candidate was present. No comparator verdict or external submission is claimed.
