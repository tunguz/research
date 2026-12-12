# PC-3461 · Five-dimensional vacuum near-horizon geometries

**Research snapshot, 12 December 2026.** Start with [the proposed proof](BRANCH.md) and [the Physics Commons problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3461). The [local catalog record](sources/PC-003461.json) contains the full question, references and scope of the formal milestone. Its [source metadata](sources/catalog-source.json) identifies the catalog snapshot.

## The result to investigate

Physics Commons asks for the classification of nonstatic biaxial vacuum near-horizon geometries with nonzero cosmological constant and a compact section covered by the three-sphere. Its narrower formal milestone asks whether the warp factor Γ must be affine in an orbit volume coordinate.

At Λ = −1 and C² = 1, the homogeneous solution Γ = 3/14, Q = 5(1−x²)/14 has a constant mode in the differentiated equation. [Sections 1–2](BRANCH.md) give a proposed nonlinear family with Γ‴ nowhere zero for sufficiently small nonzero amplitude. Sections 3–4 reconstruct the metric, choose the torus periods and examine both axes. Sections 5–6 compare the data and spacetime with Kerr–AdS.

If the construction survives review, it gives evidence against the affine rigidity milestone and an additional family of regular local solutions. The full classification and existence of a global black-hole exterior remain open. This work is unrefereed. No official Lean verifier has been run and nothing has been submitted.

## Reproduce the symbolic checks

Run in this directory. The tested environment was Python 3.12.16 and SymPy 1.14.0. With SymPy already installed, only the last command is needed using that interpreter.

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B replay.py
~~~

The runner checks [SHA-256 hashes](SHA256SUMS), runs the two calculations offline and compares their outputs with the original receipts.

| Calculation | Recorded output | Scope |
|---|---|---|
| [Horizon equations](check_horizon.py) | [replay.json](replay.json) | Differentiated equation, conserved angular quantity, seed values and six independent horizon equations |
| [Spacetime equations](audit_five.py) | [five-replay.txt](five-replay.txt) | Direct construction of the five-dimensional inverse metric, connection and Ricci tensor, with all 15 independent Einstein residuals zero |

The [preliminary calculation](sources/first_integral.py) is retained for provenance. It prints the first integral checks that were subsequently included in the horizon calculation. Both main scripts verify symbolic identities assuming the reduced equations. They cannot by themselves establish that the proposed branch exists or has regular axes.

## First independent research task

1. Re-derive the integral system in §2. Verify endpoint differentiability in the uniform norm, the inverse of the linearization, and restoration of the integration constant lost by differentiating.
2. Check smoothness of the metric and one-form at each axis using one common primitive period lattice. Verify that changing to a primitive angular basis preserves non-affinity of Γ.
3. Try to find an isometry to Kerr–AdS that defeats the intrinsic one-form test. Audit the separate spacetime boost argument in §6 if a comparison of full five-metrics is required.
4. Compare the construction against the precise hypotheses of the [official task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-003461). The gated package is linked here and is not bundled. Record any discrepancy between the formal milestone and the full question.

## Primary reading

- [Lucietti, On the nonexistence of extreme anti-de Sitter black rings](https://arxiv.org/html/1808.02727) gives the reduction and reconstruction in equations (1)–(9).
- [Kunduri and Lucietti, A classification of near-horizon geometries of extremal vacuum black holes](https://arxiv.org/html/0806.2051#S5.SS4) discusses polynomial solutions and the Kerr–AdS comparison in §5.4.
- [Kunduri and Lucietti, Classification of near-horizon geometries of extremal black holes](https://arxiv.org/abs/1306.2517) provides the broader classification background.
- [Black rings in global anti-de Sitter space](https://arxiv.org/abs/1412.5680) is additional background listed in the catalog.
