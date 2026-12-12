# C7 independent re-check: core 12 is realizable exactly outside the region and nowhere inside it

Verdict: the claim holds, and part of it can be made stronger. I used my own derivation and my own code, and did not run any track script. Run `python -B verify_c7.py`, about 4 minutes on 1 process. The output is `verify_c7_results.json` and the log is `verify_c7.log`.

## Semantics used
The semantics come from the docstring of `state/cores/region_real.py`, which I read but did not run. Each Alice basis is Euclidean-orthonormal. An edge (x,i)-(y,j) means phi_{x,i}^* G phi_{y,j} = 0, with G = diag(s^2). Rays may coincide.

The equivalent steered form uses s_u = Lambda conj(phi_u). These vectors are K-orthonormal inside a setting, with K = G^{-1}, and Euclidean-orthogonal across an edge. Part 4 checks both forms. A core counts as realizable when some configuration satisfies all of its edges. This property is monotone, so a core can block every proposal that contains it.

## Results

1. **Core identity (exact).** `state.json` holds 418 entries in `cores`, all of them new. The 165 preloaded cores are counted separately in `runs` (preloaded = 165). `cores[12]` is exactly {A1-B1, A1-B2, A1-C2, B0-C1, B2-C1, B2-C2}. It uses 3 settings and is not equal to any preloaded core.
   - `core_info[12]` gives kind "numerical", with best residual2 5.04e-9 at the corner (1, 25/26, 1/26). Both region constraints are active there.
2. **Facts about K (exact, sympy).**
   - Leading minors: 1, 5/9, 1/18.
   - det(lam I - K) = (3 lam - 1)(6 lam^2 - 16 lam + 1)/18.
   - eig(K) = 1/3 and (8 ± sqrt58)/6.
   - K^{-1} = [[9/2, 3/2, -3√3], [3/2, 9/2, -3√3], [-3√3, -3√3, 10]].
   - (K^{-1})_21 K_12 = 1.
   - eig(G) = 8 + sqrt58, 3, 8 - sqrt58. The normalized Schmidt vector is s = (1, 0.438307, 0.156860).
   - The triangle slack is -0.404833. s1/s3 = (8 + sqrt58)/sqrt6 = 6.3751, which is at most 26.
3. **Pole elimination (my derivation, which agrees with the track's).**
   - Edges A1-B1 and A1-B2 force s_A1 ∝ K s_B0.
   - Edges B0-C1 and B2-C1 force s_C1 ∝ K s_B1.
   - Edges B2-C1 and B2-C2 force s_B2 ∝ K s_C0.
   - The last edge, A1-C2, is equivalent to s_B0 ∈ span{K^{-1} s_B2, K s_B1}. A 2x2 determinant then gives the condition (q^* K^{-1} p)(p^* K q) = |p|^2 |q|^2, with p = s_B2, q = K s_B1 and p ⊥ q.
   - The converse also holds. The vectors K^{-1} p and q are always independent, so no vector degenerates.
4. **Exact configuration from p = e1, q = e2.** All entries lie in Q(√3), before K-normalization:
   - B = (-3, 0, 2√3), (3/2, 9/2, -3√3), (1, 0, 0)
   - C = (9/2, 3/2, -3√3), (0, 1, 0), (0, -√3/2, 1)
   - A1 = (0, 1, √3/2). A0 and A2 complete basis A.
   - Checked exactly: every setting is K-orthonormal and all 6 edge inner products are exactly 0.
   - No two rays from different settings are parallel, so the configuration also satisfies the distinct-ray assumption.
   - The configuration has no orthogonal pairs across settings beyond the 6 core edges.
5. **Physical check (mpmath, 60 digits).**
   - I used the two-qutrit state Σ s_i|ii> with Alice's bases written in the Schmidt basis.
   - Alice orthonormality defect: 1.4e-60.
   - Bob's conditional-state overlaps on the 6 edges: at most 1.6e-62.
   - The outcome probabilities sum to 1 in each setting.
6. **New: an exact realizability criterion for core 12 at every PD state.**
   - Core 12 is realizable if and only if F_max = [(s1^2 - s2^2)(s2^2 - s3^2) / (4 s1 s2^2 s3)]^2 ≥ 1. The same criterion holds for real and complex vectors.
   - Write G = diag(g) and w_i = conj(q_i) p_i. Then F = (Σ g_i w_i)(Σ conj(w_i)/g_i), with Σ w_i = 0 and Σ|w_i| ≤ Σ(|p_i|^2 + |q_i|^2)/2 = 1.
   - Re F = Q(Re w) + Q(Im w). Minkowski's inequality gives N(Re w)^2 + N(Im w)^2 ≤ 1, where N is the hexagon gauge Σ|z_i|. Hence Re F ≤ max of Q over the real hexagon.
   - Real orthonormal pairs attain every point of the hexagon boundary. Q is positive only on the edge whose 1/2 entry is the middle eigenvalue. On that edge Q is a concave quadratic, with maximum (α-1)^2(1-β)^2/(16αβ), where α = g1/g2 and β = g3/g2.
   - Since F = 0 is also attained, the intermediate value theorem gives F = 1 whenever F_max ≥ 1.
   - At the claimed K, F_max = 121/96 exactly.
   - Consequence: realizability forces s1 - s2 ≥ 2 s3. This is because (s1^2 - s2^2)(s2^2 - s3^2) ≤ (s1 - s2) · 2 s1 · s2^2.
   - On the closed triangle s1 ≤ s2 + s3 we get F_max ≤ 1/4. Core 12 is therefore unrealizable throughout the region, the closed one included. This is exact, whereas the track's evidence was numerical.
7. **Numerical cross-checks of the criterion.**
   - I took 40 random spectra and drew 4000 random complex orthonormal pairs for each. No sample exceeded the formula; the largest excess was 3e-15.
   - BFGS reaches the formula within a relative 3e-10.
   - Grid maximum of F_max over the closed triangle region with m = 13: 0.2396.
   - A separate direct least-squares solve of the raw 6-edge system, with complex unknowns and the trf method, gave these least residuals:

     | State | F_max | Least residual |
     |---|---|---|
     | Claimed K | 1.26 | 1.3e-31 |
     | (1, 0.569, 0.15) | 1.1 | 9.4e-28 |
     | (1, 0.630, 0.15) | 0.9 | 5.3e-7 |
     | (1, 0.7, 0.3) | 0.12 | 1.3e-3 |
     | (1, 25/26, 1/26) | 0.24 | 5.04e-9 |

     The value at (1, 25/26, 1/26) reproduces the track's core_info residual2. These checks are numerical.

## Caveats
- In `verify_c7_results.json`, the field `part2_K.triangle_slack_float` = -1.5998 is computed from s = sqrt(eig G) before normalization. Divided by s1 = sqrt(8 + sqrt58), it is the normalized slack -0.404833 quoted above.
- The semantics are taken from the region_real docstring and the track's description. Edges are G-adjacency, and cores contain no Bob line constraints, since `n_edges` = 6 lists only Alice-Alice edges.
- The criterion in item 6 is my own derivation. Its two halves are proved in the text above. Item 7 tests the criterion numerically from both sides.
