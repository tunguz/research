# PC-1816 · Round 4 Track 3 (`rigidity4`): Four-Setting Analytic, Quantitative, and Global Rigidity Results

All deliverables in this directory (`round4/rigidity4/`) target four-setting two-qutrit configurations (projective bases and rank-one POVMs) and reversed Titov non-projective configurations. Every `exact` verifier runs on stock system `python3` (Python 3.9, standard library only, assertions enabled, zero floating-point inequalities inside proofs) in ~22 s total.

Labels follow [`../../RESULTS.md`](../../RESULTS.md): **exact** (proof or exact-arithmetic certificate), **numerical** (floating-point SDP/SOCP/optimization), **negative search** (nothing found in stated family), **literature** (external citation).

---

## Executive Summary

| # | Result | Label | Verifier / Source | Neg. controls |
|---|---|---|---|---:|
| 1 | **Explicit quantitative Hesse local rigidity (full 24D projective space):** canonical gauge `‖Δ‖_F ≤ 159/10000` (`0.0159`), single-basis `≤ 9/1000`, projector `≤ 749/100000`; **unaligned arbitrary quadruple projector radius `≤ 1/1000` (`0.0010`)** ⇒ `W(A') = ∅` over all states and all finite complex POVMs. | **exact** | [`verify_hesse_radius.py`](verify_hesse_radius.py) (Thm A) | 6/6 (combined) |
| 2 | **Explicit quantitative Hesse ball in the Haagerup 4-torus:** `0 < ‖θ‖_2 ≤ 7/100` (`0.0700` rad, containing `[-7/200, 7/200]^4`) ⇒ `W(A(θ)) = ∅` over all states and all finite complex POVMs. | **exact** | [`verify_hesse_radius.py`](verify_hesse_radius.py) (Thm B) | (included above) |
| 3 | **Global rigidity of all mutually unbiased extensions of a qutrit basis (complete 4-parameter Haagerup family):** every quadruple `(B_0, B_1, B_2, B_3)` with `B_1, B_2, B_3` each unbiased to `B_0` has `W = ∅` over all states and all finite complex POVMs *except* the Hesse MUB quadruple at `G = I/3`. Closes `4×10` and `4×11` globally in this entire 4-parameter family. | **exact** | [`verify_hadamard4_global.py`](verify_hadamard4_global.py) + [`cert_hadamard4.json.gz`](cert_hadamard4.json.gz) | 6/6 |
| 4 | **Global impossibility for three continuous 3D real `O(3)` four-basis families:** `W = ∅` over **all `O ∈ O(3)`**, all states (pure or mixed), and all finite complex POVMs for `(R1) {I, O, D_1 O, D_2 O}`, `(R2) {O, D_1 O, D_2 O, D_3 O}` (all 5 four-basis subsets of every real Cabello-type 5-basis sign-copy family), and `(R3) {I, O, O^2, O^3}` (all cyclic real quadruples, incl. 4-of-5 dodecahedron cubes). | **exact** | [`verify_real_families.py`](verify_real_families.py) + [`cert_real_families.json.gz`](cert_real_families.json.gz) | 6/6 |
| 5 | **Elementary 3-setting shared-ray exclusion & real-marginal reduction:** `W_C(A) ≠ ∅ ⇔ W_R(A) ≠ ∅` for real rays; any 4-basis quadruple where ≥3 bases share a common ray has `W = ∅`. | **exact** | §4.1 below (by hand) | — |
| 6 | **Complete classification of all 4,095 nonempty subsets of Titov's 12 four-outcome Hesse POVMs:** `k = 12` (1 subset): `W = {I/3}`, min = 4; `k = 11` (12 subsets, 1 orbit): `W = {I/3}`, **exact min = 5** over all states & arbitrary finite POVMs; `1 ≤ k ≤ 10` (4,082 subsets via 2 `k = 10` orbits): **`W = ∅`** over all states. | **exact** | [`verify_titov_reversed.py`](verify_titov_reversed.py) | 9/9 |
| 7 | **Born-weighted 4-state antidistinguishability Farkas barriers (Thm C1):** explicit rational `Q^3` ONB-antidistinguishable 4-tuples rule out the entire 10-invariant multilinear + triangle + Jensen template at `G = I/3` (6 tuples, slack `+0.136`, even with sharp real `r^4 ≥ 22/27`) and at `G = diag(1/2, 1/4, 1/4)` (6 tuples, slack `+0.065`), and match Cabello's real 4-basis identically on **all 17** symmetric Gram invariants (13 tuples, 0 sign constraints). | **exact** | [`verify_born_theorems.py`](verify_born_theorems.py) (Thm C1) | 4/4 (combined) |
| 8 | **New universal `4×B` state condition for `≤3`-outcome Bob (Thm C2):** `a^2+b^2+c^2+ab+bc+ca ≤ 1` (`a=r_{01}r_{23}, b=r_{02}r_{13}, c=r_{03}r_{12}`) yields `3(Tr G^2)^2 + 3 Tr(G^4) ≤ 1` for arbitrary finite complex Alice POVMs and `≤3`-outcome (e.g. projective) Bob POVMs. On `s_2 = s_3`, **`λ_1 ≤ 0.604459` (`s_1 ≤ 0.77747`)**, strictly beating `s_1 < s_2 + s_3` (`λ_1 < 2/3, s_1 < 0.8165`) where `T5(4)` is vacuous. Also exact 3-line all-POVM bound `∑ r_{ij}^2 ≤ 3 ⇒ Tr G^2 ≤ 1/2`. | **exact** | [`verify_born_theorems.py`](verify_born_theorems.py) (Thm C2) | (included above) |
| 9 | **Conjectured extension of `a^2+b^2+c^2+ab+bc+ca ≤ 1` to arbitrary 4-outcome Bob POVMs in `C^3`:** max `1.0000000000` across 600+ restarts (all 6 rank shapes `(2,1,1,0)..(2,2,2,2)` and exact `Au = 0` Naimark dilation; unlogged ad-hoc exploratory runs); drops strictly `< 1` when `min_t d_CFS > 0`. | **numerical** | §1.3 below (unlogged) | — |
| 10 | **Sharp real orthogonal fourth-moment bound (Thm C3):** `min_{O ∈ O(3)} ∑_{i,j} O_{ij}^4 = 11/9` (unique minimizer up to signed permutations: Cabello's `(1/3)[[1,2,2],[2,1,-2],[2,-2,1]]`), plus exhaustive 64-matrix Seidel proof that no 4 real unit vectors in `R^3` have all `r_{ij}^2 = 1/3`. | **exact** | [`verify_born_theorems.py`](verify_born_theorems.py) (Thm C3) | (included above) |
| 11 | **Exact Stinespring Riemannian subgradient search on genuinely non-projective 4-setting rank-one POVMs:** FD-verified to `1.88e-8` (`106` complex & real optimizations + tight-guard & split-ray checks). Zero non-Hesse zeros found; complex `(3,3,3,4)` minima (`τ = 0.0114` at `ov ≤ 0.95`, `0.0177` at `ov ≤ 0.85`, `0.0244` at `ov ≤ 0.65`) ride the linear split-ray cone into projective Hesse (`τ/sin θ ≈ 0.032–0.037`). Real `[3,3,3,3]` stayed at `τ ≥ 0.044702`; real `[3,3,3,4]` at `τ ≥ 0.045179`. | **negative search** / **numerical** | [`povm_subgrad.py`](povm_subgrad.py) + [`povm_subgrad_results.json`](povm_subgrad_results.json) | FD check |

**Shared-state convention (applies to every `exact` theorem below):** For any mixed two-qutrit state `ρ_AB = ∑ p_k |ψ_k⟩⟨ψ_k|` (`p_k > 0`), a zero-error quantum strategy must succeed with zero error on every pure component `|ψ_k⟩`. Each pure component yields a single nonzero trace-one PSD marginal `G = ρ_A^T ⪰ 0` (`Tr G = 1`, including rank-1 and rank-2 states). Every Bob POVM refines to rank-one effects `|v⟩⟨v|`, and excluding Alice word `w = (a_x)` means `G ∈ K(w) := ∑_x PSD(a_x^⊥)`. Every `exact` infeasibility certificate produces Hermitian duals `H_w ∈ K(w)^*` (PSD on every `a_x^⊥`) with `M = −∑ H_w ≻ 0` (strictly positive definite by Sylvester's criterion), contradicting `0 < Tr(M G) ≤ 0` for *every* nonzero `G ⪰ 0`. Because Hesse, the Haagerup family, all real families, and Titov's 12 POVMs are closed under complex conjugation, all statements hold identically in Alice's projector convention and steered-ray convention.

---

## 1. Born-Weighted 4-State Antidistinguishability: Exact Barriers & New Universal `4×B` State Condition

For `G ≻ 0` (`Tr G = 1`) and any four rank-one POVMs `E_{x,a} = w_{x,a} |a⟩⟨a|` (`∑_a E_{x,a} = I`), drawing word `w` with Born weight `p(w) = ∏_x Tr(E_{x, w_x} G)` produces steered pure states `|ψ_x⟩ = G^{1/2}|a_x⟩ / √(⟨a_x|G|a_x⟩)` with `E_Born[|ψ_x⟩⟨ψ_x|] = G`, and `G ∈ K(w)` iff `(|ψ_0⟩, |ψ_1⟩, |ψ_2⟩, |ψ_3⟩)` is antidistinguishable (`I ∈ ∑_{x=0}^3 PSD(ψ_x^⊥)`). Write `r_{ij} = |⟨ψ_i|ψ_j⟩|`, `t_{ijk} = ⟨ψ_i|ψ_j⟩⟨ψ_j|ψ_k⟩⟨ψ_k|ψ_i⟩`, and `q_{abcd} = ⟨ψ_a|ψ_b⟩⟨ψ_b|ψ_c⟩⟨ψ_c|ψ_d⟩⟨ψ_d|ψ_a⟩`.

Exact Hesse MUB feature orbits at `G = I/3` (`81 = 72 + 9` words):
- **72-word orbit** (each covered by 1 Titov POVM): `∑ r_{ij}^2 = 2`, `∑ Re(t_3) = 1/2`, `∑ Re(q_4) = 1/6`, `∑ r_{ab}^2 r_{cd}^2 = 1/3`, `∑ r_{ij}^4 = 2/3`, `∑ Re(t_3)^2 = 1/12`, `∑ Im(t_3)^2 = 7/108`.
- **9-word orbit** (each covered by 8 Titov POVMs): `∑ r_{ij}^2 = 2`, `∑ Re(t_3) = 0`, `∑ Re(q_4) = −1/3`, `∑ r_{ab}^2 r_{cd}^2 = 1/3`, `∑ r_{ij}^4 = 2/3`, `∑ Re(t_3)^2 = 0`, `∑ Im(t_3)^2 = 4/27`.
- **Born averages:** `E[∑ r_{ij}^2] = 6 Tr G^2 = 2`, `E[∑ Re(t_3)] = 4 Tr G^3 = 4/9`, `E[∑ Re(q_4)] = 3 Tr G^4 = 1/9`, `E[∑ r_{ab}^2 r_{cd}^2] = 3 (Tr G^2)^2 = 1/3`.

### 1.1 Exact Farkas No-Go Barrier — Theorem C1 (`exact`, [`verify_born_theorems.py`](verify_born_theorems.py))

Unlike `3×B` (where CFS `d = ∑ r_{ij}^2 + 2 r_{12} r_{23} r_{13} − 1 ≤ 0` gives `E_Born[d] ≥ 2/9 > 0`), **low-degree symmetric Gram-invariant Born-weighted inequalities cannot close `4×B` near `G = I/3` — in either `C^3` or `R^3`:**

- **(a) Universal multilinear + triangle + Jensen template at `G = I/3`:** Consider any inequality `f(w) ≤ 0` in the 10-feature span `(1, ∑ r_{ij}^2, ∑ Re t_3, ∑ |t_3|, ∑ Re q_4, ∑ |q_4|, ∑ r_{ab}^2 r_{cd}^2, ∑ r_{ij}^4, ∑ r_{ij}^2 r_{ik}^2, ∑ Re(t_3)^2)` with nonnegative coefficients on the 5 triangle/Jensen-lower-bounded terms (`|t_3|, |q_4|, r^4, r^2 r'^2_{adj}, Re(t_3)^2`). Six explicit rational unit 4-tuples in `Q^3` (each excluded by the standard ONB `{e_0, e_1, e_2, 0}` via Pythagorean triples/quadruples) with exact positive rational weights summing to `1` match `E_Born(I/3)` *identically* on the 5 multilinear terms and *strictly exceed* all 5 positive-sign bounds (min slack `+0.136065`), **even when strengthening `E[∑ r_{ij}^4]` from the universal `2/3` to the sharp real-orthogonal `6·(11/9)/9 = 22/27`**. Hence `E_Born_lb[f](I/3) ≤ ∑ λ_m f(w_m) ≤ 0`.
- **(b) Non-maximal state `G = diag(1/2, 1/4, 1/4)` (`Tr G^2 = 3/8`):** Six explicit rational `Q^3` ONB-antidistinguishable 4-tuples prove the identical barrier with min slack `+0.064786`.
- **(c) Unconstrained 17-invariant barrier on a *dead* real configuration:** For Cabello's real 4-basis `{I, M, D_1 M, D_2 M}` (`M = (1/3)[[1,2,2],[2,1,-2],[2,-2,1]]`, which has `W = ∅` with `τ = 0.0958`), 13 explicit rational `Q^3` ONB-antidistinguishable 4-tuples with exact positive rational weights summing to `1` **equal its exact Born average on all 17 symmetric Gram invariants simultaneously** (adding `∑ r_{ij}, ∑ r_{ij}^3, ∑ Im(t_3)^2, ∑ |t_3|^2, ∑ (r_{ij}^2+r_{jk}^2+r_{ki}^2) Re t_{ijk}, ∑ (r_{il}^2+r_{jl}^2+r_{kl}^2) Re t_{ijk}, e_3(Gram_4)`, with **zero** sign constraints). (Modulo the three exact `C^3` identities `det(Gram_4) = 0`, `Re(t_3)^2 + Im(t_3)^2 = |t_3|^2`, `e_3(Gram_4) = 4 − 2 ∑ r^2 + 2 ∑ Re t_3`, the real space has rank 13.)

**Numerical extension diagnostic (`numerical`):** Adding sorted overlaps `r^2_{(0..5)}`, Gram eigenvalues `λ_{1..3}, λ_{1..3}^2`, and triple CFS values `d_CFS^{(0..3)}, ∑ (d_CFS)_+` (all combined, `max min E_Born = 0.000000`), or pure degree-`≤ 8` symmetric polynomials (`0.000000`), still gave zero separation across 61 real and 60 Haar complex 4-bases against 50,000 sampled antidistinguishable 4-tuples. Only when including the degree-12/6 product invariants `∏_{i<j} r_{ij}^2` and `∏_{i<j} r_{ij}` (which vanish whenever any pair is orthogonal) did a 5-round adversarial cutting-plane LP retain a tiny residual `E_Born ≈ +8.1e-4` on Cabello's real 4-basis against adversarial max `+1.8e-4` (still uncertified and not yet a uniform bound).

### 1.2 New Universal `4×B` State Condition for `≤3`-Outcome Bob — Theorem C2 (`exact`, [`verify_born_theorems.py`](verify_born_theorems.py))

**Lemma (4-state antidistinguishability with an antidistinguishable triple).** *Let `|ψ_0⟩, …, |ψ_3⟩` be unit vectors in `C^d` (`d ≥ 1`) such that at least one triple (WLOG `{0,1,2}`) is antidistinguishable. Write `a = r_{01} r_{23}`, `b = r_{02} r_{13}`, `c = r_{03} r_{12}`. Then*
$$a^2 + b^2 + c^2 + ab + bc + ca \;\le\; 1.$$

*Proof (complete, elementary, checked symbolically over `Q`).* Let `Q = (I_3 + J_3)/2` so `y^T Q y = a^2+b^2+c^2+ab+bc+ca` for `y = (a, b, c)^T`. Its positive square root `Q^{1/2} = (I_3 + J_3/3)/√2` has *strictly positive* entries (`4/(3√2)` diagonal, `1/(3√2)` off-diagonal), and `Q^{-1} = 2 I_3 − J_3/2`. Let `M` have rows `r_{01} ⟨ψ_2|`, `r_{02} ⟨ψ_1|`, `r_{12} ⟨ψ_0|`, and choose unit phases `D_φ = diag(e^{i φ_k})` so `D_φ M |ψ_3⟩ = y`. For any unit `w ∈ C^3`, letting `A = D_φ M M^* D_φ^*`:
$$w^* Q^{1/2} A Q^{1/2} w \;\le\; |Q^{1/2} w|^T |A| |Q^{1/2} w| \;\le\; (Q^{1/2} |w|)^T |A| (Q^{1/2} |w|) \;\le\; \lambda_{\max}(Q^{1/2} |A| Q^{1/2}).$$
Here `|A| = diag(r_{01}^2, r_{02}^2, r_{12}^2) + p (J_3 − I_3)` with `p = r_{01} r_{02} r_{12}`. By CFS (`literature`; `RESULTS.md` §1), `d := 1 − r_{01}^2 − r_{02}^2 − r_{12}^2 − 2p ≥ 0` (so `p ≤ 1/8` by AM–GM). Scaling `(r_{01}, r_{02}, r_{12})` up only increases entries of the nonnegative matrix `|A|`, hence increases `λ_max(Q^{1/2}|A|Q^{1/2})`, so WLOG `d = 0`. Checking Sylvester minors of `Q^{-1} − |A|`:
- `m_1 = 3/2 − r_{01}^2 ≥ 1/2 > 0`;
- `m_2 = (3/2 − r_{01}^2)(3/2 − r_{02}^2) − (1/2 + p)^2 ≥ 9/4 − (3/2)(r_{01}^2+r_{02}^2) − (5/8)^2 ≥ 3/4 − 25/64 > 0`;
- `2 det(Q^{-1} − |A|) = 2(1−p)(2+p) d + (3q − 2p − 19p^2 − 8p^3)` (`q = r_{01}^2 r_{02}^2 + r_{02}^2 r_{12}^2 + r_{12}^2 r_{01}^2`), verified symbolically over `Q`. At fixed `s_2 = 1 − 2p` and `p`, minimizing `q` over three nonnegative roots `(r_{01}^2, r_{02}^2, r_{12}^2)` of `T^3 − s_2 T^2 + q T − p^2 = 0` shifts the cubic downward until a double root forms (`r_{01} = r_{02} = t`), where `d = 0` gives `r_{12} = 1 − 2t^2` (`t ∈ [0, 1/√2]`), and exact factorization yields
$$2 \det(Q^{-1} - |A|) \;=\; 4\, t^2 (1 - t^2)^2 (1 - 4t^2)^2 (1 + t^2) \;\ge\; 0.$$
Thus `|A| ⪯ Q^{-1}`, so `y^T Q y = ‖Q^{1/2} D_φ M |ψ_3⟩‖_2^2 ≤ 1`. Equality holds at `(e_0, e_0, e_1, e_1)` (`t = 0`) and `((0,1,1)/√2, (1,0,1)/√2, (1,1,0)/√2, (1,1,1)/√3)` (`t = 1/2`). □

**Corollary (Universal `4×B` state condition for `≤3`-outcome Bob).** *In any perfect two-qutrit `4×B` game where Alice has 4 arbitrary finite complex POVMs (any outcome counts), Bob has any number `B` of complex POVMs each with at most 3 outcomes (e.g. projective bases), and the shared state (pure or mixed) has pure-component marginal `G` (`Tr G = 1`), by pigeonhole every 4-ray Alice word leaves at least one ray unused by its excluding 3-outcome Bob POVM, so `a^2+b^2+c^2+ab+bc+ca ≤ 1` holds for every word. Taking the Born expectation (`E[a^2+b^2+c^2] = 3(Tr G^2)^2`, `E[ab+bc+ca] = E[∑_{4\text{-cycles}} |q_4|] ≥ E[∑ Re(q_4)] = 3 Tr(G^4)`) yields:*
$$3\,(\operatorname{Tr} G^2)^2 + 3\,\operatorname{Tr}(G^4) \;\le\; 1 \quad\Longleftrightarrow\quad 9\,(\operatorname{Tr} G^2)^2 - 6\,\operatorname{Tr}(G^2) + 8\,\operatorname{Tr}(G^3) \;\le\; 1.$$
On the symmetric slice `G = diag(λ_1, (1−λ_1)/2, (1−λ_1)/2)` (`s_2 = s_3`), this reads `(81 λ_1^4 − 84 λ_1^3 + 78 λ_1^2 − 36 λ_1 + 1)/8 ≤ 0` (strictly increasing on `(1/3, 1]` since its derivative factors as `12(3λ_1−1)(9λ_1^2−4λ_1+3) > 0`), forcing **`λ_1 ≤ λ_1^* ∈ (0.604458, 0.604459)`** (`s_1 < 0.77747`). This strictly improves `s_1 < s_2 + s_3` (`λ_1 < 2/3 = 0.666667`, `s_1 < 0.8165`), while `T5(4)` (`RESULTS.md` §1) gives *zero* constraint on `s_2 = s_3` (witness: `G = diag(16/25, 9/50, 9/50)` satisfies both `s_1 < s_2 + s_3` and `T5(4)` yet violates our bound).

**Two elementary all-POVM inequalities (`exact`, 3 lines each):**
1. *All-POVM quadratic bound:* For *any* 4 antidistinguishable states in `C^3` (`I = ∑_{k=0}^3 M_k`, `M_k ∈ PSD(ψ_k^⊥)`), `0 ⪯ M_k ⪯ I − P_k` gives `∑_{k=0}^3 P_k ⪯ 3 I_3`. Maximizing `Tr(S^2) = ∑ λ_i^2` over `∑ λ_i = 4`, `0 ≤ λ_i ≤ 3` hits `(3, 1, 0)` (`Tr(S^2) ≤ 10`), giving **`∑_{i<j} r_{ij}^2 ≤ 3`**. Born weighting gives `Tr(G^2) ≤ 1/2`, which by the verified Heron identity `1 − 2 Tr(G^2) = (s_1+s_2+s_3)(s_1+s_2−s_3)(s_1−s_2+s_3)(−s_1+s_2+s_3)` recovers `s_1 ≤ s_2 + s_3`.
2. *Constructive rank-1 negative dual:* Setting `H = (‖v‖^2 − min_k |⟨ψ_k|v⟩|^2) I_3 − |v⟩⟨v| ∈ K(w)^*` gives `Tr(H) = 2‖v‖^2 − 3 min_k |⟨ψ_k|v⟩|^2`, hence any antidistinguishable 4-tuple in `C^3` satisfies `min_k |⟨ψ_k|v̂⟩|^2 ≤ 2/3` for every unit `v̂ ∈ C^3` (tight at both `((0,1,1)/√2, …, (1,1,1)/√3)` and Hesse-like cones `√(2/3) e_0 + √(1/3) w_k`).

### 1.3 Conjectured All-POVM Extension (`numerical`)

Using both all six rank decompositions `(rank M_0, …, rank M_3) ∈ {(2,1,1,0), (2,2,0,0), (2,1,1,1), (2,2,1,1), (2,2,2,1), (2,2,2,2)}` (`30` BFGS starts each) and the exact Naimark characterization of rank-1 antidistinguishability in `C^3` (`4×4` zero-diagonal matrix `A` with unit rows and `A u = 0` for `u ∈ R_+^4 \ {0}`, `G = A A^*`; `200` real + `200` complex + `210` fixed-`u` restarts; separate unlogged ad-hoc exploratory numerical runs, not archived in a JSON receipt), `a^2 + b^2 + c^2 + ab + bc + ca` **never exceeded `1.0000000000`**. Moreover, constraining `min_{triple} d_CFS ≥ δ` pushes the maximum strictly down: `0.941` (`δ = 0.01`), `0.872` (`δ = 0.05`), `0.746` (`δ = 0.10`), `0.663` (`δ = 0.20`). Note the weaker spectral relaxation `0 ⪯ q_k ⪯ 1, ∑ q_k P_k ⪯ (∑ q_k − 1) I_3` fails at `1.286` (near `(u, v, v, u)` with `|⟨u|v⟩|^2 ≈ 0.13`), and in `C^4` the inequality fails (`32/27 > 1` on `(1,1,1,1) − e_k`). Thus a full 4-outcome proof in `C^3` remains an open conjecture that would immediately upgrade Theorem C2 to arbitrary-outcome Bob POVMs.

---

## 2. Explicit Quantitative Local Rigidity Around Hesse (`exact`, [`verify_hesse_radius.py`](verify_hesse_radius.py))

Upgrades [`review/MUB_LOCAL_RIGIDITY.md`](../../review/MUB_LOCAL_RIGIDITY.md) from an unquantified compactness theorem to an explicit all-state, all-POVM theorem with **no compactness, no matrix logarithms, no implicit function theorem, and no floating-point bounds**, verified over `Q(√3)` via exact `LDL^T` factorizations.

### Method: Second-Order Dual-Cone Perturbation
Using the seed dual `H_0 = [[-1,-1,0],[-1,0,0],[0,0,1]]` on word `(e_0, (1,1,1), (1,1,ω), (1,1,ω^2))` (note `verify_mub_local.py`'s matrix `H` is `6` times a Clifford conjugate of `H_0`), the unique decomposition `I = ∑_{x=0}^3 R_x` has `R_0 = diag(0,1,0)` and `R_k = (1/3) v_k v_k^*` with `v_k = (1, 0, −ω^{k-1})` (`r_x = Tr R_x = μ_x = (1, 2/3, 2/3, 2/3)`). The closed-form linear solver
$$M(t_0, t_1, t_2, t_3) = \begin{pmatrix} m_s & 0 & m_{02} \\ 0 & t_0 & 0 \\ m_{02}^* & 0 & m_s \end{pmatrix}, \quad m_s = \frac{t_1+t_2+t_3}{2}, \quad m_{02} = -(t_1 + \omega^2 t_2 + \omega t_3),$$
satisfies `Tr(R_x M) = t_x` identically and `Tr(M) = ∑ t_x`. For perturbed unitaries `U_x = I + Δ_x`, writing the exact algebraic split `Δ_x = K_x + S_x` (`K_x = (Δ_x − Δ_x^*)/2` anti-Hermitian, `S_x = −(1/2) Δ_x^* Δ_x = (1/2) K_x^2 − (1/2) S_x^2` Hermitian, commuting with `K_x` by unitarity):
1. Set `M_1(K) = M(−Tr([R_x, H_0] K_x))` (cancels first-order `(0,0)` plane entry; `Tr M_1 = −∑ Tr([R_x, H_0] K_x)`).
2. Set `M_2(K) = M(r_x (|b_x|^2/μ_x − e_{x,0}^* c_{2,x}(K) e_{x,0}))` where `c_{2,x} = (1/2)[[H_0, K_x], K_x] + [M_1, K_x]`.
3. By exact 2×2 Schur complement and polynomial degree-3 unitary remainder bounds (`‖R_3(Δ_x, H_0)‖_op ≤ (d^3 + d^4/2)‖H_0 − c_0 I‖_op`), `H_0 + M_1 + M_2 + ε_3 I ∈ K(w')^*` with **cubic** `ε_3 = O(r^3)` — eliminating the `O(r^{3/2})` primal-stability loss and cutting the `O(r^2)` coefficient by **11×** (full 24D) / **25×** (Haagerup 4-torus).
4. Gauge alignment: left-multiply by `(B'_0)^*` (`B'_0 = I`), apply diagonal phase `Φ` making `B'_1[:,0]` strictly positive real, and multiply columns of `B'_x` by phases making `(B_x^* B'_x)_{jj} > 0` (which automatically leaves `B'_1[:,0]` untouched since `⟨(1,1,1)/√3, B'_1[:,0]⟩ > 0`!). Subtracting the exact traceless diagonal `C_err = i√3 diag(c_j − c̄)` (`c_j = Im((K_1 u)_j) = −Im((S_1 u)_j)`) preserves zero diagonal in `B_1 = F_0` and satisfies `‖C_err‖_F ≤ (√3/2) r^2`.
5. Applying all 72 Clifford translates (partitioned into 8 Weyl blocks of 9 with exact zero sum), exact `Q(√3)` elimination checks `L_D^T L_K = 0`, `L_D^T L_D = 36 W_D`, and `L_K^T L_K ≻ (3803/1000) W_K`.

### Proved Radii (`exact`, all verified by `python3 -B verify_hesse_radius.py`, ~14 s)
- **Theorem A (Full 24D projective space, all shared states, all finite complex POVMs):**
  - Canonical gauge unitary displacement: `0 < √(∑_{x=1}^3 ‖U_x − I‖_F^2) ≤ 159/10000` (**`0.0159`**) ⇒ `W(A') = ∅`.
  - Canonical gauge single-basis norm: `max_{x=1,2,3} ‖U_x − I‖_F ≤ 9/1000` (**`0.0090`**) ⇒ `W(A') = ∅`.
  - Canonical gauge projector norm: `max_{x,a} ‖P'_{x,a} − P_{x,a}‖_F ≤ 749/100000` (**`0.00749`**) ⇒ `W(A') = ∅`.
  - **Unaligned arbitrary quadruples:** `max_{x,a} ‖P'_{x,a} − P_{x,a}‖_F ≤ 1/1000` (**`0.0010`**) (and inequivalent to Hesse) ⇒ `W(A') = ∅` (aligned projector shift verified `≤ 0.007480 < 0.00749`). *Exact theorem covering the `10^{-3}` perturbation regime numerically tested in `review/README.md`.*
- **Theorem B (Specialized Haagerup 4-torus ball, exact `Q(√3)` LP duals):**
  - For `A(θ) = (I, F_0, diag(1, e^{ia_1}, e^{ib_1}) B_2, diag(1, e^{ia_2}, e^{ib_2}) B_3)`, **`0 < ‖θ‖_2 ≤ 7/100` (`0.0700` rad)** ⇒ `W(A(θ)) = ∅` (contraction ratio `0.88987 < 1`, `D_c = 4.0809, D_m = 2.4150`). Contains the 4-cube `[-7/200, 7/200]^4 = [-0.035, 0.035]^4`.
- **Negative controls:** 6/6 rejected (`C_trM2` tightened to `198/100`, `λ_K` tightened to `381/100`, `ρ_A = 18/1000`, `ρ_B = 9/100`, swapped LP sign basis, `C_e11[0] = 15/10`).

---

## 3. Global Rigidity of the Complete 4-Parameter Haagerup Family (`exact`, [`verify_hadamard4_global.py`](verify_hadamard4_global.py))

**Elementary 3×3 Haagerup Lemma (self-contained, 5 lines).** *Every `3×3` unitary `U` unbiased to `I` (`|U_{jk}| = 1/√3`) equals `D_L F_0 D_R` (up to swapping columns 1 and 2) for diagonal unitaries `D_L, D_R`.*
*Proof.* Multiply rows and columns by unit phases so row 0 and column 0 of `√3 U` are `(1, 1, 1)`. Orthogonality of row 1 to row 0 gives `1 + α + β = 0` with `|α| = |β| = 1`; the unique intersection of `|z| = 1` and `|z + 1| = 1` is `{ω, ω^2}`, so swapping columns 1 and 2 gives `(1, ω, ω^2)`. The same argument on column 1 fixes row 2's `(2,1)` entry to `ω^2`, and orthogonality of row 2 to row 0 forces `(2,2) = ω`, giving `F_0`. □

Hence **every** quadruple `(B_0, B_1, B_2, B_3)` of orthonormal bases of `C^3` in which `B_1, B_2, B_3` are each mutually unbiased with `B_0` reduces (setting `B_0 = I`, `B_1 = F_0`) to `A(a_1, b_1, a_2, b_2) = (I, F_0, B(a_1, b_1), B(a_2, b_2))` where `B(a, b) = diag(1, e^{ia}, e^{ib}) F_0`.

### Exact Symmetry Reduction (Factor `648 = 9 × 72`)
1. Left-multiplying `F_0` by `Z = diag(1, ω, ω^2)` cyclically shifts its columns, so `B(a + 2π/3, b − 2π/3) = B(a, b)` as ray sets. Setting `a_k = 2π (x_k / 3)` and `b_k = 2π (y_k − x_k / 3)` identifies the entire parameter space with the unit 4-torus **`u = (x_1, y_1, x_2, y_2) ∈ (R/Z)^4`** (factor `9`).
2. Five elementary equivalences generate an exact **72-element subgroup `G ⊂ GL(4, Z)`** (`|det g| = 1`): swap `B_2 ↔ B_3`, swap `B_1 ↔ B_2` via `diag(1, e^{-ia_1}, e^{-ib_1})`, complex conjugation `(a,b) → (−a,−b)`, coordinate swap `e_1 ↔ e_2` (`x' = 3y − x, y' = y`), and cyclic shift `X` (`x' = x − 3y, y' = x − 2y`). The Hesse MUB orbit in `(R/Z)^4` has size **2**: `h_0 = (0, 1/3, 0, 2/3)` and `h_1 = (0, 2/3, 0, 1/3)` (stabilizer order 36).

### Exact Zero-Float Branch-and-Bound Proof
The continuous `Z^4`-periodic triangle-wave potential `Φ(u) = 100 tri(y_1 − 7/100) + 73 tri(y_2 − 23/100) + 19 tri(x_1 − 13/100) + 11 tri(x_2 − 19/100)` (`tri(z) = min(z mod 1, 1 − (z mod 1))`) attains its minimum on every finite `G`-orbit. Our exact dyadic binary partition tree [`cert_hadamard4.json.gz`](cert_hadamard4.json.gz) (2.84 MB, built by [`build_hadamard4_cert.py`](build_hadamard4_cert.py) in 191.9 s) covers `[0, 1]^4` with exact volume `1` (`max_depth = 40`, `B = 40,669` splits):
- **`S = 15,233` symmetry leaves:** proved `Φ(g(u)) < Φ(u)` for all `u` in the closed box via exact `Fraction` interval arithmetic with affine kink-free cancellation (plus midpoint direct evaluation cross-check).
- **`H = 214` Hesse-ball leaves:** proved entire closed box satisfies `‖θ‖_2 ≤ 7/100` rad around `h_0` or `h_1` (mod `Z^4`), closed by Theorem B (`verify_hesse_radius.py`). Positive control confirms **all 4 boundary representatives** `(x_1, y_1, x_2, y_2)` (`x_1, x_2 ∈ {0, 1}`) of the `Φ`-minimizing Hesse point land in `H` leaves. *(Self-audit note: an initial run showed `H = 0`, catching a missing `−slope · shift` constant in the affine symmetry envelope; fixing it immediately made the verifier reject the old certificate and produced the valid `H = 214` certificate.)*
- **`D = 25,223` robust dual leaves** (avg `9.17` active words/leaf, `231,233` total dual checks): integer Hermitian `H_w ∈ M_3(Z[i])` verified PSD on unperturbed `e_{w_0}^⊥` and `f_{w_1}^⊥`, and via exact 2-plane-only Gershgorin pullback `P_{f_{w_x}^⊥}(H'_x − t_x I) ⪰ 0` (`x = 2, 3`) in pure arbitrary-precision integer `Z[√3]` arithmetic, with `π` bracketed to `< 3×10^{-18}` by Machin's formula and `cos/sin` via quadrant-reduced degree-18 alternating Taylor polynomials (`|e^{i 2π q} − z| ≤ 10^{-12}`, `962` unique cached angles), and `−∑ H_w ≻ 0` by exact `Z[i]` Sylvester's criterion.
- **Replay:** `5.26 s` on stock `python3 -B`; 6/6 negative controls rejected. Independently cross-checked against `numpy.linalg.eigvalsh` on `5,000/5,000` random Fourier plane checks and `300/300` random points in `[0, 1]^4`.

**Corollary (`exact`).** Combined with `verify_mub_state.py` (`W = {I/3}` and exact minimum `12` for Hesse), **no `4×10` or `4×11` game exists** (at any shared state, pure or mixed, with arbitrary finite complex Bob POVMs) when Alice uses 4 projective bases where 3 bases are each unbiased to the 4th.

---

## 4. Real Four-Basis Configurations in `R^3`

### 4.1 Exact Elementary Reductions & Fourth-Moment Bound (`exact`)
- **Real-marginal reduction:** If every ray `a_x` lies in `R^3` and `G = ∑ S_x` with `S_x ∈ PSD_C(a_x^⊥)`, taking real parts gives `Re(G) = ∑ Re(S_x)` with `Re(S_x) ∈ PSD_R(a_x^⊥)`. Conversely, any real symmetric `H` PSD on real `a_x^⊥` satisfies `z^* H z = u^T H u + v^T H v ≥ 0` on complex `z = u + i v ∈ a_x^⊥`. Thus `W_C(A) ≠ ∅ ⇔ W_R(A) ≠ ∅`.
- **Three-bases-sharing-a-ray exclusion (valid in `C^3`):** If `B_0, B_1, B_2` all contain a common unit ray `v`, then for every ray `a ∈ B_3` the word `(v, v, v, a)` forces `G ∈ PSD(v^⊥) + PSD(a^⊥)`. For `G ≻ 0` (`rank G = 3`, required by `s_1 < s_2 + s_3`), 2-state antidistinguishability of `G^{1/2}v, G^{1/2}a` forces `⟨v|G|a⟩ = 0` for all `a ∈ B_3`, contradicting that `B_3` spans `C^3` and `G|v⟩ ≠ 0`. Thus `W = ∅`.
- **Theorem C3 — Sharp real orthogonal fourth-moment bound (`exact`, [`verify_born_theorems.py`](verify_born_theorems.py)):** Using Euler–Rodrigues unit quaternions `q = (w, x, y, z)` (`a=w^2, b=x^2, c=y^2, d=z^2 ≥ 0`, `det = −1` reduces via `−O ∈ SO(3)`), exact polynomial expansion yields:
  $$9 \sum_{i,j=0}^2 O_{ij}^4 - 11 (w^2+x^2+y^2+z^2)^4 \;=\; 16\,(s_1^4 - 9 s_1^2 s_2 + 36 s_2^2 - 54 s_1 s_3 + 432 s_4) \;=:\; 16\,P(a,b,c,d).$$
  Normalizing `s_1 = 1` and holding `d`, `u = a+b+c = 1−d`, and `v = ab+bc+ca` fixed leaves `s_1, s_2` constant and makes `P = const + 54(8d − 1)(abc)` *affine* in `abc`. On the constant-`abc` slice `d = 1/8`, `P(a,b,c,1/8) = 36(v − 7/64)^2 + 1/64 ≥ 1/64 > 0` (in particular `P(3/8+t, 3/8−t, 1/8, 1/8) = 36t^4 − 9t^2 + 37/64 > 0`), so no minimizer has `d = 1/8`. For `d ≠ 1/8`, the slope `54(8d − 1)` is strictly nonzero (negative for `d < 1/8`, pushing `abc` *up* to a double root; positive for `d > 1/8`, pushing `abc` *down* to `0` or a double root), so every global minimizer has either a zero coordinate or two equal coordinates: (i) if `d = 0`, `P(a,b,c,0) = 1 − 9v + 36v^2 − 54 abc` strictly decreases in `abc`, maximizing `abc` at `b = c` where `P(1−2c, c, c, 0) = (1−6c)^2(1−3c)^2 ≥ 0` (zeros only at `c = 1/6, 1/3`); (ii) if `c = d` (`a+b = 1−2c`, `p = ab ≥ 0`), `P(a,b,c,c) = 36 p^2 + 9(24c^2+4c−1) p + (1−6c)^2(1−3c)^2`: for `c ≥ 7/48` we have `24c^2+4c−1 ≥ 3/32 > 0` so `P ≥ (1−6c)^2(1−3c)^2` (zeros only at `p = 0, c ∈ {1/6, 1/3}`), while for `0 ≤ c < 7/48` completing the square yields `16 P(a,b,c,c) = 9(8p+24c^2+4c−1)^2 + (12c−1)^2(7−48c) ≥ 0`, vanishing uniquely at `c = 1/12, p = 1/16`, i.e., `{a,b} = {9/12, 1/12}`. (The five 2-value specializations verified in `verify_born_theorems.py` are `P(t,0,0,0) = t^4`, `P(t,1,0,0) = (t^2 − 5t/2 + 1)^2 + (63/4)t^2 > 0`, `P(t,1,1,0) = (t−4)^2(t−1)^2`, `P(t,1,1,1) = t(t−9)^2(t+3)`, `P(t,t,1,1) = 16 P(t,1,0,0)`.) Thus **`min_{O ∈ O(3)} ∑ O_{ij}^4 = 11/9`**, attained exclusively at permutations of `(1,1,1,0), (4,1,1,0), (9,1,1,1)` — all giving signed permutations of Cabello's `(1/3)[[1,2,2],[2,1,−2],[2,−2,1]]`.
- **No real equiangular `1/√3` quadruple:** Exhaustive check of all `2^6 = 64` `4×4` Seidel sign matrices `S` (3 characteristic polynomials: `x^4 − 6x^2 ± 8x − 3` and `x^4 − 6x^2 + 5`) proves `det(√3 I + S) ≠ 0`, so no 4 real unit vectors in `R^3` have all `r_{ij}^2 = 1/3`.

### 4.2 Exact Global Impossibility on Three Continuous 3D Real `O(3)` Families (`exact`, [`verify_real_families.py`](verify_real_families.py))

Let `D_1 = diag(−1,1,1), D_2 = diag(1,−1,1), D_3 = diag(1,1,−1)`. Using pure integer Euler–Rodrigues quaternions (**zero floats, zero trig, zero `π`, zero `√3`**), real symmetric integer dual matrices `H_w` (6 ints/word), and the exact 1-line Lipschitz bound `‖O(q) − O(q_0)‖_op ≤ 2‖q − q_0‖_2 / √(‖q‖_2 ‖q_0‖_2)` (plus telescoping `‖O^k − O_0^k‖_op ≤ k‖O − O_0‖_op`), [`cert_real_families.json.gz`](cert_real_families.json.gz) (1.28 MB, built in 93.9 s, replayed in **1.24 s**) proves **`W = ∅` for ALL `O ∈ O(3)`**, all shared states (pure or mixed), and all finite complex opposing POVMs for:

| Family | Chart covering all `O ∈ O(3)` | Splits `B` | Simplex skips `X` | Dual leaves `D` | Avg words/leaf | Total duals | Max depth |
|---|---|---:|---:|---:|---:|---:|---:|
| **`R1`:** `{I, O, D_1 O, D_2 O}` | `w=1, (x,y,z) ∈ [0,1]^3` | 3,350 | 0 | 3,351 | 5.36 | 17,957 | 15 |
| **`R2`:** `{O, D_1 O, D_2 O, D_3 O}` | `w=1, 0 ≤ x ≤ y ≤ z ≤ 1` | 1,534 | 379 | 1,156 | 6.29 | 7,276 | 17 |
| **`R3`:** `{I, O, O^2, O^3}` (w-chart) | `w=1, 0 ≤ x ≤ y ≤ z ≤ 1` | 9,524 | 1,219 | 8,306 | 5.36 | 44,517 | 18 |
| **`R3`:** `{I, O, O^2, O^3}` (z-chart) | `z=1, 0 ≤ w ≤ 1, 0 ≤ x ≤ y ≤ 1` | 18,818 | 1,007 | 17,812 | 5.08 | 90,523 | 18 |

Together `R1` and `R2` close **every** 4-basis subset of **every** continuous Cabello-type real 5-basis sign-copy family `{I, O, D_1 O, D_2 O, D_3 O}` (extending `attack` §3.3's finite rational denominator search to all of `O(3)` for 4 bases); `R3` closes all cyclic real 4-basis quadruples (including 4 of the 5 dodecahedron inscribed cubes, where `τ = 0.0828`). *(Chart completeness note: for `R2`, odd conjugations flip `xyz`, so sorting `0 ≤ x ≤ y ≤ z ≤ 1` uses the two-sided signed-permutation symmetry `O → S O T` (`S, T ∈ SO(3)` signed permutations: `S` permutes `{I,D_1,D_2,D_3}` and `T` permutes/sign-flips columns of all 4 bases) via cyclic `C_1` plus exact 2-case reduction `q' = (1+y, x−z, x+z, 1−y)` for `x+y+z ≤ 1` and `(1+x+y−z, x+y+z−1, 1−x+y+z, 1+x−y+z)` for `x+y+z ≥ 1`, verified identically in `Z[w,x,y,z]` inside `verify_quaternion_identities()`.)* Verified 6/6 negative controls + `240/240` independent NumPy random-point cross-checks. *(Note: the full 9D space `SO(3)^3` remains open globally; exact-subgradient search stays at `τ ≥ 0.044702`, §6.)*

---

## 5. Exact Classification of All 4,095 Nonempty Subsets of Titov's 12 Hesse POVMs (`exact`, [`verify_titov_reversed.py`](verify_titov_reversed.py))

Verified over `Z[ω]` in `< 0.5 s` (9/9 negative controls rejected). Titov's 12 four-outcome rank-one POVMs `P_y = {|L_y⟩⟨L_y|} ∪ {(2/3)|p⟩⟨p| : p ∈ SIC, p ⊥ L_y}` are preserved by the Clifford group `⟨X, Z, F, diag(1,1,ω)⟩` and complex conjugation.

- **`k = 12` (1 subset):** `W = {I/3}`, certified by the single 6-ray word `(0, 3, 6, 13, 14, 17)` (`e_0, (1,1,1), (1,1,ω), (1,−ω,0), (1,−ω^2,0), (1,0,−ω^2)`) and tiny traceless dual `H = [[−2,−2,ω],[−2,1,ω],[ω^2,ω^2,1]]`, whose 18 conjugates `Weyl(H) ∪ Weyl(F H F^*)` (scaled by `3` on the `F`-branch) are valid duals summing identically to `0` with exact `Q`-rank **8**. Exact De Morgan coverage (81 Bob tuples) confirms the 4 Hesse MUBs exclude all `4^{12} = 16,777,216` words at `I/3`. With CFS `3×B`, exact minimum opposing settings = **4** over all states.
- **`k = 11` (12 subsets, 1 Clifford orbit):** By monotonicity (`W(S') ⊆ W(S)` for `S' ⊆ S`), `W ⊆ {I/3}`. Exact De Morgan coverage (324 Bob tuples) proves the 5 settings `{B_0, B_1, B_2, B_3, P_{11}}` exclude all `4^{11} = 4,194,304` words of `P_0..P_{10}` at `I/3` (so `W = {I/3}` and optimum `≤ 5`). Five explicit words form an exact **pairwise-incompatible 5-clique** at `I/3` certified by 10 small integer `Z[ω]` witnesses `H_{ij}` (`Tr H_{ij} ∈ {−6, …, −1}`, PSD on all common-ray planes and nonnegative on all exact cross-product lines `conj(r_1 × r_2)`). Thus exact minimum opposing settings = **5** over all states and arbitrary finite complex POVMs.
- **`1 ≤ k ≤ 10` (4,082 subsets):** Clifford partitions all `C(12,2) = 66` `k = 10` subsets into **2 orbits**: `12` same-MUB drops (rep. `{0,1}`, certified `W = ∅` by **5** integer `Z[ω]` duals, `−∑ H_w ≻ 0`) and `54` cross-MUB drops (rep. `{0,3}`, certified `W = ∅` by **8** integer `Z[ω]` duals, `−∑ H_w ≻ 0`). By monotonicity, **all 4,082 subsets of size `1 ≤ k ≤ 10` satisfy `W = ∅` over all states**.

---

## 6. Exact-Subgradient Non-Projective 4-Setting POVM Search (`negative search` / `numerical`, [`povm_subgrad.py`](povm_subgrad.py))

Upgrades round 3's Powell search with the exact Riemannian subgradient of `τ` on the Stinespring/Stiefel manifold `{P_x ∈ C^{3 × k_x} : P_x P_x^* = I_3}` (`P_x → P_x exp(A_x)`, `A_x^* = −A_x`, completeness error `≤ 3.2×10^{-15}` across all 106 logged runs in `povm_subgrad_results.json`):
$$g_{x,a} = \frac{2}{\|v_{x,a}\|_2^2} \sum_{w:\, w_x = a} S_{w,x} H_w v_{x,a}, \qquad \operatorname{grad}_{A_x} \tau = \tfrac{1}{2}(P_x^* G_x - G_x^* P_x).$$
Validated against central finite differences (`ε = 10^{-5}`): `max |FD − analytic| = 1.88×10^{-8}` (mean `7.59×10^{-9}`) for `τ`, and `3.24×10^{-10}` for the smooth quadratic hinge guards (`w_{x,a} ≥ w_min`, `|⟨u_{x,a}|u_{x,b}⟩| ≤ ov_max`, `pen_w = 8.0`). Because the guards are soft hinge penalties, `povm_subgrad.py` (line 276) marks an iterate `valid` with a `±0.01` slack (`min_w ≥ w_min − 0.01` and `max_ov ≤ ov_max + 0.01`), which accounts for wall-pinned endpoints such as `max_ov = 0.9529 > 0.95`, `0.8508 > 0.85`, and `0.8584 > 0.85`.

| Field | Outcome shape | Guard `(w_min, ov_max)` | Runs (`valid/n`) | Min valid `τ` | `(min_w, max_ov)` at best | Round 3 Powell `τ` |
|---|---|---|---:|---:|---|---:|
| `C^3` | `[3,3,3,4]` | `(0.05, 0.95)` | 12/12 | `0.011392` | `(0.2857, 0.9529)` | — |
| `C^3` | `[3,3,3,4]` | `(0.15, 0.85)` | 20/20 | `0.017710` | `(0.1978, 0.8508)` | `0.0378` |
| `C^3` | `[3,3,3,4]`† | `(0.20, 0.65)` | 4/4 | `0.024432` | `(0.2020, 0.6580)` | — |
| `C^3` | `[3,3,3,5]` | `(0.12, 0.85)` | 8/8 | `0.025312` | `(0.1872, 0.8486)` | `0.0471` |
| `C^3` | `[3,3,3,6]` | `(0.10, 0.85)` | 6/6 | `0.041912` | `(0.2392, 0.8365)` | — |
| `C^3` | `[3,3,4,4]` | `(0.15, 0.85)` | 12/12 | `0.029977` | `(0.2108, 0.8510)` | `0.0664` |
| `C^3` | `[3,4,4,4]` | `(0.15, 0.85)` | 6/6 | `0.045335` | `(0.3780, 0.8474)` | — |
| `C^3` | `[4,4,4,4]` | `(0.15, 0.85)` | 6/6 | `0.058629` | `(0.2511, 0.7711)` | `0.0723` |
| `R^3` | `[3,3,3,3]` | projective | 16/16 | `0.044702` | `(1.0000, 0.0000)` | `0.0447` |
| `R^3` | `[3,3,3,4]` | `(0.15, 0.85)` | 10/10 | `0.045179` | `(0.5557, 0.5984)` | — |
| `R^3` | `[3,3,3,6]` | `(0.10, 0.85)` | 4/4 | `0.067694` | `(0.3181, 0.8505)` | — |
| `R^3` | `[4,4,4,4]` | `(0.15, 0.85)` | 6/6 | `0.076687` | `(0.1640, 0.8584)` | — |

**Split-ray diagnostic:** Every lowest complex `[3,3,3,4]` endpoint pinned directly against the `ov_max` wall, scaling strictly linearly with `sin θ = √(1 − ov_max^2)`: `τ/sin θ = 0.0365` (`ov=0.95`), `0.0336` (`ov=0.85`), `0.0321` (`ov=0.65`) — compared against splitting `B_3[:,2]` of fixed Hesse (`τ/sin θ = 0.064–0.068` for `ε ∈ [0.05, 0.50]`, factor ~2 higher since `B_1, B_2, G` stay frozen). Random (non-Hesse) `[3,3,3,4]` starts at `ov ≤ 0.65` stayed at `τ ≥ 0.0464`. In `R^3`, adding a 4th outcome stayed strictly above the projective floor `0.044702`.

*†`povm_subgrad_results.json` archives the 11 un-daggered summary rows (106 runs total); the 4 tight-guard `(0.20, 0.65)` follow-up runs and the 6-point fixed-Hesse split-ray diagnostic curve were separate unlogged ad-hoc runs using the same `povm_subgrad.py` solver.*

---

## 7. Open Scope Limits & Next Opportunities

1. **Global projective `SU(3)^3` (16D gauge-fixed) and real `SO(3)^3` (9D):** We proved global rigidity on the full 4D Haagerup complex Hadamard torus (all unbiased extensions of a basis), global impossibility on three continuous 3D real `O(3)` families, and explicit local rigidity (`‖Δ‖_F ≤ 0.0159`, unaligned `≤ 10^{-3}`) around Hesse; the complement outside those manifolds remains open.
2. **All-POVM proof of `a^2 + b^2 + c^2 + ab + bc + ca ≤ 1` in `C^3`:** Proved exact whenever any triple is antidistinguishable (`≤3`-outcome Bob, Theorem C2); numerical max is `1.0000000000` over all rank-`(2,2,2,2)` POVMs, so an exact 4-outcome proof would upgrade `3(Tr G^2)^2 + 3 Tr(G^4) ≤ 1` to *all* `4×B` games regardless of Bob's outcome counts.
3. **General non-projective 4-setting Alice POVMs:** Remains open globally (`negative search` above); extending the `Q(√3)` local rigidity verifier to split-ray `[3,3,3,4]` perturbations around Hesse is a promising next analytic step.

---

## 8. Exact Replay Commands

All five exact verifiers require only stock `python3` (3.9+, standard library only, run **without** `-O`):

```bash
cd round4/rigidity4
shasum -a 256 -c SHA256SUMS
bash verify_all.sh
```

Individual commands:
```bash
python3 -B verify_titov_reversed.py
python3 -B verify_hesse_radius.py
python3 -B verify_hadamard4_global.py cert_hadamard4.json.gz
python3 -B verify_real_families.py cert_real_families.json.gz
python3 -B verify_born_theorems.py
```

*(Note: `build_hadamard4_cert.py`, `build_real_families_cert.py`, and `povm_subgrad.py` are reproducible builder/search scripts requiring NumPy, SciPy, and Clarabel; `verify_*.py` have zero third-party dependencies.)*
