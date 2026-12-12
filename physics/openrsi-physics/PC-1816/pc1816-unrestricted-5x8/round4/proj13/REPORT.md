# PC-1816 · Round 4 Track 2 (`proj13`): Symmetry-Broken CEGAR & Automated Exact `ℂ³` Core Certification

**Scope:** Projective-both-sides two-qutrit pseudo-telepathy games at the maximally entangled state `|Φ₃⟩` (`G = I`), targeting question shapes **`5×8` (product 40)** and **`6×7` (product 42)**, with Cabello's **`5×9` (product 45)** game as the positive control. Both global shapes remain **OPEN** (no candidate game found; CEGAR runs hit wall-time limits without reaching `UNSAT`).

**Claim labels** follow `RESULTS.md`: `exact` (proof or exact integer/rational/Eisenstein arithmetic certificate replayed in stdlib Python 3.9 with assertions enabled), `numerical` (floating-point optimization/solver check), `negative search` (nothing found inside bounded search/family), `literature` (external published/preprint fact not re-verified here).

---

## Executive summary

1. **Automated exact `ℂ³` pure-orthogonality core certifier (`exact`):** Built a 5-tier exact certifier ([`certify_core.py`](certify_core.py)) proving graphs have **no orthogonal representation in `ℂ³` even allowing arbitrary non-adjacent vertices to collapse to the same ray**.
   - **Closed all 6/6 previously uncertified Round 3 minimal cores (`7/7` total, `exact`):** `r3_6x7_core0` (`21v/40e`) is refuted by a **pure linear program** (`M_lp`, 0.004 s, 2.4 KB); the remaining 5 (`25v/47e`, `23v/43e`, `18v/32e`, `21v/37e`, `27v/50e`) are refuted by our **real-part tracial 3-projector moment SDP** (`regamma_sdp`, `T_{uvw} = Re Tr(P_u P_v P_w)`), rounded to small exact integers (`scale = 10⁴`) with Bareiss-verified strictly positive definite dual blocks (`12.6–46.5 KB`); `r3_6x7_core3` (`15v/27e`) is re-certified by `pole_4basis` (6 steps, 0.8 KB).
   - **65 unique verified exact core certificates** in [`certs/`](certs/) (416 KB total: 7 Round 3 + **58 new** pairwise non-isomorphic Round 4 minimal `M_lp` Farkas cores), down to **`15v / 26e` (5 triangles)** ([`r4_5x8_sym_mlp_m7.json`](certs/r4_5x8_sym_mlp_m7.json) — smaller than Round 3's `15v/27e` 6-triangle core).
   - **Standalone replay (`exact`):** [`verify_proj13_certs.py`](verify_proj13_certs.py) (Python 3.9.6 standard library only, zero external imports, assertions enforced) verifies all **65/65** certificates, all foundational lemmas, source-edge matching for all 7 Round 3 cores, exact E57/Cabello `ℤ[ω]` positive controls, and rejects **426/426** hostile negative controls (`423` per-certificate + `3` global) in **0.62 s**.
2. **Exact structural lower bounds & sound symmetry breaking (`exact` + `numerical` LM control):**
   - Strengthened `5×8` shared-ray necessity (`README.md` §2.3) from `≥ 1` to **`∑_{a∈A, b∈B} E(a, b) ≥ 2`** (`exact`: `max₀ = 25`, `8·25 = 200 < 243`; `max₁ = 65` at `n=(4,0,0)`, `65 + 7·25 = 240 < 243`, cross-checked on all 243 words). Did **not** force shared rays for `6×7` (`max₀ = 125`, `7·125 = 875 ≥ 729`).
   - Exact Reiman `C₄`-free minimum distinct ray count `R` (`exact`): `R ≥ 13` for `5×8` (unconditional, `k ≥ 8` distinct Bob bases), `R ≥ 12` for `6×7` (unconditional, `k ≥ 7`), and **`R ≥ 18`** for `5×8` or `6×7` when all 13 bases are pairwise distinct (`A_x ≠ B_y`).
   - Implemented exact reduced lex-leader symmetry breaking ([`symbreak_proj.py`](symbreak_proj.py)) over `G_sym = S_m × S_n × (S₃)^{m+n}` (orders `6.3×10¹⁶` for `5×8`, `4.7×10¹⁶` for `6×7`). Cabello's `5×9` (`R = 33, |E| = 78`) canonicalizes into the fundamental domain and satisfies **all** CNF clauses (`20/20` randomly scrambled copies rejected raw, `20/20` accepted after canonicalization; dropped-basis `5×8` rejected; `20/20` vectorized LM starts recover Cabello `5×9` to `best_cost = 2.570e-31`, `max_orth_err = 2.22e-16`, `0/243` surviving words, `0.073 s/start`).
3. **Scaled `5×8` and `6×7` CEGAR & sub-family sweeps (`negative search` with 100% exact per-model blocking):**
   - Across **all 547 SAT proposals** (`226` for `5×8` spanning `R ∈ [22, 34]`; `321` for `6×7` spanning `R ∈ [18, 33]`), **`547 / 547` (100.0%) were refuted strictly inside the exact filter cascade** (`310` slot 4-basis + `9` quotient 4-basis + `76` certified core embeddings + `152` exact integer `M_lp` Farkas refutations) with **0 numerical-only blocks**, **0 LM calls required**, **0 unresolved candidates**, and **0 realized games**.
   - Wall time is now **92–99% inside CaDiCaL SAT solving** (the exact filter cascade averages `~0.05 s/model`), completely inverting Round 3's realization bottleneck.

---

## 1. Exact theorems & sound symmetry breaking

### 1.1 Foundational projective axioms at `|Φ₃⟩` (`exact`)
- **3×3 unitary 2-zero rule (`exact`):** For orthonormal bases `X, Y` in `ℂ³`, let `U = X†Y`. If `U_{ij} = U_{i'j'} = 0` (`i ≠ i', j ≠ j'`), orthogonality of columns `j, j'` yields `U_{i''j}^* U_{i''j'} = 0` for the third row `i''`, forcing either `U_{i''j} = 0` (`|U_{i'j}| = 1`, `Y_j ∥ X_{i'}`) or `U_{i''j'} = 0` (`|U_{ij'}| = 1`, `Y_{j'} ∥ X_i`). Thus every cross-basis matrix has `0, 1, 4` (one shared ray), or `6` (identical bases) zeros.
- **Distinct bases per party (`exact`, strictly WLOG):** If two Alice (resp. Bob) bases coincide as ray sets, replacing one duplicate with any new distinct orthonormal basis in `ℂ³` only enlarges the ray set of each Alice word (resp. leaves Bob's cover intact), preserving `0` surviving classical words. Identical cross-party bases (`B_y = A_x`) remain **allowed** in all global runs.
- **Strengthened `5×8` shared-ray necessity (`exact`, verified in [`verify_proj13_certs.py`](verify_proj13_certs.py)):**
  - If `∑_{a∈A, b∈B} E(a, b) = 0`, every `(A_x, B_y)` has `≤ 1` zero, so each `B_y` excludes `3^{5−∑n_j}∏(3^{n_j}−2^{n_j}) ≤ 25` words (at `n=(2,2,1)`); `8 × 25 = 200 < 243`.
  - If `∑_{a∈A, b∈B} E(a, b) = 1` (say `B_0[0] = A_0[0]`, no other equality), `B_1..B_7` each exclude `≤ 25` words, while `B_0` has `4` zeros with `A_0` and `≤ 1` zero with each of `A_1..A_4`, excluding `3^{4−n_0}(3^{n_0}−2^{n_0}) + 2·3^{4−n_1−n_2}(3^{n_1}−2^{n_1})(3^{n_2}−2^{n_2}) ≤ 65` words (attained at `n=(4,0,0)`). Thus `65 + 7 × 25 = 240 < 243`. (Sharing `A_0[0]` with another Alice basis `A_x` would create a second Alice–Bob equality `E(A_x[i], B_0[0])`.)
  - Hence every `5×8` projective game at `|Φ₃⟩` satisfies **`∑_{a∈A, b∈B} E(a, b) ≥ 2`**.
  - For `6×7`, `max₀ = 125` (at `n=(2,2,2)`) and `7 × 125 = 875 ≥ 729`, so `force_shared_ab = False` in all global `6×7` runs. (Greedy coverage of `{0,1,2}⁶` by `125`-masks reached `673/729` with 7 masks and `717/729` with 9 masks; `negative search` only, not a proof.)
- **Reiman `C₄`-free minimum distinct ray count (`exact`, verified in [`verify_proj13_certs.py`](verify_proj13_certs.py)):** Any `k` pairwise distinct orthonormal bases share `≤ 1` ray pairwise, giving `k` edge-disjoint triangles (`∑ b_v = 3k`, `d_v ≥ 2 b_v`). By `C₄`-freeness, `∑_v 2b_v(2b_v−1) ≤ ∑_v d_v(d_v−1) ≤ R(R−1)`. By strict integer convexity (`f(b+1)−f(b) = 8b+2`), minimizing at the balanced vector yields:
  - `k = 7` (`6×7` unconditional): **`R ≥ 12`** (`R = 11`: `122 > 110`).
  - `k = 8` (`5×8` unconditional): **`R ≥ 13`** (`R = 12`: `144 > 132`).
  - `k = 13` (`5×8` or `6×7`, no `A_x = B_y`): **`R ≥ 18`** (`R = 17`: `294 > 272`; at `R = 18`, `270 ≤ 306`).
  - *(Note — `literature` context: every projective pseudo-telepathy game at `|Φ₃⟩` induces a 01-uncolorable Kochen–Specker set of `R` rays in `ℂ³`; over `ℝ³` the known SAT+CAS minimum is `R ≥ 24`, which does not automatically cover complex `ℂ³` configurations. Cabello's complex `5×9` has `R = 33`.)*
- **Exact 4-basis 10-ray SOS lemma (`exact`):** Re-verified independently over `ℤ[i]` inside [`verify_proj13_certs.py`](verify_proj13_certs.py) (`17` strictly positive even-exponent monomials, degeneracy checks on `y[1], y[2], x[0]`).

### 1.2 Sound lex-leader symmetry breaking & Cabello `5×9` positive control (`exact` + `numerical`)
In [`symbreak_proj.py`](symbreak_proj.py), variables are ordered `xs = [¬E(A,B), ¬E(A,A), ¬E(B,B), ¬O(A,B), ¬O(A,A), ¬O(B,B)]` (`False < True`), placing `xs[0] = ¬E(0, 3m)` **first**. Because every base axiom, `∑ E(a,b) ≥ 2`, and the ground-truth set of `ℂ³`-realizable assignments `ℛ` are all `G_sym`-invariant, every `G_sym`-orbit containing a realizable game with `∑ E(a,b) ≥ 1` has a global lex-min element `x* ∈ ℛ` simultaneously satisfying `E(0, 3m) = True` and `xs ≤_lex σ(xs)` for **every** `σ ∈ G_sym`. Furthermore, because every CEGAR blocking clause is universally sound for all `y ∈ ℛ`, `x*` survives every blocking clause regardless of whether all `G_sym`-conjugates are added.

`lex_leq_reduced` drops indices with `xs[k] == ys[k]` and repeat unordered pairs `{xs[k], ys[k]}` already equated earlier in the prefix (100% logically equivalent), yielding `12,274` symmetry clauses (`include_star=False`, full adjacent-transposition generating set) or `18,192` (`include_star=True`) for `5×8` and `6×7`.

**Cabello `5×9` control receipt ([`control_5x9.json`](control_5x9.json)):**
- Exact combinatorics built from scratch over `ℤ[ω]` (`R = 33`, `|E| = 78`, `14` triangles, `9` Alice–Bob shared rays, zero-count histogram `{(0, 10), (1, 63), (4, 18)}`, `50` excluded words per Bob basis, `0/243` surviving words; dropping `B_0` leaves `8/243` surviving words).
- Canonicalized `5×9` satisfies **all** `500,536` CNF clauses (with `include_star=True`, `force_shared_ab=True`, `min_shared_ab_eq=2`, `exact_rays=33`), and also passes `include_star=False` and the monotone `A_0`-star encoding (`counts = [3, 3, 3]`).
- **`20/20`** randomly scrambled `G_sym` copies rejected raw by symmetry breaking; **`20/20`** accepted after `canonicalize_to_symbreak`. Dropped-basis `5×8` rejected.
- Full CEGAR cascade pass-through: `0` slot 4-basis violations, `0` quotient 4-basis violations, `0` embeddings across all 65 certified cores, `M_lp` feasible (`None`).
- Vectorized LM recovery (`numerical`): **`20/20`** random starts hit `< 10⁻¹⁸` (`best_cost = 2.570e-31`, `max_orth_err = 2.220e-16`, `0/243` surviving words, `1.46 s` total / `0.073 s/start`).

---

## 2. Automated exact `ℂ³` core certification (`exact`)

For any unit-vector orthogonal representation `v ↦ |ψ_v⟩ ∈ ℂ³` of `G = (V, E)` (**allowing arbitrary non-adjacent vertices to collapse**, `P_v = |ψ_v⟩⟨ψ_v|`), define:
- `M_{uv} := Tr(P_u P_v) = |⟨ψ_u|ψ_v⟩|² ∈ [0, 1]` (`M_{uu} = 1`, `M_{uv} = 0` on `E`),
- `T_{uvw} := Re Tr(P_u P_v P_w) ∈ [−1, 1]` (totally `S₃`-symmetric in `(u,v,w)`, `T_{uuv} = M_{uv}`, `0` if any pair is in `E`).

Exact valid constraints in dimension `3`:
- Triangle resolutions (`P_a + P_b + P_c = I₃`): `E^{(M)}_{t,v} = ∑_{a∈t} M_{av} − 1 = 0`, `E^{(T)}_{t,u,w} = ∑_{a∈t} T_{uaw} − M_{uw} = 0`.
- Non-negative edge & virtual-completion bounds (`Q_{ab} := I₃ − P_a − P_b ⪰ 0` for `(a,b) ∈ E`):
  - `S_{ab,v} = Tr(Q_{ab} P_v) = 1 − M_{av} − M_{bv} ≥ 0`,
  - `Q_{ab,cd} = Tr(Q_{ab} Q_{cd}) = M_{ac} + M_{ad} + M_{bc} + M_{bd} − 1 ≥ 0` (exact even if `{a,b}` and `{c,d}` share a vertex or collapse!).
- Positive semidefinite blocks:
  - `B_M = 3M − J ⪰ 0` (Frobenius Gram matrix of `√3 (P_v − I₃/3)`),
  - `B_u = (T_{uvw})_{v,w ∈ S_u} ⪰ 0` (real symmetric part of Hermitian Gram matrix `Γ^{(u)}_{vw} = ⟨φ_v|φ_w⟩` with `|φ_v⟩ = ⟨ψ_v|ψ_u⟩|ψ_v⟩`).

[`certify_core.py`](certify_core.py) solves the **bounded dual** directly minimizing the exact Cauchy–Schwarz upper bound:
`0 ≤ F(x) = C_const + ∑ c_{uv} M_{uv} + ∑ r_{uvw} T_{uvw} ≤ C_const + ∑ max(c_{uv}, 0) + ∑ |r_{uvw}| =: RHS`,
rounds dual multipliers to exact integers, adds minimal integer diagonal bumps so every nonzero `Z_M, Z_u` is **strictly positive definite** (verified by exact integer-preserving Bareiss Sylvester principal minors `Δ₁, …, Δ_k > 0`), and checks **`RHS < 0`** in exact Python `int` arithmetic. Because `M_{uv} ∈ [0,1]` and `T_{uvw} ∈ [−1,1]`, rounding residuals are rigorously absorbed with zero linear solves.

### 2.1 All 7 Round 3 Track 2 cores — now `7/7` certified (`exact`)

| Core | Source | `R` / `\|E\|` | Tris | Round 3 status (`LM cost`) | Round 4 exact method | SPD blocks | Scale | Exact `RHS` (`C_const, +M, \|T\|`) | Size | Replay time |
|---|---|---:|---:|---|---|---:|---:|---|---:|---:|
| [`r3_5x8_core0.json`](certs/r3_5x8_core0.json) | `round3/track2_5x8.json[0]` | 25 / 47 | 9 | uncertified (`0.194`) | `regamma_sdp` | 22 | `10⁴` | **`-9548`** `(-12442, +1862, 1032)` | 46.5 KB | 0.019 s |
| [`r3_5x8_core1.json`](certs/r3_5x8_core1.json) | `round3/track2_5x8.json[1]` | 23 / 43 | 8 | uncertified (`0.204`) | `regamma_sdp` | 20 | `10⁴` | **`-9088`** `(-11067, +1197, 782)` | 34.4 KB | 0.014 s |
| [`r3_5x8_core2.json`](certs/r3_5x8_core2.json) | `round3/track2_5x8.json[2]` | 18 / 32 | 7 | uncertified (`0.171`) | `regamma_sdp` | 5 | `10⁴` | **`-71026`** `(-71434, +237, 171)` | 12.6 KB | 0.003 s |
| [`r3_6x7_core0.json`](certs/r3_6x7_core0.json) | `round3/track2_6x7.json[0]` | 21 / 40 | 8 | uncertified (`0.209`) | **`M_lp`** (pure LP) | 0 | `10⁴` | **`-306`** `(-309, +3, 0)` | 2.4 KB | 0.001 s |
| [`r3_6x7_core1.json`](certs/r3_6x7_core1.json) | `round3/track2_6x7.json[1]` | 21 / 37 | 7 | uncertified (`0.130`) | `regamma_sdp` | 19 | `10⁴` | **`-22398`** `(-23949, +958, 593)` | 24.9 KB | 0.010 s |
| [`r3_6x7_core2.json`](certs/r3_6x7_core2.json) | `round3/track2_6x7.json[2]` | 27 / 50 | 7 | uncertified (`0.079`) | `regamma_sdp` | 21 | `10⁴` | **`-623`** `(-3570, +1649, 1298)` | 43.3 KB | 0.022 s |
| [`r3_6x7_core3.json`](certs/r3_6x7_core3.json) | `round3/track2_6x7.json[3]` | 15 / 27 | 6 | certified (`0.225`) | `pole_4basis` | 0 | — | 6 proof steps | 0.8 KB | 0.001 s |

### 2.2 New Round 4 minimal `M_lp` core library (`exact`)
During the symmetry-broken CEGAR and sub-family runs, **58 additional pairwise non-isomorphic** minimal `M_lp` Farkas cores were extracted, verified, and saved to [`certs/`](certs/) (total **65** unique certified cores: `59 M_lp`, `5 regamma_sdp`, `1 pole_4basis`; vertex distribution `R=15: 6, 16: 6, 17: 17, 18: 12, 19: 10, 20: 4, 21: 3, 22: 2, 23: 2, 25: 1, 27: 1, 28: 1`).
- **Smallest core:** [`r4_5x8_sym_mlp_m7.json`](certs/r4_5x8_sym_mlp_m7.json) — **`15v / 26e`, 5 triangles** (`KS 01-colorable = True`, `3-colorable = False`, `20`-start LM cost `= 0.1969`, dropping edge 0 renders `M_lp` feasible), proved `ℂ³`-unrealizable by `14` `μ` + `3` `ν` + `57` `α` integer multipliers (`RHS = -331`, `0` PSD blocks). The exact same isomorphism class was independently rediscovered inside `5x8_Rle28` and re-embedded in `5x8_Req31` (×2) and `5x8_min_ab_pairs8`.

### 2.3 Positive & negative controls on the certifier (`exact` / `numerical`)
- **Exact E57 (`57v/174e`, 22 bases, `ℤ[ω]`):** `0` violations of 4-basis lemma; zero-count histogram `[(0, 78), (1, 135), (4, 18)]`; `0` embeddings of all 65 certified cores; `M_lp` feasible.
- **Exact Cabello `5×9` (`33v/78e`, 14 bases, `ℤ[ω]`):** exact rational `M_{uv}, T_{uvw}` satisfy every scalar `Re-Gamma` equality/inequality (`E^{(M)}=0, E^{(T)}=0, S≥0, Q≥0, M∈[0,1], T∈[−1,1], S₃` symmetry); compact `Re-Gamma` primal SDP feasible (`min_t = 0.000000`, `numerical`).
- **Additional realizable controls (`numerical`):** Peres-33 KS set (`33v/72e`, 16 tris, `0` embeddings of all 65 cores, `M_lp` feasible), real Cabello closure (`49v/116e`, 14 tris, `M_lp` feasible), `50/50` random Haar complex `ℂ³` triangle+cross-product graphs (`M_lp` feasible).
- **Hostile negative controls (`exact`, `--selftest`):** **426/426 rejected** (`423` per-certificate mutations: dropped triangle/`ν`/`contra` edges, negative `μ`/`ν`, non-SPD `Z_M` and singular `Z_u[0]`, float multiplier injection, bogus non-triangle triples, empty dual; plus `3` global controls: mutated 4-basis sign, dropped Cabello Bob basis leaving 8 surviving words, uncanonicalized Cabello relabeling rejected by lex-leader; plus `python3 -O` rejected). Also dropping edge 0 from `r3_5x8_core2` (`18v/31e`) yielded `Re-Gamma min_t = 0.000000`.

---

## 3. Scaled `5×8` and `6×7` CEGAR & sub-family sweeps (`negative search`)

All runs use `cegar_proj13.py` (symmetry-broken, saving unique new `M_lp` certs to disk) or `run_highthroughput.py` (un-symbroken, preloaded with all 65 verified cores, checking every `M_lp` certificate in-memory via `verify_proj13_certs.verify_cert` before adding its clause). Core embeddings emit pure cross-basis negative clauses `⋁ ¬O(sl_a, sl_b)` (choosing one slot per ray class greedily to drop intra-basis edges — zero `E` literals required, unconditionally sound because all certificates allow vertex collapse).

### 3.1 Main runs (`negative search`, all individual blocks `exact`)

| Run | Shape | SymBreak | Time (s) | SAT time (s) | Models | Exact blocks (`4b_sl + 4b_q / emb / M_lp`) | Exact cls | Num LM blocks | `R` range | New certs saved | Unres / Found |
|---|---|---|---:|---:|---:|---|---:|---:|---|---:|---:|
| [`cegar_5x8_sym.json`](results/cegar_5x8_sym.json) | `5×8` | `G_sym` (`12,274` cls) | 243.0 | 240.1 (98.8%) | **47** | **47** (`28+0 / 5 / 14`) | 195 | **0** | `22..29` | 14 | 0 / 0 |
| [`cegar_6x7_sym.json`](results/cegar_6x7_sym.json) | `6×7` | `G_sym` (`12,274` cls) | 240.1 | 236.0 (98.3%) | **99** | **99** (`69+2 / 6 / 22`) | 411 | **0** | `21..31` | 22 | 0 / 0 |
| [`ht_5x8.json`](results/ht_5x8.json) | `5×8` | off (65-core lib) | 120.0 | 115.8 (96.5%) | **75** | **75** (`42+1 / 15 / 17`) | 234 | **0** | `23..32` | 0* | 0 / 0 |
| [`ht_6x7.json`](results/ht_6x7.json) | `6×7` | off (65-core lib) | 120.6 | 111.4 (92.4%) | **93** | **93** (`47+2 / 22 / 22`) | 273 | **0** | `21..33` | 0* | 0 / 0 |

*\*High-throughput runs verified every `M_lp` dual certificate in-memory via `verify_proj13_certs.verify_cert` and only wrote new disk certs for `R ≤ 14` or non-LP tiers; no `R ≤ 14` core appeared (smallest `M_lp` in `ht_5x8`/`ht_6x7` were `16v/28e` and `16v/29e`). Note that our preloaded 65-core library caught **20%** (`15/75`) of `5×8` and **24%** (`22/93`) of `6×7` models directly by `C₄`-free subgraph embedding in `< 0.2 s` total.*

### 3.2 Structured sub-family sweeps (`negative search`, all blocks `exact`)

- **`5×8` symmetry-broken slices ([`subfamilies_5x8.json`](results/subfamilies_5x8.json), `42/42` exact):**
  `R≤24` (`6`: `6/0/0`), `R≤26` (`12`: `11/0/1`), `R≤28` (`11`: `7/1/3`), `R=31` (`4`: `0/2/2`), `R=33` (`0` models in 22.1 s), `ab_eq=2` (`0` models in 22.2 s), `min_ab_pairs=8` (`8`: `7/1/0`), `A₀-star` (`0` models in 30.5 s), `A₀-star & R=31` (`1`: `0/0/1`). *(Control: Cabello `5×9` passes the identical `A₀-star` and monotone `B_y[0] ∈ A_0` clauses at `R = 33`.)*
- **`5×8` high-throughput high-`R` & distinct-basis slices ([`ht_slices_5x8.json`](results/ht_slices_5x8.json), `62/62` exact):**
  `R≥30` (`16`: `6/1/9`), `R≥32` (`7`: `2/0/5`), `R≥34` (`2`: `0/0/2`, both at `R=34`, smallest `M_lp` `24v/42e`), `no_ab_id` (`37`: `22/6/9`, `R∈[24,33]`), `ab_eq=2` (`0` models in 21.0 s).
- **`6×7` symmetry-broken slices ([`subfamilies_6x7.json`](results/subfamilies_6x7.json), `79/79` exact):**
  `ab_eq=0` (`0` models in 31.5 s), `ab_eq=1` (`0` models in 25.2 s), `min_ab_pairs=7` (`27`: `14/4/9`), `R≤18` (`3`: `3/0/0`), `R≤20` (`1`: `1/0/0`), `R≤22` (`5`: `5/0/0`), `R≤24` (`12`: `9/1/2`), `R≤28` (`2`: `1/0/1`), `R≤32` (`28`: `23/0/5`), `A₀-star` (`1`: `1/0/0`).
- **`6×7` high-throughput high-`R` & `ab=0` slices ([`ht_slices_6x7.json`](results/ht_slices_6x7.json), `50/50` exact):**
  `ab_eq=0` (`0` models in 30.4 s), `R≥30` (`18`: `3/6/9`), `R≥33` (`9`: `0/1/8`), `R≥36` (`0` models in 21.2 s), `no_ab_id` (`23`: `7/5/11`, `R∈[25,32]`).

**Combined totals across all Round 4 runs:**
- **`5×8`:** `226 / 226` models refuted **exactly** (`130` slot 4-basis + `2` quotient 4-basis + `31` embed + `63` `M_lp`; `0` numerical-only; `0` unresolved; `0` found; `R ∈ [22, 34]`).
- **`6×7`:** `321 / 321` models refuted **exactly** (`180` slot 4-basis + `7` quotient 4-basis + `45` embed + `89` `M_lp`; `0` numerical-only; `0` unresolved; `0` found; `R ∈ [18, 33]`).
- **Grand total:** **`547 / 547` (100.0%)** exact refutations (`319` 4-basis, `76` core embedding, `152` `M_lp`), **0** unresolved near-misses, **0** candidate games.

*Why `M_lp` caught all surviving full models while 5 Round 3 cores needed `regamma_sdp`:* Round 3 extracted cores by LM edge deletion down to minimal non-realizable graphs, stripping away enough non-triangle virtual-completion pairs `Q_{ab,cd}` that `M_lp` became feasible while `regamma_sdp` remained strongly infeasible. On full `5×8` and `6×7` SAT models (`|E| ≈ 48–68`), the abundance of disjoint non-triangle orthogonality edges renders `M_lp` infeasible directly in `~4 ms`.

---

## 4. Scope limits & open problems

- **Global `5×8` and `6×7` remain open:** Every CEGAR run terminated at `TIME_LIMIT` (`UNSAT` was not reached). The `547/547` exact blocking rate rules out the 547 proposed patterns (and all isomorphic embeddings of the 65 certified cores), **not** all abstract `5×8` or `6×7` patterns.
- **State and POVM restriction:** All encodings, the `3×3` unitary 2-zero rule, and the `M_lp` / `regamma_sdp` certificates hold specifically for rank-one projective bases in `ℂ³` at the maximally entangled state `|Φ₃⟩` (`G = I`). Non-maximal states (`G ≠ I`) and non-projective POVMs are outside this track.
- **High-throughput `M_lp` replay distinction:** All 65 certificates in [`certs/`](certs/) (7 Round 3 + 58 Round 4) are saved for independent offline verification. The extra `M_lp` duals created in `run_highthroughput.py` were verified in-memory via `verify_proj13_certs.verify_cert` during execution and are not saved separately (only `ht_*.json` statistics are stored).
- **Candidate list:** Empty (`0` realized games, `0` unresolved near-misses with LM cost `< 10⁻²`).
- **Next technical lever:** Because 92–99% of time is now inside SAT search rather than certification, reaching exact `UNSAT` on small `R` or `A₀-star` sub-families will benefit from (i) pre-encoding small generalized triangle-pair / 4-basis clauses eagerly or using shorter-prefix symmetry breaking, and (ii) parallel cube-and-conquer SAT with the certified `M_lp` core database.

---

## 5. Files & exact replay commands

All exact checks run on system `python3` (3.9.6, **standard library only**, assertions enabled, inside the sandbox):

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round4/proj13
bash verify_all.sh
# Equivalent direct call:
python3 verify_proj13_certs.py --selftest --check-sources certs/*.json
```

Numerical regeneration commands (require venv Python with `numpy`, `scipy`, `cvxpy`/`clarabel`, `pysat`, `networkx`; set `OMP_NUM_THREADS=1`):

```bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY run_control_5x9.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY certify_core.py --round3 --verbose
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY cegar_proj13.py 5 8 --time-limit 240 --out results/cegar_5x8_sym.json --tag 5x8_sym
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY cegar_proj13.py 6 7 --time-limit 240 --out results/cegar_6x7_sym.json --tag 6x7_sym
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY run_subfamilies.py 5x8 --certs-dir certs --out results/subfamilies_5x8.json
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY run_subfamilies.py 6x7 --certs-dir certs --out results/subfamilies_6x7.json
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 $PY run_highthroughput.py 5x8_ht   # also 6x7_ht, 5x8_slices, 6x7_slices
```

Key files inside `round4/proj13/`:
- [`verify_proj13_certs.py`](verify_proj13_certs.py) — standalone stdlib Python 3.9 exact verifier + E57/Cabello `ℤ[ω]` positive controls + `--selftest` hostile mutations.
- [`verify_all.sh`](verify_all.sh) & [`SHA256SUMS`](SHA256SUMS) — one-shot checksum + `-O` guard + full replay.
- [`certify_core.py`](certify_core.py) — 5-tier automated exact `ℂ³` core certifier (`pole_4basis`, `M_lp`, `M_sdp`, `regamma_sdp`, `regamma_qab_sdp`).
- [`symbreak_proj.py`](symbreak_proj.py) — SAT encoding with 3×3 unitary 2-zero rule, exact reduced `G_sym` lex-leader symmetry breaking, and `canonicalize_to_symbreak`.
- [`run_control_5x9.py`](run_control_5x9.py) & [`control_5x9.json`](control_5x9.json) — Cabello `5×9` symmetry-breaking & LM recovery control.
- [`cegar_proj13.py`](cegar_proj13.py), [`run_subfamilies.py`](run_subfamilies.py), [`run_highthroughput.py`](run_highthroughput.py) — scaled CEGAR and sub-family engines.
- [`certs/`](certs/) — 65 unique verified exact core certificates (`7` Round 3 + `58` Round 4, 416 KB).
- [`results/`](results/) — JSON logs/checkpoints for all CEGAR and sub-family runs.
