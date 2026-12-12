# PC-1816 · Round 4 Index & Verified Summary (7 December 2026)

Round 4 executed three parallel research tracks plus an independent skeptic audit. **The global minimum question product for PC-1816 remains OPEN** (best known record: Cabello's `5 × 9 = 45`, `literature`; no game with product `≤ 44` was found).

Labels follow [`../RESULTS.md`](../RESULTS.md): **`exact`** (proof or exact-arithmetic certificate verified in stock `python3` 3.9 stdlib with assertions enabled, no `-O`), **`numerical`** (floating-point LP/SDP/SOCP/optimization), **`negative search`** (nothing found in a stated bounded family), **`literature`** (external published/preprint result or earlier round).

---

## Directory Index

| Directory / File | Role | Status | Checksums | Primary Report |
|---|---|---|---:|---|
| [`lib8to11/`](lib8to11/) | Track 1: Fixed-larger-party library screen (`m = 8..11`) & all-state exact certs | **PASS** | `37/37` | [`lib8to11/REPORT.md`](lib8to11/REPORT.md) |
| [`proj13/`](proj13/) | Track 2: Symmetry-broken `5×8` & `6×7` CEGAR + exact `ℂ³` core certification | **PASS** | `111/111` | [`proj13/REPORT.md`](proj13/REPORT.md) |
| [`rigidity4/`](rigidity4/) | Track 3: Quantitative & global 4-setting rigidity, Titov subsets, Born bounds | **PASS** | `13/13` | [`rigidity4/REPORT.md`](rigidity4/REPORT.md) |
| [`verify/`](verify/) | Independent skeptic audit scripts (`audit_*.py`) & consolidated audit report | **PASS** | — | [`verify/AUDIT.md`](verify/AUDIT.md) |
| [`verify_all.sh`](verify_all.sh) | Unified top-level replay (all 3 tracks + 3 audits + `followup/` & `round3/` sums) | **PASS** | `181/181` total | — |

---

## Verified Highlights by Track

### 1. Fixed-Larger-Party Library Screen (`lib8to11/`, [`REPORT.md`](lib8to11/REPORT.md))
- **15 new all-state exact certificates (`exact`, all pure/mixed states incl. rank-deficient marginals, arbitrary finite complex opposing POVMs):**
  - Reversed exact real `5×11` game ([`followup/real-analogue-game.json`](../followup/real-analogue-game.json); `REAL9` + 2 eight-outcome POVMs): exact minimum **`= 5`** (`0/1,259,712` words uncovered by 5 Alice bases; disjoint 4-partition tree over `ℤ`).
  - `REAL9` (`[1,2,3,4,5,6,7,12,13]` in `real2`): exact `min ≥ 6` (covers all `9/9` 8-basis subsets).
  - All `11/11` `O(3, ℤ)` orbits of `REAL9 + [b₁, b₂]` (`136/136` configs): exact `min ≥ 5`, plus exact monotonicity over all `17/17` `REAL9 + [b]` (`m = 10`) and `6,273` `real2` `m = 9, 10` sub-configs (`173` direct target configs / `6,446` distinct configs total).
  - All `9/9` 8-basis subsets of Cabello's nine in `E57` (`1` `G432` orbit): exact `min ≥ 6` over `ℤ[√-3]` (zero-branching 6-clique + antiunitary swap; upgrades `review/` from `numerical` to `exact`).
  - Double-verified by independent Sylvester and `Fraction` `LDLᵀ` verifiers (`217/217` negative controls rejected), plus independent 3rd-ring `ℤ[ω]` and Bareiss PD checks in [`verify/audit_lib8to11.py`](verify/audit_lib8to11.py).
  - Bonus monotonicity corollary of [`round3/`](../round3/) (`exact` via prior round): all-state `min ≥ 5` for `3,627` additional `E57` `m = 9, 10` configs.
- **Fixed-state `G = I/3` library screens (`numerical` / `negative search`, `0` unresolved):**
  - Exhaustive `E57` `m ∈ {8, 9, 10, 11}`: all `6,874/6,874` `G432` orbits (`2,169,268` configs) closed at `G = I/3` (`1,089` at `m=8`, `2,168 + 4` at `m=11`, `m=9,10` by inclusion monotonicity; `min_lb = 5.014706` at `m=8`, `4.013841` at `m=11`).
  - `80/80` `real2` orbits (`1,253` configs); `30/30` `u12` `cab9`-extension orbits (`1,711` per copy, `6,844` disjoint across 4 conjugate copies); `75` `u12` + `104` `gauss2` targeted seeds (`negative search`).
  - Non-maximal probes confirmed `dead_at_I ≠ (W = ∅)` on `E57 [1,3,5,7,10,11,14,16]` (`numerical`).
  - *Caveat:* `lib8to11/engine.py:819,899` drops tiny dual entries `0 < μ[i] ≤ 1e-9` during numerical pricing (truncation error `≤ 10⁻⁴ ≪ 0.0138` margins; strictly within the `numerical` label).

### 2. Projective `5×8` & `6×7` CEGAR and Core Certification (`proj13/`, [`REPORT.md`](proj13/REPORT.md))
- **Automated `ℂ³` pure-orthogonality core certification (`exact`, allowing non-adjacent vertex collapse):**
  - `65/65` pairwise non-isomorphic exact core certificates (`59 M_lp`, `5 regamma_sdp`, `1 pole_4basis`; `277,207 B` raw JSON total, `416 KB` block `du`), closing **all `7/7` Round 3 cores** (`6/6` previously uncertified) plus `58` new Round 4 minimal `M_lp` cores down to `15v / 26e` (`5` triangles). Replayed with `426/426` negative controls + E57/Cabello `ℤ[ω]` positive controls.
- **Exact structural bounds & symmetry breaking (`exact`):**
  - Strengthened `5×8` shared-ray necessity at `|Φ₃⟩` from `≥ 1` to `∑_{a∈A,b∈B} E(a,b) ≥ 2` (`max₀ = 25, max₁ = 65 ⇒ 240 < 243`).
  - Reiman `C₄`-free lower bounds for `k` **pairwise distinct** orthonormal bases in `ℂ³`: `R ≥ 12` (`k = 7`, `6×7`), `R ≥ 13` (`k = 8`, `5×8`), `R ≥ 18` (`k = 13`, all 13 bases distinct). *(Wording note: `k ≥ 8` / `7` assumes pairwise distinct bases per party, which is WLOG for game existence, not unconditional on `R` if a party repeats a basis.)*
  - Reduced lex-leader symmetry breaking (`G_sym = S_m × S_n × (S₃)^{m+n}`, `12,274` clauses); Cabello `5×9` passes as positive control (`20/20` scrambled copies accepted after canonicalization; LM recovery `2.570e-31`, `numerical`).
- **Bounded CEGAR & sub-family sweeps (`negative search` with 100% `exact` per-model blocking):**
  - `547/547` SAT proposals (`226` for `5×8`, `321` for `6×7`) refuted strictly inside the exact filter cascade (`0` numerical-only blocks, `0` unresolved, `0` realized games). Runs hit wall-time limits inside CaDiCaL (`92–99%` of runtime); **both `5×8` and `6×7` remain globally OPEN**.
  - *Receipt/hardening notes:* Extra numerical positive controls listed in `proj13/REPORT.md` §2.3 L94 lack saved JSON receipts (unlike `control_5x9.json` and the exact `ℤ[ω]` controls in `verify_proj13_certs.py`). Explicit `None` in optional cert list fields raises `TypeError` rather than `CertError` (still rejected).

### 3. Four-Setting Analytic, Quantitative & Global Rigidity (`rigidity4/`, [`REPORT.md`](rigidity4/REPORT.md))
- **Exact all-state, all-POVM rigidity & classification (`exact`, 5 standalone verifiers, all pure/mixed states incl. rank-deficient marginals):**
  - **Quantitative Hesse local rigidity** (`verify_hesse_radius.py`, `ℚ(√3)`, `6/6` neg ctrls): Thm A canonical gauge `‖Δ‖_F ≤ 159/10000`, single-basis `≤ 9/1000`, aligned projector `≤ 749/100000`, **unaligned arbitrary quadruple projector radius `≤ 1/1000`**; Thm B Haagerup 4-torus ball `0 < ‖θ‖_2 ≤ 7/100` rad.
  - **Global Haagerup 4-torus rigidity** (`verify_hadamard4_global.py` + `cert_hadamard4.json.gz`, `6/6` neg ctrls): every quadruple `(B₀, B₁, B₂, B₃)` with `B₁, B₂, B₃` each unbiased to `B₀` has `W = ∅` except the Hesse MUB quadruple (`G = I/3`), closing `4×10` and `4×11` globally in this 4-parameter family (`vol = 1`, `B = 40,669`, `S = 15,233`, `H = 214`, `D = 25,223`).
  - **Three continuous 3D real `O(3)` families** (`verify_real_families.py` + `cert_real_families.json.gz`, pure `ℤ`/`ℚ`, `6/6` neg ctrls): `W = ∅` for all `O ∈ O(3)` on `(R1) {I, O, D₁O, D₂O}`, `(R2) {O, D₁O, D₂O, D₃O}`, and `(R3) {I, O, O², O³}`.
  - **Reversed Titov subsets** (`verify_titov_reversed.py`, `ℤ[ω]`, `9/9` neg ctrls): complete classification of all `4,095` nonempty subsets of Titov's 12 four-outcome Hesse POVMs (`k = 12`: min `4`; `k = 11`: `12` subsets, exact min `5`; `1 ≤ k ≤ 10`: `4,082` subsets, `W = ∅`).
  - **Born-weighted 4-state theorems** (`verify_born_theorems.py`, pure `ℚ`, `4/4` neg ctrls): Thm C1 Farkas no-go barriers (10-inv at `I/3` & `diag(1/2,1/4,1/4)`, 17-inv on Cabello real 4-basis); **Thm C2 (`≤3`-outcome Bob POVMs only):** `a²+b²+c²+ab+bc+ca ≤ 1` when some triple is antidistinguishable ⇒ `3(Tr G²)² + 3 Tr(G⁴) ≤ 1` (`λ₁ ≤ 0.604459` on `s₂ = s₃`, valid incl. rank-deficient `G`); Thm C3 sharp `min_{O∈O(3)} ∑ O_{ij}⁴ = 11/9` (uniquely Cabello signed perms) + no real `1/√3` equiangular 4-tuple.
  - Elementary §4.1 real-marginal reduction (`W_ℂ ≠ ∅ ⇔ W_ℝ ≠ ∅`) and 3-bases-sharing-a-ray exclusion (using `s₁ < s₂ + s₃ ⇒ rank G = 3`).
- **Numerical / negative search (`numerical` / `negative search`):**
  - Stinespring Riemannian subgradient search on non-projective 4-setting rank-one POVMs (`106` logged runs in `povm_subgrad_results.json`, completeness `≤ 3.2×10⁻¹⁵`, `±0.01` soft-hinge validity slack at `povm_subgrad.py:276`; zero non-Hesse zeros found).
  - *Unlogged exploratory diagnostics:* The `ℂ³ [3,3,3,4] (0.20, 0.65)` row (`4/4` runs), the 6-point fixed-Hesse split-ray curve, and the conjectured 4-outcome extension of Thm C2 (`max = 1.0000000000`, `600+` restarts) are separate unlogged ad-hoc runs outside `povm_subgrad_results.json`.
- **Audit fixes verified (see [`verify/AUDIT.md`](verify/AUDIT.md) §3.3):** Corrected `R2` chart proof in `verify_real_families.py` to two-sided signed-permutation symmetry `O ↦ S O T` with exact `ℤ[w,x,y,z]` grid checks, closed chart key-vs-tag mismatch (`verify_chart` + `elif chart == "z1":`), and tightened `rigidity4/REPORT.md` §4.1 & §6.

---

## Exact Replay Command

Requires only stock system `python3` (`3.9+`, standard library only, run **without** `-O`; zero third-party imports):

```bash
bash round4/verify_all.sh
```

This checks `followup/SHA256SUMS` (`12/12`), `round3/SHA256SUMS` (`8/8`), all three track `SHA256SUMS` (`161/161`), all Round 4 exact verifier suites, and all three independent skeptic audit scripts (`round4/verify/audit_{proj13,lib8to11,rigidity4}.py`).
