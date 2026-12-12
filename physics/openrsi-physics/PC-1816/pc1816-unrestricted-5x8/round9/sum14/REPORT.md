# Round 9 · Line 6 (`round9/sum14/`): Testing the Sum-14 Pattern (`|X| + |Y| = 14`)

## 1. Headline Verdict

- **No sum-14 (`6×8 = 48` or `8×6 = 48`) game, no `< 45` game, and no `< 49` all-real game exists in any tested family (`exact` + `numerical`).**
- **`4 MUBs + 2 Titov POVMs` (`m = 6`, ALL `4` `Stab(Titov-12)` orbits = ALL `66/66` pairs) — CLOSED EXACT ALL-STATE TWO-SIDED (`exact`, `ℤ[√−3]`):**
  - **Every single one** of the `66` configurations self-tests the maximally entangled state (**`W(4 MUBs + 2T) = {I₃/3}`** over ALL complex pure/mixed states including rank-deficient marginals, proved by `60` traceless `ℤ[√−3]^9` single-word duals spanning rank `8` and summing to `0`) AND has **exact two-sided all-state optimum `min = f_cov = 11`** (`6 × 11 = 66`, excluding `6×7`, `6×8`, `6×9`, and `6×10` globally!).
- **`8 of Cabello's 9 bases` (`m = 8`, ALL `9/9` subsets of `NINE = [1..9]`, unique `G432` orbit) — CLOSED EXACT ALL-STATE `min ≥ 7` AND EXACT `I₃/3` `f_cov = 7, min = 9` (`exact`, `ℤ[√−3]`):**
  - Upgrades Round 4's exact all-state `min ≥ 6` to **exact all-state `min ≥ 7`** (`K = 6` excluded over ALL complex pure/mixed states including rank-deficient marginals & ALL arbitrary finite complex Bob POVMs via a `9,832`-node, `47`-cut, `538`-prune `ℤ[√−3]` tree with exact Sylvester PD checks), **ruling out `8 × 6 = 48` globally!**
  - At `G = I₃/3`, establishes an **exact 2-unit integrality gap**: **`f_cov(I₃/3) = 7`** (exact `7`-clique + exact half-integral `7`-cover using basis `0` with weight `1` and all `12` Fourier bases `10..21` with weight `1/2`), whereas **`min(I₃/3) = 9`** (exact `K = 7` `179`-node tree, exact `K = 8` `87,091`-node / `2,963`-prune tree, and explicit `9`-ONB cover over all `6,561/6,561` words!).
- **Natural Sum-14 Neighbors (`419` configurations across `26` orbits) — ALL CLOSED EXACTLY (`exact`, `ℤ[√−3]` & `ℤ[√2]`):**
  - **`F7 - 0`** (drop coordinate basis `I₃`): **exact all-state `W = ∅`** (`9` cuts over `ℤ[√−3]`).
  - **`F7 - k`** (`k = 1..6`, unique orbit of size `6`): **exact `min = f_cov = 10`** at `I₃/3` (`6×10 = 60`; `10`-clique + `10`-POVM cover: `6` line ONBs + `4` exact 4-outcome line trines).
  - **`Cabello-5 + 1 E57 basis`** (`2` orbits = `17` configs) & **`Cabello-5 + 1 Titov POVM`** (`3` orbits = `12` configs): **exact `min = f_cov = 9`** at `I₃/3` (`6×9 = 54`).
  - **`4 MUBs + 2 E57 bases`** (`7` orbits = `153` pairs): **`5/7` orbits (`135/153`) closed exact all-state `W = {I₃/3}` and `min = f_cov = 12`**; remaining `2/7` orbits (`18/153`) exact at `I₃/3`: `min = f_cov = 10` (`E(11,13)`, `orb=9`) and `min = f_cov = 12` (`E(11,16)`, `orb=9`).
  - **`4 MUBs + 3 Titov POVMs`** (`m = 7`, ALL `9/9` orbits = `220/220` triples): **ALL `9/9` orbits closed exact all-state `W = {I₃/3}` and `min ≥ 10`** (no `7×7`, `7×8`, or `7×9` at ANY state!); `4` orbits exact two-sided `min = 10` (`7×10 = 70`), `5` orbits `10 ≤ f_cov ≤ min ≤ 11` (`numerical`: `f_cov = 10.5, min = 11`).
  - **`Peres-33 p7 + 1`** (`m = 8`, ALL `3` `O(3, ℤ)` orbits = `10` configs: `6 b6 + 3 bisec + 1 tet0`): **ALL `3` orbits closed exact two-sided `min = 7` at `I₃/3` over `ℤ[√2]`** (`8×7 = 56`, ruling out an all-real `8×6 = 48` beating `Peres-33 7×7 = 49`!).

---

## 2. Detailed Results Table

### 2.1 Primary Sum-14 Targets (`4 MUBs + 2 Titov` & `8 of Cabello's 9`)

| Family | Orbit Rep (`E57` / `Titov`) | Orbit Size | State Scope | Exact `W` | Exact `f_cov` | Exact `min` | Product | Certificate Mechanism |
|---|---|---:|---|---|---|---|---:|---|
| **`4 MUBs + 2T`** | `[0,10,12,14] + T(0,1)` | `3` | **All states (`exact`)** | `{I₃/3}` (`60` duals, rk `8`) | **`11`** | **`11`** | `66` | `11`-clique + `11` Titov POVMs |
| **`4 MUBs + 2T`** | `[0,10,12,14] + T(0,3)` | `27` | **All states (`exact`)** | `{I₃/3}` (`60` duals, rk `8`) | **`11`** | **`11`** | `66` | `11`-clique + `10` Titov + `B7` |
| **`4 MUBs + 2T`** | `[0,10,12,14] + T(3,4)` | `9` | **All states (`exact`)** | `{I₃/3}` (`60` duals, rk `8`) | **`11`** | **`11`** | `66` | `11`-clique + `11` Titov POVMs |
| **`4 MUBs + 2T`** | `[0,10,12,14] + T(3,6)` | `27` | **All states (`exact`)** | `{I₃/3}` (`60` duals, rk `8`) | **`11`** | **`11`** | `66` | `11`-clique + `10` Titov + `B1` |
| **`8 of Cabello's 9`** | `E57 [1..8]` | `9` | **All states (`exact`)** | non-trivial `W` | `≥ 6` *(R4)* | **`≥ 7`** | `≥ 56` | `K=6` tree (`9,832`n, `47` cuts, `538` prunes) |
| **`8 of Cabello's 9`** | `E57 [1..8]` | `9` | **`G = I₃/3` (`exact`)** | `I₃/3 ∈ W` | **`7`** | **`9`** | `72` | `7`-clique + half-int `7`-cover; `K=8` tree (`87,091`n) + `9`-ONB cover |

*Why `W(4 MUBs + 2T) = {I₃/3}` (`exact` mechanism):* The traceless matrix `H₀ = [[-1,-1,0],[-1,0,0],[0,0,1]]` (from the `4 MUBs` self-test) is PSD on `e₀^⊥`, `(1,1,1)^⊥`, `(1,1,ω)^⊥`, `(1,1,ω²)^⊥`, **and also** on the two SIC ray planes `(1,−ω,0)^⊥` and `(1,−ω²,0)^⊥`. Taking its Hesse Clifford orbit yields `60` traceless `ℤ[√−3]^9` single-word duals valid on every `4MUB + 2T` orbit (and `54` on every `4MUB + 3T` orbit!) that span the full 8D traceless Hermitian space (`rank = 8`) and sum to `0` with unit positive weights, forcing `G = I₃/3` even for rank-deficient marginals.

### 2.2 Sum-14 Neighbors (`ℤ[√−3]` & `ℤ[√2]`)

| Family | Orbits (Configs) | Exact Scope | Exact Lower Bound | Exact Upper Cover | Summary |
|---|---:|---|---|---|---|
| **`F7 - 0`** (`E57 [10..15]`) | `1` (`1`) | **All states (`exact`)** | **`W = ∅`** (`9` cuts) | — | No game at any state |
| **`F7 - k` (`k=1..6`)** | `1` (`6`) | `G = I₃/3` (`exact`) | `10`-clique (`min ≥ 10`) | `10` POVMs (`6` ONBs + `4` trines) | Exact `min = f_cov = 10` (`6×10=60`) |
| **`Cabello-5 + 1 E57`** | `2` (`17`: `9+8`) | `G = I₃/3` (`exact`) | `9`-clique (`min ≥ 9`) | `9` E57 ONBs | Exact `min = f_cov = 9` (`6×9=54`) |
| **`Cabello-5 + 1 Titov`** | `3` (`12`: `3+3+6`) | `G = I₃/3` (`exact`) | `9`-clique (`min ≥ 9`) | `9` E57 ONBs | Exact `min = f_cov = 9` (`6×9=54`) |
| **`4 MUBs + 2 E57`** | `7` (`153`) | **All states** on `5/7` (`135`); `I₃/3` on `2/7` (`18`) | `5/7`: `W={I₃/3}` & `12`-clique; `E(11,13)`: `10`-clique; `E(11,16)`: `12`-clique | `12` (`6` orbs) / `10` (`E(11,13)`) | Exact `min = f_cov ∈ {10, 12}` (`60, 72`) |
| **`4 MUBs + 3 Titov`** (`m=7`) | `9` (`220`) | **All states (`exact`)** | **All `9/9`**: `W={I₃/3}` (`54` duals) & `10`-clique (`min ≥ 10`) | `10` (`4` orbs) / `11` (`5` orbs) | All-state `min ≥ 10` (`≥ 70`); `numerical` `f_cov=10.5, min=11` on `5` orbs |
| **`Peres-33 p7 + b6_0`** (`m=8`) | `1` (`6`) | `G = I₃/3` (`exact`, `ℤ[√2]`) | `K=6` tree (`82`n, `66` prunes) | `7` (`b6 + tet0`) | Exact `min = 7` (`8×7=56`, real) |
| **`Peres-33 p7 + bisec_0`** (`m=8`) | `1` (`3`) | `G = I₃/3` (`exact`, `ℤ[√2]`) | `7`-clique (`21` pairs) | `7` (`b6 + tet0`) | Exact `min = 7` (`8×7=56`, real) |
| **`Peres-33 p7 + tet0`** (`m=8`) | `1` (`1`) | `G = I₃/3` (`exact`, `ℤ[√2]`) | `K=6` tree (`929`n, `345` prunes) | `7` (`b6 + tet0`) | Exact `min = 7` (`8×7=56`, real) |

*Note on non-maximal states (`numerical`):* For `8 of Cabello's 9`, pre-certification probes (`results/screen_sum14_prelim.json`) at `6` extreme states of `W([1..8])` (`dI ∈ [0.044, 0.143]`) all confirmed `7`-cliques and `lp_lb` up to `34.43`, superseded by the exact all-state `min ≥ 7` proof above. Global PC-1816 minimum remains **OPEN** (`5 × 9 = 45`; best repo all-real `7 × 7 = 49`).

---

## 3. Certificates & Verification

Four compressed exact certificates (`242,093 B` = `0.231 MiB` total):
- [`certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz`](certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz) (`4,380 B`)
- [`certs/cert_8of9_allstate_min7_zsqrt3.json.gz`](certs/cert_8of9_allstate_min7_zsqrt3.json.gz) (`207,786 B`)
- [`certs/cert_sum14_neighbors_zsqrt3.json.gz`](certs/cert_sum14_neighbors_zsqrt3.json.gz) (`15,944 B`)
- [`certs/cert_peres_p7_plus1_zsqrt2.json.gz`](certs/cert_peres_p7_plus1_zsqrt2.json.gz) (`13,983 B`)

Run sandboxed on stock `/usr/bin/python3 -B` (Python 3.9.6 stdlib only):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/sum14 && bash verify_all.sh
```
Checks `SHA256SUMS`, clean tree hygiene, AST stdlib-only / zero-float / zero-unused-defs, `-O` and `PYTHONOPTIMIZE=1` rejection, all four exact certificate bundles, zero-drift JSON summary reconciliation, and `32/32` hostile negative controls (~`3.5 s`).
