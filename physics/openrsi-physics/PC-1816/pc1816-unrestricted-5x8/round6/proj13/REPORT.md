# PC-1816 Round 6 Report — Track 2 (`proj13`): Exact `R_min(7..13)`, Unconditional `R ≥ 18`, `distinct_sos` Core Certifier, and Streaming LRAT Pipeline

**Status:** Global existence of a projective-both-sides two-qutrit pseudo-telepathy (PT) game at $|\Phi_3\rangle$ with question product $|X|\cdot|Y| < 45$ (specifically $5\times 8 = 40$ or $6\times 7 = 42$) remains **OPEN** (current record: Cabello $5\times 9 = 45$, $R = 33$ `[literature]`).

**Claim labels used throughout:** `[exact]` (machine-verified zero-float integer/rational/polynomial arithmetic and LRAT proof replay), `[numerical]` (floating-point overlap, LP/MILP, or truncated probe), `[negative search]` (bounded/sampled or time-limited search finding no counterexample), `[literature]` (published prior result).

---

## Conventions & Hypotheses

1. **Steered / conjugated-Bob ray count $R = |A \cup B^*|$:** For $|\Phi_3\rangle = \frac{1}{\sqrt{3}}(|00\rangle + |11\rangle + |22\rangle)$, $\langle\Phi_3|(u \otimes v)\rangle = \frac{1}{\sqrt{3}}\langle v^*, u\rangle$, so a projective outcome pair $(u, v)$ has zero quantum probability iff $u \perp v^*$ in $\mathbb{C}^3$. Throughout, $A$ denotes the set of distinct projective rays (1D subspaces of $\mathbb{C}^3$) used by Alice, $B^*$ the complex-conjugated rays used by Bob, and $R = |A \cup B^*|$ their union size.
2. **Complete-triple Kochen–Specker (KS) sets (`ks_uncond_d`):** A finite set of $R$ pairwise distinct rays in $\mathbb{C}^3$ (whose orthogonality graph $G$ is automatically $C_4$-free) such that every vertex lies in at least one triangle (complete orthonormal basis, ONB, of $\mathbb{C}^3$) and there is no $\{0,1\}$-coloring assigning exactly one `1` per triangle and at most one `1` per orthogonal pair.
   - **Zero distinct-basis assumption:** Any perfect projective two-qutrit PT game at $|\Phi_3\rangle$ yields a complete-triple KS set on its steered union $R = |A \cup B^*|$, because a valid $\{0,1\}$-coloring directly supplies a winning deterministic classical strategy (even if Alice and Bob share bases or repeat bases).
   - **Minimum degree $\ge 3$ reduction `[exact]`:** In a *minimum-$R$* complete-triple KS set, every vertex $v$ satisfies $\deg_G(v) \ge 3$. Indeed, if $v$ lies only in a single triangle $(v, a, b)$ and has no other orthogonalities ($\deg_G(v) = 2$), deleting $v$ (and the triangle $(v,a,b)$) yields a smaller complete-triple system; any $\{0,1\}$-coloring of the remainder has $f(a)+f(b) \le 1$ (since $a \perp b$ persists), and setting $f(v) = 1 - f(a) - f(b)$ validly extends the coloring to $G$, contradiction. (If removing $(v,a,b)$ drops $a$ or $b$ out of all triangles, iterate deletion; a nonempty $\{0,1\}$-uncolorable complete-triple core cannot remain empty, so minimality forces $\deg(v) \ge 3$ for all $v$.)
3. **Distinct-ONB packing (`onb_pack_d`):** $R_{\min}(k)$ is the minimum number of pairwise distinct rays in $\mathbb{C}^3$ supporting **$k$ pairwise distinct** complete ONBs (triangles). This bound explicitly requires the hypothesis of $k$ pairwise distinct ONBs.
   - **Monotonicity & triangle-edge restriction `[exact]`:** In `onb_pack_d`, every edge of $G$ is required to lie in at least one triangle (`[-e] + tris(e)`), and there is **no** $\deg(v) \ge 1$ requirement. Given any $k$ pairwise distinct ONBs on $R' \le R$ distinct rays in $\mathbb{C}^3$, discarding non-triangle orthogonalities keeps the same $k$ ONBs on the same $R'$ vectors (since neither `4basis` nor `distinct_sos` assumes non-edges are non-orthogonal, and any accidental triangle formed by those edges is also a valid ONB, only increasing $|T(G)| \ge k$), and appending $R - R'$ generic isolated rays non-orthogonal to all existing rays gives a valid $R$-vertex instance with the same $D = \max_v \operatorname{tri\_deg}(v) \in [\lceil 3k/R \rceil, \lfloor (R-1)/2 \rfloor]$. Thus closing `onb_pack_d(k, R)` across all $D \in [\lceil 3k/R \rceil, \lfloor (R-1)/2 \rfloor]$ directly implies $R_{\min}(k) \ge R + 1$ for *all* $R' \le R$.

---

## Executive Summary & Budget Compliance

| Metric / Result | Round 5 Frozen Baseline | Round 6 (`round6/proj13/`) | Label |
|---|---|---|---|
| Unconditional complete-triple KS / PT bound ($R = \|A \cup B^*\|$) | $R \ge 17$ (`R03..R16`) | **$R \ge 18$** (`R17` closed for all $D \in \{2,3,4\}$) | `[exact]` |
| $R = 18$ unconditional partial closure | none | **$D \in \{1, 3, 4\}$ closed**; only $D = 2$ remains open | `[exact]` |
| $R_{\min}(11)$ ($\mathbb{R}^3$ & $\mathbb{C}^3$, distinct ONBs) | $\in \{18, 19\}$ | **$R_{\min}(11) = 18$** (plastic constant $\mathbb{Z}[q]/(q^6+q^4-1)$) | `[exact]` |
| $R_{\min}(12)$ ($\mathbb{R}^3$ & $\mathbb{C}^3$, distinct ONBs) | $\in \{18, 19, 20\}$ | **$R_{\min}(12) = 20$** (2-ray jump; `k12_R19` closed $D=2..9$, $\mathbb{Z}^3$ witness) | `[exact]` |
| $R_{\min}(13)$ ($\mathbb{R}^3$ & $\mathbb{C}^3$, distinct ONBs) | $\in \{20, 21, 22\}$ | **$R_{\min}(13) = 21$** (`k13_R20` closed $D=2..9$, plastic-constant witness) | `[exact]` |
| Distinct-per-party $5\times 8$ / $6\times 7$ ($d = \|A \cap B^*\|$ shared bases) | $d=0: R\ge 20$; $d=1: R\ge 18$ | **$d=0: R \ge 21$**; **$d=1: R \ge 20$**; $d=2: R \ge 18$; all: $R \ge 18$ | `[exact]` |
| `distinct_sos` strict-distinctness $\mathbb{C}^3$ cores | 0 | **12 certs** (`10,761 B`; 4 referenced, 837 LRAT refs; 262/262 edge drops) | `[exact]` |
| Compressed LRAT proofs (`proofs/*.lrat.gz`) | `26` `.json.gz` | **22 `.lrat.gz`**, `400,030,165 B` (**`381.50 MiB` $\le 650$ MiB cap**) | `[exact]` |
| Standalone Python 3.9.6 stdlib replay (`verify_round6.py`) | `219.99 s` | **`160.60 s`** (pre-final) / verified $\le 270$ s cap via `verify_all.sh` | `[exact]` |
| Hostile negative controls (`--selftest`, rejects `-O`) | 46 | **82** (incl. explicit `Z_M: None -> CertError` fix) | `[exact]` |
| High-$R$ algebraic + CEGAR $< 45$ hunt | 0 games $< 45$ | **0 games $< 45$** (108/108 CEGAR models exact-rejected, 0 LM) | `[negative search]` |

*Note on frozen cross-references:* Round 6 leaves `round5/proj13/` untouched. The unconditional theorem $R \ge 18$ combines trivial $R \in \{1, 2\}$ (cannot contain a triangle), frozen `round5/proj13/proofs/ks_uncond_R03.json.gz`..`ks_uncond_R16.json.gz` (closing $R = 3..16$, audited PASS in Round 5), and `round6/proj13/proofs/ks_uncond_R17_D{2,3,4}.lrat.gz` (closing $R = 17$). Similarly, the lower bounds in $R_{\min}(7..11)$ come from frozen `round5/proj13/proofs/onb_k07_R12..onb_k11_R17.json.gz`, while all 7 upper-bound witnesses ($k=7..13$) and the self-contained lower bounds for $k=12$ (`R=19`) and $k=13$ (`R=20`) live directly inside `round6/proj13/`.

---

## 1. Two-Sided Exact Resolution of $R_{\min}(7..13)$ over $\mathbb{R}^3$ and $\mathbb{C}^3$ `[exact]`

Combining our exact algebraic upper-bound witnesses (`results/exact_onb_witnesses_r6.json`, all realized over **$\mathbb{R}^3 \subset \mathbb{C}^3$**) with exact machine-checked $\mathbb{C}^3$ lower-bound proofs yields the complete sequence **$R_{\min}(7..13) = 13, 15, 16, 17, 18, 20, 21$** over **both $\mathbb{R}^3$ and $\mathbb{C}^3$** (with a striking 2-ray jump $18 \to 20$ at $k=12$):

| $k$ ONBs | Reiman $C_4$-free LB `[exact]` | Lower-bound proof (`ℂ³`) `[exact]` | Exact upper-bound witness (`ℝ³`) `[exact]` | $\|E\|$ | Ring | $\max\|c\|$ | $D$ (`sym_v2` SAT) | $\max\|\langle u,v\rangle\|$ `[numerical]` | **$R_{\min}(k)$** `[exact]` |
|---:|---:|---|---|---:|---|---:|---:|---:|---:|
| 7 | 12 | `r5: onb_k07_R12.json.gz` | `onb_k07_R13` | 21 | $\mathbb{Z}$ | 2 | 3 | `0.942809` | **13** |
| 8 | 13 | `r5: onb_k08_R14.json.gz` | `onb_k08_R15` | 24 | $\mathbb{Z}$ | 11 | 3 | `0.983192` | **15** |
| 9 | 14 | `r5: onb_k09_R15.json.gz` | `onb_k09_R16` | 27 | $\mathbb{Z}$ | 7 | 2 | `0.904534` | **16** |
| 10 | 15 | `r5: onb_k10_R16.json.gz` | `onb_k10_R17` | 30 | $\mathbb{Z}$ | 5 | 3 | `0.948683` | **17** |
| 11 | 16 | `r5: onb_k11_R17.json.gz` | **`onb_k11_R18`** | 33 | $\mathbb{Z}[q]/(q^6+q^4-1)$ | 30 | 2 | `0.937993` | **18** |
| 12 | 17 | **`r6: onb_k12_R19_D2..D9.lrat.gz`** | `onb_k12_R20` | 36 | $\mathbb{Z}$ | 16 | 3 | `0.948683` | **20** |
| 13 | 18 | **`r6: onb_k13_R20_D2..D9.lrat.gz`** | **`onb_k13_R21`** | 39 | $\mathbb{Z}[q]/(q^6+q^4-1)$ | 30 | 3 | `0.937993` | **21** |

- **Plastic-constant realization of `onb_k11_R18` and `onb_k13_R21` `[exact]`:** Exact elimination of the surviving `(11, 18)` graph yielded coordinates in $\mathbb{Z}[q]/(q^6 + q^4 - 1)$, where $q^2 = 1/\rho \approx 0.754877666246693$ is the inverse **plastic constant** ($\rho^3 = \rho + 1$, $q \approx 0.8688369618327093$ `[numerical]`), with `0` extra accidental orthogonal pairs. Appending two ONBs `(4, 18, 19)` and `(8, 18, 20)` via $v_{18} = v_4 \times v_8$ directly produces `onb_k13_R21` in the same ring with identical $\max|c| = 30$.
- **Zero-float verification of $\mathbb{Z}[q]/(q^6+q^4-1)$ `[exact]`:** Without assuming irreducibility externally, `verify_round6.py` checks (i) exact rational Intermediate Value Theorem sign change $f(0) = -1 < 0 < 1 = f(1)$ on $f(q) = q^6 + q^4 - 1$ guaranteeing a real root $q \in (0, 1)$, (ii) every triangle edge dot product reduces identically to `0 mod f(q)`, and (iii) every vector has a coordinate (and every distinct pair's cross product has a coordinate) $c(q)$ satisfying exact `Fraction` Euclidean $\gcd(c(q), f(q)) = 1$ in $\mathbb{Q}[q]$, hence nonzero at *every* root of $f(q)$.
- **Corollaries for distinct-per-party projective $5\times 8$ and $6\times 7$ PT games at $|\Phi_3\rangle$ `[exact]`:** If Alice has $|X|$ pairwise distinct ONBs and Bob has $|Y|$ pairwise distinct ONBs with $|X|+|Y| = 13$ and $d = |A_{\text{bases}} \cap B^*_{\text{bases}}|$ shared conjugated bases, then $A \cup B^*$ contains $k = 13 - d$ pairwise distinct ONBs:
  - $d = 0 \implies k = 13 \implies R \ge R_{\min}(13) = 21$ (up from $20$ in Round 5).
  - $d = 1 \implies k = 12 \implies R \ge R_{\min}(12) = 20$ (up from $18$ in Round 5).
  - $d = 2 \implies k = 11 \implies R \ge R_{\min}(11) = 18$.
  - Any $d$ (and even with repeated bases inside $A$ or $B$): **$R \ge 18$** unconditionally (§2).
- **Also re-verified in `verify_round6.py` `[exact]`:** Exact 4-basis 10-ray SOS identity over $\mathbb{Z}[i]$ (`17` positive even monomials + guards), exact $5\times 8$ shared-ray necessity ($\max_0 = 25, \max_1 = 65$, $65 + 7\cdot 25 = 240 < 243 \implies \sum_{a,b} E(a,b) \ge 2$), and Reiman $C_4$-free lower bounds for $k = 7..13$.

---

## 2. Upgraded Symmetry Breaking (`sym_v2`), Unconditional $R \ge 18$, and All 22 `.lrat.gz` Proofs `[exact]`

### Sound `D`-partition and matching pinning (`sym_v2`)

Partition any $C_4$-free complete-triple graph $G$ on $R$ vertices by its maximum triangle degree $D = \max_{v \in V} \operatorname{tri\_deg}(v)$. Relabel WLOG so vertex `0` attains $\operatorname{tri\_deg}(0) = D$, with its $D$ triangles (necessarily pairwise edge- and vertex-disjoint outside `0` by $C_4$-freeness) pinned to $(0, 2i+1, 2i+2)$ for $i = 0, \dots, D-1$, and $\operatorname{tri\_deg}(v) \le D$ for all $v \ge 1$.

- **Case `ks_uncond_d`, $D = 1$:** Every vertex lies in exactly one triangle, partitioning $V$ into $g = R/3$ vertex-disjoint triangles (so **$D = 1$ is empty whenever $3 \nmid R$**, including $R = 17$). When $3 \mid R$, `sym_v2` uses a **dedicated branch** pinning only $(3i, 3i+1, 3i+2)$ for $i = 0, \dots, g-1$ (with **no** matching pinning, avoiding any false assumption that two vertices of one triangle connect to the same second triangle), forbidding all other triangles, and imposing generator lex-leader under $S_g \wr S_3$.
- **Case `ks_uncond_d`, $D \ge 2$:** By $C_4$-freeness, vertices $k \in \{1, \dots, 2D\}$ have no cross-edges inside $\{1, \dots, 2D\}$ beyond their pinned triangles. Since $\deg(k) \ge 3$, each $k$ has an external neighbor $n(k) \in \{2D+1, \dots, R-1\}$. Any collision $n(k) = n(k')$ for $k \ne k'$ directly creates a 4-cycle $(0, k, n(k), k', 0)$ (since $0 \perp k, 0 \perp k', k \perp n(k), k' \perp n(k)$, whether $k, k'$ lie in the same triangle or different triangles). Hence all $2D$ external neighbors are **pairwise distinct**, proving:
  $$4D + 1 \le R \quad\text{and}\quad e(k, 2D + k) = \text{True}\;\;\forall k \in \{1,\dots,2D\}\text{ WLOG.}$$
  Generator lex-leader constraints break the exact stabilizer $(S_D \ltimes \mathbb{Z}_2^D) \times S_{R - 1 - 4D}$ (permuting $(2i+1, 2i+2)$ simultaneously with $(2D+2i+1, 2D+2i+2)$).
  - For $R = 17$: $D = 1$ empty ($3 \nmid 17$), $D \ge 5$ empty ($4D+1 \ge 21 > 17$), so valid $D = \{2, 3, 4\}$.
  - For $R = 18$: $D \ge 5$ empty ($4D+1 \ge 21 > 18$), so valid $D = \{1, 2, 3, 4\}$.
- **Case `onb_pack_d`:** Valid $D \in [\lceil 3k/R \rceil, \lfloor (R-1)/2 \rfloor]$. Pins `0`'s $D$ triangles, forbids extra edges incident to `0` (since every edge lies in a triangle and `0` has only those $D$ triangles), and applies generator lex-leader under $(S_D \ltimes \mathbb{Z}_2^D) \times S_{R - 1 - 2D}$.
  - For $(k=12, R=19)$: $\lceil 36/19 \rceil = 2$, $\lfloor 18/2 \rfloor = 9 \implies D \in \{2,\dots,9\}$.
  - For $(k=13, R=20)$: $\lceil 39/20 \rceil = 2$, $\lfloor 19/2 \rfloor = 9 \implies D \in \{2,\dots,9\}$.

### Complete Verified Proof Table (`round6/proj13/proofs/*.lrat.gz`)

Every byte count matches `os.path.getsize` and the archived summary JSONs (`results/summary_ks_17_r6.json`, `results/summary_ks_18_fast_r6.json`, `results/summary_onb_12_13_r6.json`). Replay seconds are single-threaded stock `python3 -B` (Python 3.9.6, stdlib only) from full 22-proof verification (`160.60 s` end-to-end including all certs, witnesses, classic KS controls, and `--selftest`).

| Proof file | Mode | $R$ | $D$ | $k$ | Leaves | Raw DRUP adds | Trimmed LRAT steps | Kept lemmas (`01col` / `4basis` / `dsos`) | Size (bytes) | Size (MiB) | Gen (s) | Replay (s) |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `ks_uncond_R17_D2.lrat.gz` | `ks_uncond_d` | 17 | 2 | — | 8 | 1,938,036 | 1,673,712 | 3,001 (`1,901 / 1,100 / 0`) | 238,481,070 | 227.43 | 174.23 | 98.174 |
| `ks_uncond_R17_D3.lrat.gz` | `ks_uncond_d` | 17 | 3 | — | 1 | 54,273 | 47,866 | 539 (`247 / 292 / 0`) | 3,987,790 | 3.80 | 4.62 | 1.600 |
| `ks_uncond_R17_D4.lrat.gz` | `ks_uncond_d` | 17 | 4 | — | 1 | 2,891 | 914 | 4 (`4 / 0 / 0`) | 14,453 | 0.01 | 0.08 | 0.015 |
| **Subtotal `ks_uncond_R17` (ALL valid $D$)** | | | | | **10** | **1,995,200** | **1,722,492** | **3,544 (`2,152 / 1,392 / 0`)** | **242,483,313** | **231.25** | **178.93** | **99.789** |
| `ks_uncond_R18_D1.lrat.gz` | `ks_uncond_d` | 18 | 1 | — | 1 | 4,371 | 1,709 | 57 (`57 / 0 / 0`) | 54,263 | 0.05 | 0.14 | 0.022 |
| `ks_uncond_R18_D3.lrat.gz` | `ks_uncond_d` | 18 | 3 | — | 4 | 797,120 | 689,261 | 1,898 (`722 / 1,176 / 0`) | 78,909,611 | 75.25 | 96.75 | 32.002 |
| `ks_uncond_R18_D4.lrat.gz` | `ks_uncond_d` | 18 | 4 | — | 1 | 3,828 | 1,845 | 27 (`24 / 3 / 0`) | 59,238 | 0.06 | 0.18 | 0.043 |
| **Subtotal `ks_uncond_R18` (partial; $D=2$ open)** | | | | | **6** | **805,319** | **692,815** | **1,982 (`803 / 1,179 / 0`)** | **79,023,112** | **75.36** | **97.07** | **32.067** |
| `onb_k12_R19_D2.lrat.gz` | `onb_pack_d` | 19 | 2 | 12 | 4 | 52,104 | 20,001 | 274 (`0 / 74 / 200`) | 4,128,884 | 3.94 | 15.89 | 1.265 |
| `onb_k12_R19_D3.lrat.gz` | `onb_pack_d` | 19 | 3 | 12 | 1 | 58,967 | 38,820 | 390 (`0 / 304 / 86`) | 10,549,424 | 10.06 | 15.46 | 3.696 |
| `onb_k12_R19_D4.lrat.gz` | `onb_pack_d` | 19 | 4 | 12 | 1 | 26,576 | 12,419 | 5 (`0 / 5 / 0`) | 1,745,191 | 1.66 | 2.01 | 0.574 |
| `onb_k12_R19_D5.lrat.gz` | `onb_pack_d` | 19 | 5 | 12 | 1 | 15,909 | 6,307 | 0 (`0 / 0 / 0`) | 277,459 | 0.26 | 0.53 | 0.111 |
| `onb_k12_R19_D6.lrat.gz` | `onb_pack_d` | 19 | 6 | 12 | 1 | 14,064 | 4,294 | 0 (`0 / 0 / 0`) | 95,529 | 0.09 | 0.39 | 0.059 |
| `onb_k12_R19_D7.lrat.gz` | `onb_pack_d` | 19 | 7 | 12 | 1 | 10,378 | 1,659 | 0 (`0 / 0 / 0`) | 33,745 | 0.03 | 0.29 | 0.045 |
| `onb_k12_R19_D8.lrat.gz` | `onb_pack_d` | 19 | 8 | 12 | 1 | 8,023 | 2,358 | 0 (`0 / 0 / 0`) | 29,754 | 0.03 | 0.25 | 0.047 |
| `onb_k12_R19_D9.lrat.gz` | `onb_pack_d` | 19 | 9 | 12 | 1 | 11,796 | 2,070 | 0 (`0 / 0 / 0`) | 24,395 | 0.02 | 0.31 | 0.049 |
| **Subtotal `onb_k12_R19` (ALL valid $D=2..9$)** | | | | | **11** | **197,817** | **87,928** | **669 (`0 / 383 / 286`)** | **16,884,381** | **16.10** | **35.13** | **5.846** |
| `onb_k13_R20_D2.lrat.gz` | `onb_pack_d` | 20 | 2 | 13 | 4 | 99,722 | 45,628 | 317 (`0 / 77 / 240`) | 11,275,611 | 10.75 | 29.14 | 3.454 |
| `onb_k13_R20_D3.lrat.gz` | `onb_pack_d` | 20 | 3 | 13 | 4 | 169,368 | 107,613 | 1,130 (`0 / 819 / 311`) | 43,183,304 | 41.18 | 70.80 | 15.349 |
| `onb_k13_R20_D4.lrat.gz` | `onb_pack_d` | 20 | 4 | 13 | 1 | 39,655 | 21,733 | 25 (`0 / 25 / 0`) | 6,072,756 | 5.79 | 5.83 | 2.054 |
| `onb_k13_R20_D5.lrat.gz` | `onb_pack_d` | 20 | 5 | 13 | 1 | 25,648 | 9,447 | 0 (`0 / 0 / 0`) | 790,947 | 0.75 | 1.13 | 0.258 |
| `onb_k13_R20_D6.lrat.gz` | `onb_pack_d` | 20 | 6 | 13 | 1 | 16,565 | 6,571 | 0 (`0 / 0 / 0`) | 200,220 | 0.19 | 0.54 | 0.098 |
| `onb_k13_R20_D7.lrat.gz` | `onb_pack_d` | 20 | 7 | 13 | 1 | 6,398 | 1,874 | 0 (`0 / 0 / 0`) | 51,509 | 0.05 | 0.28 | 0.065 |
| `onb_k13_R20_D8.lrat.gz` | `onb_pack_d` | 20 | 8 | 13 | 1 | 9,022 | 2,742 | 0 (`0 / 0 / 0`) | 33,986 | 0.03 | 0.30 | 0.055 |
| `onb_k13_R20_D9.lrat.gz` | `onb_pack_d` | 20 | 9 | 13 | 1 | 14,629 | 2,562 | 0 (`0 / 0 / 0`) | 31,026 | 0.03 | 0.45 | 0.057 |
| **Subtotal `onb_k13_R20` (ALL valid $D=2..9$)** | | | | | **14** | **381,007** | **198,170** | **1,472 (`0 / 921 / 551`)** | **61,639,359** | **58.78** | **108.47** | **21.390** |
| **GRAND TOTAL (22 `.lrat.gz` files)** | | | | | **41** | **3,379,343** | **2,701,405** | **7,667 (`2,955 / 3,875 / 837`)** | **400,030,165** | **381.50** | **419.60** | **159.092** |

*(Rounding note: `onb_k12_R19` + `onb_k13_R20` subtotal = `78,523,740 B` = `74.89 MiB`, since `16.102 + 58.784 = 74.886 MiB`; grand total `400,030,165 / 1,048,576 = 381.4985 MiB`.)*

**Theorem (`R = 18` structural corollary) `[exact]`:** Any complete-triple KS set in $\mathbb{C}^3$ on $R = 18$ rays — and hence any projective-both-sides two-qutrit PT game at $|\Phi_3\rangle$ with steered union $|A \cup B^*| = 18$ — must satisfy $\max_v \operatorname{tri\_deg}(v) = 2$ (every ray lies in at most 2 complete ONBs).

### Stretch-Slice Stop-Rule Probes (`results/stretch_probes_r6.json`) `[negative search]`

Per the Round 6 stop rule (stop any single stretch slice projected $> 500$ MiB compressed or $> 200$ s single-threaded replay):
- **`ks_uncond` $R = 18, D = 2$:** Timed out at `25.11 s` with `757,779` conflicts, `1,383` `4basis` lemmas, and `1,821` `01col` lemmas already emitted. Since $R = 17, D = 2$ alone is `227.43 MiB` and replays in `98.17 s` (and $R=18, D=3$ jumped `19.8×` in bytes over $R=17, D=3$: `3.80 -> 75.25 MiB`), $R = 18, D = 2$ was stopped cleanly as exceeding the single-slice budget.
- **`onb_pack` $k = 14, R = 21$ (15 s/slice probe):** $D = 4..10$ solved `UNSAT` in `0.06–2.99 s` (`unk = 0`); $D = 3$ hit `TIMEOUT` at `15.09 s` (`546` `4basis`, `128` `dsos`, `unk = 0`); $D = 2$ hit `TIMEOUT` at `15.08 s` with `65` uncertified models (not needed for $5\times 8$ or $6\times 7$, which have at most $13$ distinct bases).

---

## 3. Automated 2-Phase-Gauged `distinct_sos` Core Certifier `[exact]`

Pure-orthogonality SDP relaxations cannot forbid graphs that admit *collapsed-ray* realizations (assigning collinear vectors to distinct vertices). `certify_distinct_sos.py` certifies strict-distinctness $\mathbb{C}^3$-unrealizability via exact polynomial Positivstellensatz identities:

1. **Base frame & 2-phase diagonal $U(3)$ gauge:** Pin one triangle `base_tri` to the standard basis $(e_0, e_1, e_2)$. Using a diagonal unitary $\operatorname{diag}(e^{i\phi_0}, e^{i\phi_1}, e^{i\phi_2}) \in U(3)$, any **acyclic forest** of at most 2 axis pairs `{one_axis, param_axis}` on $\{0, 1, 2\}$ scales up to two seed rays (each orthogonal to the third axis and distinct from the base rays) to **strictly positive real parameters** $t, q > 0$ simultaneously (`verify_round6.py` enforces acyclicity and rejects duplicate axis pairs or 3-cycles).
2. **Hermitian cross-product propagation:** Any vertex $w$ adjacent to two already-assigned distinct vertices $u_1 \ne u_2$ must lie along $v_{u_1}^* \times v_{u_2}^*$, which is **guaranteed nonzero** because $u_1, u_2$ represent distinct rays. Strictly positive factors (monomials in $t, q > 0$ or proven positive polynomials) are cancelled with exact polynomial quotient verification (`raw == div_poly * quot`).
3. **Contradiction polynomial:** Closing a remaining orthogonality edge $v_a^\dagger v_b = 0$ yields a polynomial constraint $h(t, q) = 0$; multiplying by an explicit sparse multiplier gives an exact identity in $\mathbb{Z}[t, q]$ whose RHS is a strictly positive polynomial on $(0, \infty)^2$ (positive integer coefficients, at least one term using only positive variables).

All **12** archived certificates (`round6/proj13/certs/r6_dsos_*.json`, audited in `results/certs_r6_audit.json`) have `vars = ['t', 'q']`, `n_cons = 1`, **0 pairwise isomorphisms**, **262/262 (100%) single-edge-drop rejections**, and **0 injective subgraph embeddings** in `E57` (`57v/174e`), `Peres-33` (`33v/72e`), `Conway–Kochen-31` (`31v/71e`), `real2` (`49v/138e`), `onb_k11_R18` (`18v/33e`), and `onb_k13_R21` (`21v/39e`). Only **4** certificates (`01, 02, 04, 05`) are needed to close 100% of `onb_k12_R19` and `onb_k13_R20` (`837` kept LRAT lemmas, zero SDP cores, zero unknowns); the other 8 are bonus verified obstructions pre-seeded into `cegar_r6.py`.

| Certificate ID | $R$ | $\|E\|$ | RHS terms | Bytes | Edge drops rejected | LRAT refs (`k12_D2 / k12_D3 / k13_D2 / k13_D3`) | Embeddings in 6 pos. controls |
|---|---:|---:|---:|---:|---:|---|---:|
| `r6_dsos_01_13v_22e` | 13 | 22 | 3 | 789 | 22/22 | **157** (`57 / 0 / 66 / 34`) | 0 |
| `r6_dsos_02_13v_22e` | 13 | 22 | 5 | 809 | 22/22 | **374** (`87 / 27 / 96 / 164`) | 0 |
| `r6_dsos_03_13v_22e` | 13 | 22 | 11 | 845 | 22/22 | 0 (CEGAR pool) | 0 |
| `r6_dsos_04_13v_22e` | 13 | 22 | 1 | 824 | 22/22 | **231** (`56 / 24 / 78 / 73`) | 0 |
| `r6_dsos_05_12v_20e` | 12 | 20 | 6 | 779 | 20/20 | **75** (`0 / 35 / 0 / 40`) | 0 |
| `r6_dsos_06_14v_24e` | 14 | 24 | 16 | 1,064 | 24/24 | 0 (CEGAR pool) | 0 |
| `r6_dsos_07_12v_20e` | 12 | 20 | 10 | 931 | 20/20 | 0 (CEGAR pool) | 0 |
| `r6_dsos_08_12v_20e` | 12 | 20 | 16 | 861 | 20/20 | 0 (CEGAR pool) | 0 |
| `r6_dsos_09_12v_20e` | 12 | 20 | 12 | 976 | 20/20 | 0 (CEGAR pool) | 0 |
| `r6_dsos_10_13v_22e` | 13 | 22 | 10 | 1,018 | 22/22 | 0 (CEGAR pool) | 0 |
| `r6_dsos_11_14v_24e` | 14 | 24 | 9 | 918 | 24/24 | 0 (CEGAR pool) | 0 |
| `r6_dsos_12_14v_24e` | 14 | 24 | 17 | 947 | 24/24 | 0 (CEGAR pool) | 0 |
| **Total (12 certs)** | | **262** | | **10,761** | **262/262** | **837** (`200 + 86 + 240 + 311`) | **0** |

**Round 5 pure-dual regression & `Z_M: None` fix `[exact]`:** Closing Round 5 audit minor note #3 (`round5/proj13/verify_round5.py:446`), `verify_round6.py` aligns `verify_pure_dual_cert` identically with the audited Round 4/5 dual schema (`Z_M`, `Z_u`, `Z_q`, `mu`, `nu`, `alpha`, `beta`) and explicitly rejects `Z_M: None` with `CertError("Z_M: explicit None is forbidden (omit key when unused)")`. All 3 real Round 5 pure-dual certificates (`r5_onb_pack_mlp_15v_27e.json`, `r5_onb_pack_mlp_16v_28e.json`, `r5_onb_pack_regamma_sdp_17v_33e.json`) pass `verify_round6.verify_core_cert` and raise `CertError` when `Z_M` is set to `None` (logged in `results/certs_r6_audit.json`).

---

## 4. Compact Streaming `.lrat.gz` Format & Trusted Computing Base `[exact]`

- **Untrusted offline generator helper (`drup2lrat.c`):** 570-line pure-C backward-trimming DRUP $\to$ LRAT compiler compiled offline with Apple `clang 21.0.0 -O3 -Wall -Wextra` (0 warnings; compiled binary kept in `/tmp` during generation and removed before archiving — **zero Mach-O binaries** in `round6/proj13/`). Implements 2-watched-literal BCP (preserving sorted `cl->lits` order), backward trail marking, `--n-fixed` unused-lemma pruning with dense ID remapping, and live-interval streaming deletion lines `d <cids...> 0`. **`drup2lrat.c` is strictly untrusted and never executed by `verify_all.sh`.**
- **Trusted verifier (`verify_round6.py`):** 2,244-line standalone stock Python 3.9.6 standard-library script (`zero` external or cross-folder imports, rejects `-O` / `not __debug__`). Rebuilds every `rebuild_cnf_v2` CNF from scratch, verifies exact cube completeness over all $2^{|\text{split}|}$ leaves, validates every kept lazy lemma (`01col`, `4basis`, `dsos`, `core`), replays every LRAT addition via strict C-level regex token validation (`_LRAT_ADD_RE`, `_LRAT_DEL_RE`), non-tautology/no-dup checks, strict sequential forward unit-propagation over active (non-deleted) hint IDs, deletion hygiene (no double deletes, no hint on deleted ID), and EOF hygiene.
- **Classic KS positive controls `[exact]`:** Rebuilt from exact ring coordinates inside `verify_round6.py`, verified $\{0,1\}$-uncolorable (and dropping a triangle restores $\{0,1\}$-colorability under `--selftest`), and verified via an **explicit total Boolean assignment** satisfying every single clause of `rebuild_cnf_v2('ks_uncond_d', R, D)`:
  - `E57` (`57v/174e/22b` over $\mathbb{Z}[\omega]$) containing **Cabello $5\times 9$** (`33v/78e/14t`, $D = 4$, `0/243` surviving classical words).
  - **Peres-33** (`33v/72e/16t` over $\mathbb{Z}[\sqrt{2}]$, $D = 4$).
  - **Conway–Kochen-31** (`31v/71e/17t` over $\mathbb{Z}^3$, $D = 4$; already a complete-triple KS set without adding its 20 orthogonal-pair completion rays).
- **82 hostile negative controls (`--selftest`) `[exact]`:** Covers Bareiss SPD rejections, pure-dual schema & `Z_M: None` rejections, `distinct_sos` edge drops / duplicate axis-pair & 3-cycle phase-gauge tampering / RHS/SOS/guard/quotient tampering, $\mathbb{Z}$ and $\mathbb{Z}[q]$ algebraic witness tampering (incl. reducible minpoly `gcd != 1`), strict integer token parser, and streaming LRAT mutations (forged tag, bad format, dropped final empty clause skipping trailing `d` lines, trailing garbage, unterminated line, `lemmas=null`, cube mismatch, non-consecutive CID, self/forward hint, tautology, dup lit, empty hints, hint on deleted CID, double delete, truncated hints, reversed non-commutative $\ge 4$-hint chain, `END_LEAF` mismatch, and invalid/cross-mode/non-injective lemmas).

---

## 5. Balanced High-$R$ Positive $< 45$ Game Hunt `[negative search]`

### A. Algebraic KS libraries & closures (`hunt_ks_r6.py` $\to$ `results/algebraic_ks_hunt_r6.json`, `77.24 s`)

- **Live positive control:** Cabello $5\times 9$ inside `E57`: `uncovered = 0/243`, `n_special_lines = 69`, `LP = 9.0`, `MILP = 9`.
- **Exhaustive in-library basis sweeps ($m \in \{5, 6, 7\}$, Bob bases drawn from the library):**
  - `Conway_Kochen_31_Z` (`31v/71e/17b`, KS=`True`): `m=5`: `0/6,188` ($\min u = 6$); `m=6`: `0/12,376` ($\min u = 3$); `m=7`: `0/19,448` ($\min u = 1$).
  - `Peres_33_Zsqrt2` (`33v/72e/16b`, KS=`True`): `m=5`: `0/4,368` ($\min u = 11$); `m=6`: `0/8,008` ($\min u = 13$); `m=7`: **`1/11,440` ($\min u = 0$, `LP = 9.0`)** — recovers Peres-33's known $7\times 9 = 63$ partition (bonus positive control, $> 45$).
  - `YuOh_13_step1_25v` (`25v/48e/16b`, KS=`False`): `m=5`: `0/4,368` ($10$); `m=6`: `0/8,008` ($14$); `m=7`: `0/11,440` ($14$).
- **Sampled special-line evaluations (15 libraries, allowing *arbitrary external* Bob projective rays via special-line LP/MILP `[numerical]`/`[negative search]`):**

| Library | Rays / Edges / Bases | Complete-triple KS? | $m=5$ (cov/tested, $\min u$) | $m=6$ (cov/tested, $\min u$) | $m=7$ (cov/tested, $\min u$, LP) | Time (s) |
|---|---|---|---:|---:|---:|---:|
| `CK31_spec_lines` | `31 / 71 / 17` | `True` | `0/300 (5)` | `0/300 (3)` | `0/300 (2)` | 3.05 |
| `CK31_orth_comp` | `51 / 115 / 37` | `True` | `0/300 (8)` | `0/300 (7)` | `0/300 (4)` | 4.45 |
| `real2_49v_Z2` | `49 / 138 / 26` | `True` | `0/300 (9)` | `0/300 (4)` | `0/300 (2)` | 4.11 |
| `real2_orth_comp` | `109 / 258 / 86` | `True` | `0/220 (14)` | `0/220 (8)` | `0/220 (9)` | 3.78 |
| `Peres_57_comp` | `57 / 120 / 40` | `True` | `0/400 (9)` | `0/400 (16)` | `0/400 (10)` | 6.77 |
| `Zsqrt2_ext_bub`* | `109 / 330 / 38` | `True` | `0/260 (7)` | `0/260 (7)` | `0/260 (4)` | 3.78 |
| `YuOh_step2_c3` | `73 / 198 / 22` | `True` | `0/260 (7)` | `0/260 (3)` | `0/260 (1)` | 2.87 |
| `u8_roots` | `91 / 231 / 13` | `False` | `0/300 (20)` | `0/300 (32)` | `0/300 (48)` | 3.12 |
| `u8_orth_comp` | `283 / 615 / 205` | skipped (`None`) | `0/220 (28)` | `0/220 (48)` | `0/220 (108)` | 4.39 |
| `Z_zeta8_small` | `325 / 1212 / 56` | skipped (`None`) | `0/220 (20)` | `0/220 (32)` | `0/220 (48)` | 3.62 |
| `u12_roots` | `183 / 633 / 67` | `True` | `0/260 (18)` | `0/260 (32)` | `1/260 (0, lp=15.0)` | 5.38 |
| `u12_orth_comp` | `450 / 1167 / 334` | skipped (`None`) | `0/220 (52)` | `0/220 (57)` | `0/220 (127)` | 5.05 |
| `Z_phi_i_complex` | `295 / 1125 / 63` | skipped (`None`) | `0/220 (20)` | `0/220 (32)` | `0/220 (64)` | 4.29 |
| `H3_icosa_clos`† | `181 / 588 / 60` | `False` | `0/300 (18)` | `0/300 (21)` | `0/300 (36)` | 5.36 |
| `Plastic_k11_clos` | `78 / 186 / 17` | `False` | `0/260 (10)` | `0/260 (10)` | `0/260 (9)` | 3.27 |

**Result:** **0 games with $|X|\cdot|Y| < 45$** (only `u12_roots` covered all words at $m=7$, with `LP = 15.0`, product $\ge 105$).

*Naming & metadata transparency notes:*
- **Penrose-40 `[literature]`:** Penrose's classic 40-ray dodecahedral KS set is a spin-$3/2$ ($\mathbb{C}^4$, two-qubit) construction, not a $\mathbb{C}^3$ (qutrit) construction; omitted accordingly.
- † **`H3_icosa_clos`:** The free-text `penrose_40_note` field at line 2 of `results/algebraic_ks_hunt_r6.json` mentions Round 5's `H_3` closure size (`217v/72b`), whereas the actual Round 6 `H3_icosa_clos` entry computed in that file has `181v/588e/60b` (as reported above).
- \* **`Zsqrt2_ext_bub`:** Denotes the primitive rays in the alphabet $\{0, \pm 1, \pm\sqrt{2}, \pm 2\}^3$ (`109v/330e/38b`), **not** the minimal 33-ray Bub/Schütte KS set.

### B. Pre-Seeded Symmetry-Broken `5×8` and `6×7` CEGAR (`cegar_r6.py`, `18.0 s`/cube) `[negative search]`

Pre-seeded with all **80 exact $\mathbb{C}^3$ cores** (`65` Round 4 + `3` Round 5 + `12` Round 6 `distinct_sos`), covering the Round 5 `d=1, R ∈ [18, 27]` gap plus sharpened bounds $d=0, R \ge 21$ and $d=1, R \ge 20$. Every single model emitted by the SAT solver across both shapes was eliminated by **exact** filters (`4basis`, pre-seeded core embedding `emb`, or exact `M_lp` dual) — **zero models reached numerical LM (`lm = 0, num = 0`), zero games found, zero unresolved candidates**. All 21 cubes reached `TIME_LIMIT` (`18.0 s` budget each; non-exhaustive).

- **`5×8` (`results/cube_cegar_5x8_r6.json`, `10` cubes, `192.88 s` total):** `22` SAT models, **`22/22` exact-rejected** (`4b = 6+2`, `emb = 11`, `mlp = 3`, `sdp = 0`, `cls = 40`):
  - Active cubes: `5x8_d1_R20_29` (`1`, `R=26`), `5x8_d0_aa0_R21_29` (`6`, `R=26..28`), `5x8_d0_aa0_R30_34` (`4`, `R=30..33`, smallest `M_lp` `18v/33e`), `5x8_d0_aage1_R21_29` (`4`, `R=26..29`), `5x8_d0_aage1_R30_37` (`7`, `R=30..33`, smallest `M_lp` `19v/34e`).
  - Zero-model cubes (`TIME_LIMIT` in initial SAT search): `5x8_d1_R18_27`, `5x8_d1_R30_36`, `5x8_d0_aa0_R35_37`, `5x8_dge2_R18_26`, `5x8_dge2_R27_33`.
- **`6×7` (`results/cube_cegar_6x7_r6.json`, `11` cubes, `213.98 s` total):** `86` SAT models, **`86/86` exact-rejected** (`4b = 21+3`, `emb = 30`, `mlp = 32`, `sdp = 0`, `cls = 142`):
  - Active cubes: `6x7_d1_R18_27` (`1`, `R=26`), `6x7_d1_R20_29` (`2`, `R=27`, `sml 21v/40e`), `6x7_d1_R30_36` (`8`, `R=30..32`, `sml 22v/42e`), `6x7_d0_aa0_R21_29` (`39`, `R=26..29`, `sml 17v/31e`), `6x7_d0_aa0_R30_34` (`20`, `R=30..32`, `sml 21v/40e`), `6x7_d0_aage1_R21_29` (`7`, `R=25..29`, `sml 23v/44e`), `6x7_d0_aage1_R30_38` (`9`, `R=31..32`, `sml 18v/34e`).
  - Zero-model cubes: `6x7_ab0_R21_39`, `6x7_d0_aa0_R35_38`, `6x7_dge2_R18_26`, `6x7_dge2_R27_33`.

---

## 6. Scope Limits, Open Problems & Exact Replay Commands

### Scope Limits
1. **State & measurement class:** All results address projective-both-sides two-qutrit games on the maximally entangled state $|\Phi_3\rangle$ (PVMs = orthonormal bases of $\mathbb{C}^3$). General POVMs, non-maximally entangled states, and higher local dimensions are outside `proj13` scope.
2. **Global $5\times 8$ and $6\times 7$ remain OPEN:** Exact lower bounds rule out $R \le 17$ unconditionally (plus $R = 18$ for $D \ne 2$), $R \le 19$ for $k \ge 12$ distinct ONBs, and $R \le 20$ for $k \ge 13$ distinct ONBs; higher ray counts ($R \in [18, 39]$ depending on basis sharing) were only explored via bounded CEGAR and algebraic library sweeps.
3. **Complete-triple KS convention:** `R ≥ 18` matches the standard complete-triple (orthogonal-basis hypergraph) KS convention (where the smallest known example is Conway–Kochen-31, `31v/71e/17t` `[literature]`, and `24`-ray incomplete-basis partial sets require adding completion rays to form complete ONBs).
4. **Open stretch frontier:** Closing `ks_uncond` $R = 18, D = 2$ (the sole remaining case for unconditional $R \ge 19$) likely needs stronger graph/cubic-algebraic symmetry breaking or parallel cube-and-conquer beyond the single-slice `500 MiB / 200 s` budget; `onb_pack` $k = 14, R = 21$ remains open at $D \in \{2, 3\}$.

### Exact Replay Commands (Standard Sandbox, Stock System `python3` 3.9.6, Zero External Dependencies)

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/proj13
bash verify_all.sh
```

`verify_all.sh` enforces `unset PYTHONOPTIMIZE` and `PYTHONDONTWRITEBYTECODE=1`, checks `shasum -a 256 -c SHA256SUMS`, confirms `python3 -O -B verify_round6.py` exits nonzero, and executes:

```bash
python3 -B verify_round6.py \
  --selftest \
  --certs-dir certs \
  --witnesses results/exact_onb_witnesses_r6.json \
  proofs/*.lrat.gz
```

### Offline Regeneration Commands (Untrusted Generation Pipeline, Requires Scientific Python venv + `clang`)

```bash
clang -O3 -Wall -Wextra -o /tmp/proj13_r6_drup2lrat drup2lrat.c
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B prove_r6.py onb_12_13 --workers 4 --gz-level 9
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B prove_r6.py ks_17 --workers 4 --gz-level 9
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B prove_r6.py ks_18_fast --workers 4 --gz-level 9
```

### Directory Inventory (`round6/proj13/`, 51 checksummed files + `SHA256SUMS`)

- **Trusted verifier & runner:** `verify_round6.py` (2,244 lines), `verify_all.sh` (23 lines), `SHA256SUMS`.
- **Untrusted generators & search scripts:** `drup2lrat.c` (570 lines), `certify_distinct_sos.py` (851 lines), `prove_r6.py` (750 lines), `hunt_ks_r6.py` (442 lines), `cegar_r6.py` (106 lines).
- **Certificates (`certs/`, 12 files, `10,761 B`):** `r6_dsos_01_13v_22e.json`..`r6_dsos_12_14v_24e.json`.
- **Compact streaming LRAT proofs (`proofs/`, 22 files, `400,030,165 B` / `381.50 MiB`):** `ks_uncond_R17_D{2,3,4}.lrat.gz`, `ks_uncond_R18_D{1,3,4}.lrat.gz`, `onb_k12_R19_D{2..9}.lrat.gz`, `onb_k13_R20_D{2..9}.lrat.gz`.
- **Archived receipts (`results/`, 9 files):** `exact_onb_witnesses_r6.json`, `certs_r6_audit.json`, `summary_ks_17_r6.json`, `summary_ks_18_fast_r6.json`, `summary_onb_12_13_r6.json`, `stretch_probes_r6.json`, `algebraic_ks_hunt_r6.json`, `cube_cegar_5x8_r6.json`, `cube_cegar_6x7_r6.json`.
- **Report:** `REPORT.md`.
