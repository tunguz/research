# Exclusion of Three-Outsider Real Kochen–Specker Sets of Size ≤ 30 Relative to the Conway–Kochen Alphabet

**Problem:** Physics Commons PC-322 (three-outsider branch)

**Result:** All cases of the three-outsider exclusion are certified. The unrestricted minimum in PC-322 remains open.

---

## 1. Main Theorem and Frame-Invariant Corollary

Let $P \subset \mathbb{RP}^2$ denote the **49-ray Conway–Kochen alphabet**: the projective directions of all nonzero integer triples in $\{-2,-1,0,1,2\}^3$, normalized by coordinate $\gcd$ with first nonzero coordinate positive. A **KS coloring** of a finite ray set $S \subset \mathbb{RP}^2$ is a map $c : S \to \{0,1\}$ such that every orthogonal pair $\{x,y\} \subseteq S$ satisfies $c(x) + c(y) \le 1$ (including pairs belonging to no selected triple) and every complete mutually orthogonal triple $\{x,y,z\} \subseteq S$ satisfies $c(x) + c(y) + c(z) = 1$. A ray set $S$ is a **KS set** if it admits no KS coloring, and **vertex-critical** if deleting any single ray from $S$ restores colorability.

> **Theorem (Three-Outsider Exclusion).**
>
> No vertex-critical real Kochen–Specker set $S \subset \mathbb{RP}^2$ of size $|S| \le 30$ has exactly three rays outside $P$.

> **Corollary (Frame-Invariant Lower Bound on Outsiders).**
>
> Every real Kochen–Specker set $T \subset \mathbb{RP}^2$ (critical or not) of size $|T| \le 30$ has **at least four** rays outside $O(P)$ for every orthogonal transformation $O \in O(3)$.

*Proof of Corollary.* Fix an orthogonal frame $O \in O(3)$ and suppose for contradiction that a real KS set $T$ with $|T| \le 30$ satisfies $|T \setminus O(P)| \le 3$. Applying $O^{-1}$ preserves orthogonality, cardinality, and uncolorability, giving a real KS set $T' = O^{-1}(T)$ with $|T'| \le 30$ and $|T' \setminus P| \le 3$. Let $S \subseteq T'$ be an inclusion-minimal uncolorable subset of $T'$; then $S$ is a vertex-critical real KS set with $|S| \le |T'| \le 30$ and $|S \setminus P| \in \{0, 1, 2, 3\}$. Yohtaro Soga's predecessor theorem (`soga-pc322/pair-30.json`, independently re-verified here) excludes $|S \setminus P| \in \{0, 1, 2\}$ for $|S| \le 30$, and the Theorem above excludes $|S \setminus P| = 3$. Contradiction. $\square$

*Scope note.* This is a structural exclusion relative to orthogonal images of the 49-ray alphabet $P$. It leaves the unrestricted real KS minimum problem open in the known global range $25 \le m_{\mathbb{R}} \le 31$ (Li–Ganesh lower bound 25; Conway–Kochen upper bound 31).

---

## 2. Proof of the Theorem

### 2.1. Criticality Lemmas and Exhaustive Four-Way Partition

Let $S \subset \mathbb{RP}^2$ be a hypothetical vertex-critical real KS set with $|S| \le 30$ and exterior set $E := S \setminus P = \{u, v, w\}$ ($|E| = 3$), so $S_{\mathrm{in}} := S \cap P$ satisfies $|S_{\mathrm{in}}| \le 27$. For any exterior ray $x \notin P$, define its alphabet anchor set against the full 49-ray alphabet:
$$A(x) := \{p \in P : x \cdot p = 0\}.$$
Call $x$ **anchored** if $|A(x)| \ge 2$ and **weak** if $|A(x)| \le 1$.

1. **Complete triple and minimum degree $\ge 3$.** Every $x \in S$ belongs to at least one complete orthogonal triple $\{x,y,z\} \subseteq S$ (otherwise a coloring of $S \setminus \{x\}$ extends by $c(x) = 0$) and has degree $\deg_S(x) \ge 3$ in the orthogonality graph of $S$ (if $N_S(x) = \{y,z\}$ with $y \perp z$, any coloring $c$ of $S \setminus \{x\}$ has $c(y) + c(z) \le 1$, so setting $c(x) = 1 - c(y) - c(z) \in \{0,1\}$ satisfies both incident pairs and the unique incident triple).
2. **Anchored exterior rays lie in a 300-ray pool $C$.** If $|A(x)| \ge 2$, choosing distinct $p,q \in A(x)$ forces $x = [p \times q]$ in $\mathbb{R}^3$. Enumerating all $\binom{49}{2} = 1{,}176$ pairs in $P$ and removing $P$ yields exactly $|C| = 300$ directions (independently confirmed by scanning all primitive sign-normalized integer triples of coordinate height $3 \dots 8$ and retaining those orthogonal to $\ge 2$ rays in $P$). Exact integer dot products show that **no** $x \in C$ has both $|A(x)| \ge 3$ and an orthogonal pair inside $A(x)$. Hence every anchored ray in $E$ must have at least one orthogonal neighbor inside $E$.
3. **Weak exterior rays.** If $x \in E$ is weak ($|A(x)| \le 1$), then
   $$3 \le \deg_S(x) = |A(x) \cap S_{\mathrm{in}}| + \deg_E(x) \le |A(x)| + 2 \le 3.$$
   Equality forces $|A(x)| = 1$, its unique anchor $p \in A(x)$ belongs to $S_{\mathrm{in}}$, and $x$ is perpendicular to **both** other rays in $E$.

Let $k \in \{0, 1, 2, 3\}$ be the number of weak rays in $E = \{u, v, w\}$. Every possible configuration falls into one of four exhaustive cases:

- **Case 0 ($k = 0$, all three anchored):** All three rays lie in $C$. By (2), every vertex of the induced graph on $E$ has degree $\ge 1$, so $E$ contains a spanning wedge (two edges sharing a vertex).
- **Case 1 ($k = 1$ with $v \not\perp w$, exterior path):** Let $u$ be weak and $v, w \in C$ anchored. By (3), $u \perp v$ and $u \perp w$. Since $v \not\perp w$, $u$ is uniquely determined projectively as $u = [v \times w]$.
- **Case 2 ($k \in \{1, 2\}$ with $E$ an orthogonal triad, mixed anchoring):** For $k = 1$ with $v \perp w$, or for $k = 2$ (where (3) applied to both weak rays forces all three pairwise orthogonalities), $E = \{u, v, w\}$ is a mutually orthogonal triad containing at least one anchored ray $v \in C$ and at least one weak ray $u$ with unique anchor $p \in P$. Since $v \in C$ and $p \in P$ are distinct, $u \perp v$ and $u \perp p$ uniquely determine $u = [v \times p]$, and $w \perp u, v$ uniquely determines $w = [v \times u]$. Moreover $v \not\perp p$ (otherwise $p \perp u, v \implies w = p \in P$) and $|A(w)| \ge 1$ (since $\deg_S(w) \ge 3$).
- **Case 3 ($k = 3$, all three weak):** By (3) applied to all three rays, $E = \{u, v, w\}$ is a mutually orthogonal triad with unique anchors $A(u) = \{p\}$, $A(v) = \{q\}$, $A(w) = \{r\}$ satisfying $p, q, r \in S_{\mathrm{in}} \subseteq P$. The anchors $p, q, r$ are:
  - *distinct*: if $p = q$, then $p \perp u, v \implies p = [u \times v] = w \notin P$, impossible;
  - *pairwise non-orthogonal*: if $p \perp q$, then $u, q$ are distinct rays in $p^\perp$ (as $u \notin P$, $q \in P$), and $v \perp u, q$ forces $v = p \in P$, impossible.

### 2.2. Symmetry Group $G$ and Covering-Certificate Soundness

Let $G \cong O_h / \{\pm I\}$ be the 24 projective signed coordinate permutations of $\mathbb{R}^3$. Every $g \in G$ is verified to be an orthogonal $3 \times 3$ matrix ($g^T g = I_3$) acting bijectively on $P$. Consequently the induced action on rays preserves orthogonality, exterior membership, anchor sets $A(g(x)) = g(A(x))$, orthogonality graphs (pairs and complete triples), and KS colorability. Hence excluding one representative per $G$-orbit excludes every configuration in that orbit.

For a host $H = P \cup E$ (size 52), a **cut** $(D, I)$ consists of an omitted alphabet subset $D \subseteq P$ and a subset $I \subseteq H \setminus D$ of rays assigned color $1$ such that (a) no orthogonal pair of $H \setminus D$ is contained in $I$, and (b) every complete orthogonal triple of $H \setminus D$ intersects $I$ in exactly one ray. Because a valid KS coloring of $H \setminus D$ restricts to every subset $S \subseteq H \setminus D$, any uncolorable subset $S = S_{\mathrm{in}} \cup E$ must satisfy $S_{\mathrm{in}} \cap D \neq \varnothing$. Thus if no subset of $P$ of size $\le 27$ intersects all validated cuts $D$, no uncolorable subset of $H$ of size $\le 30$ containing $E$ exists.

### 2.3. Exhaustion of Cases 0, 1, 2, and 3

- **Case 0 (all 3 anchored):** Enumerating all wedges in $C$ yields 1,332 triples, of which 48 satisfy degree $\ge 3$ and complete-triple participation for all three outsiders in $P \cup E$. These 48 triples form **2 $G$-orbits** (each of size 24), certified by the original pilot certificates `host-1.json` (455 cuts, 206 hitting states) and `host-2.json` (451 cuts, 207 hitting states), both re-verified from scratch.

- **Case 1 (exterior path, 1 weak):** Enumerating all $\binom{300}{2} = 44{,}850$ unordered pairs $\{v,w\} \subset C$ gives 468 perpendicular pairs (handled by triads) and **44,382 non-perpendicular pairs**. Setting $u = [v \times w]$ in exact integer arithmetic eliminates every pair soundly:
  - $5{,}310$ have $u \in P$ (not exterior);
  - $29{,}064$ have $|A(u)| = 0$ ($\deg_{P \cup E}(u) = 2 < 3$);
  - $1{,}332$ have $|A(u)| \ge 2$ ($u \in C$ anchored, already covered by Case 0);
  - the remaining $8{,}676$ have $|A(u)| = 1$, and **every one** fails complete-triple participation in $P \cup \{u,v,w\}$ for at least one of $u, v, w$.
  Thus **0 exterior paths survive**.

- **Case 2 (mixed-anchoring orthogonal triad):** Enumerating all $300 \times 49 = 14{,}700$ pairs $(v, p) \in C \times P$ and forming $u = [v \times p]$, $w = [v \times u]$ in exact integer arithmetic rejects $696$ with $v \perp p$ ($w = p \in P$), $3{,}468$ with $u \in P$, $96$ with $w \in P$, $2{,}136$ with $|A(u)| \ge 2$, and $7{,}848$ with $|A(w)| = 0$. The remaining $456$ ordered hits deduplicate cleanly (each generated exactly twice) to **228 distinct unordered triples**, partitioning into **10 $G$-orbits**: 3 orbits with 1 weak outsider (orbit sizes $24, 24, 12$; 60 triples) and 7 orbits with 2 weak outsiders (orbit sizes $24$ each; 168 triples). Certificates `certificates/case2-host-01.json` through `case2-host-10.json` (457–473 cuts each, 202–250 hitting subproblems each) exclude all 10 orbits at alphabet budget 27, even without forcing the weak anchors.

- **Case 3 (all-weak orthogonal triad — exact coloring shortcut):** Let $E = \{u, v, w\}$ be an orthogonal triad with unique anchors $A(u)=\{p\}, A(v)=\{q\}, A(w)=\{r\}$ in $P$. We prove the exact incidence and extension equivalence:
  - *Induced pairs involving $E$:* $\{u,v\}, \{v,w\}, \{w,u\}$ plus $\{u,p\}, \{v,q\}, \{w,r\}$ only (by definition of $A(u), A(v), A(w)$).
  - *Induced complete triples involving $E$:* $\{u,v,w\}$ only. Indeed, a triple $\{u, v, x\}$ with $x \in P$ would force $x \perp u, v \implies x = w \notin P$; a triple $\{u, x, y\}$ with $x, y \in P$ would place two distinct rays in $A(u)$, contradicting $|A(u)| = 1$.
  - *Extension equivalence:* For any subset $S_{\mathrm{in}} \subseteq P$ containing $\{p,q,r\}$, a valid KS coloring $c$ of $S_{\mathrm{in}}$ extends to $S_{\mathrm{in}} \cup \{u,v,w\}$ **if and only if** $(c(p), c(q), c(r)) \neq (1,1,1)$.
    - ($\Leftarrow$) If $c(p) = 0$, assign $(c(u), c(v), c(w)) = (1,0,0)$; if $c(q) = 0$, assign $(0,1,0)$; if $c(r) = 0$, assign $(0,0,1)$. In every branch the sole outsider colored $1$ has its unique anchor colored $0$, so all crossing pairs and the triad $\{u,v,w\}$ are satisfied.
    - ($\Rightarrow$) If $c(p) = c(q) = c(r) = 1$, the pairs $\{u,p\}, \{v,q\}, \{w,r\}$ force $c(u) = c(v) = c(w) = 0$, violating the triad $\{u,v,w\}$.
  - *Cut implication:* Let $(D, I)$ be any validated KS coloring of $P \setminus D$ (using the 138 edges and 26 triads of $P$) such that $D \cap \{p,q,r\} = \varnothing$ and $\{p,q,r\} \not\subseteq I$. If $S_{\mathrm{in}} \subseteq P \setminus D$ with $\{p,q,r\} \subseteq S_{\mathrm{in}}$, restricting $c_I$ to $S_{\mathrm{in}}$ gives a coloring with $(c(p),c(q),c(r)) \neq (1,1,1)$, which extends to $S_{\mathrm{in}} \cup E$. Hence every uncolorable $S_{\mathrm{in}} \cup E$ containing $\{p,q,r\}$ must intersect $D$ inside $S_{\mathrm{in}} \setminus \{p,q,r\}$, which has cardinality at most $27 - 3 = 24$.

  Among all $\binom{49}{3} = 18{,}424$ unordered triples in $P$, exactly **12,596** are pairwise non-orthogonal, forming **596 $G$-orbits**. The single shared library `certificates/case3-alphabet-cuts.json` supplies **816 explicit validated KS colorings** of $P \setminus D$ (covering 477 distinct cuts $D \subseteq P$, obtained by $G$-orbit closure of the $P$-restrictions of Soga's 129 cuts in `pair-30.json`). For every single one of the **596** anchor orbit representatives, filtering to cuts $D$ disjoint from $\{p,q,r\}$ admitting at least one validated coloring with $\{p,q,r\} \not\subseteq I$ leaves **zero** hitting sets of size $\le 24$ (322–474 applicable cuts per orbit; 209 max hitting states; 40,067 total states across all 596 orbits). This excludes the entire Boolean superset of Case 3 without requiring geometric realizability.

- **Case 3 Exact $\mathbb{Q}(\sqrt{d})$ Algebraic Verification (Companion Check):** Solving $(q \cdot r)\|u\|^2 - (q \cdot u)(r \cdot u) = 0$ with $p \cdot u = 0$ in exact $\mathbb{Z}[\sqrt{d}]$ / $\mathbb{Q}(\sqrt{d})$ arithmetic (including points at infinity when $A = 0$ and double roots counted once) independently confirms:
  - **Algebraic Test 1:** $p=(1,0,0), q=(1,-1,0), r=(1,2,1)$ yields $s^2 + sh - h^2 = 0$ in $u=(0,s,h)$, producing both genuine all-weak triads over $\mathbb{Q}(\sqrt{5})$ with exact projective match to $u=(0,1,t)$, $v=(t,t,-1)$, $w=(-t-2, t+1, -t)$ for $t = (1 \pm \sqrt{5})/2$ and unique anchors $(p,q,r)$.
  - **Algebraic Test 2:** $p=(1,0,0), q=(1,1,1), r=(1,-1,1)$ yields $2s^2 = 0$, producing the single double root $[s:h]=[0:1]$ ($u=(0,0,1) \in P$), which is found once and discarded.
  - **Complete geometric census of Case 3:** Across all 596 anchor orbits (verified invariant across all 6 anchor orderings per orbit), exactly **205** anchor orbits are geometrically realizable as genuine all-weak orthogonal triads, generating **7,832** distinct fixed-frame all-weak triads in **335** $G$-orbits (320 orbits of size 24, 8 of size 12, 7 of size 8; on the 596 anchor representatives: 33 rational triads and 344 quadratic-irrational triads across 50 distinct square-free $d > 1$).

Together, Cases 0, 1, 2, and 3 exhaust all vertex-critical real KS configurations of size $\le 30$ with exactly three outsiders relative to $P$. $\square$

---

## 3. Verification Ledger

### 3.1. Case Coverage Summary

| Case | Description | Raw Enumeration | Survivors / Orbits | Certificate(s) Checked | Budget | Hitting States | Unresolved |
|---|---|---:|---:|---|---:|---:|---:|
| Predecessor | $0, 1, 2$ outsiders ($|S| \le 30$) | 0 one-ext; 24 two-ext pairs | 1 two-ext orbit | `soga-pc322/pair-30.json` (129 cuts) | $\le 30$ on 51 | 16,236 | **0** |
| **Case 0** | 3 anchored outsiders | 1,332 wedges $\to$ 48 eligible | 2 orbits (24 + 24) | `host-1.json` (455), `host-2.json` (451) | $\le 27$ on $P$ | 206, 207 | **0** |
| **Case 1** | Exterior path ($v \not\perp w$, $u$ weak) | 44,850 pairs in $C$ (44,382 non-perp) | **0** paths | Exact integer exhaustion (no host needed) | — | — | **0** |
| **Case 2** | Mixed-anchoring triad ($1$ or $2$ weak) | 14,700 $(v,p)$ $\to$ 456 hits $\to$ 228 triples | **10** orbits (3 one-weak, 7 two-weak) | `certificates/case2-host-01..10.json` (457–473 cuts) | $\le 27$ on $P$ | 202–250 each | **0** |
| **Case 3** | All-weak triad (Boolean shortcut) | 18,424 triples $\to$ 12,596 non-orth | **596** anchor orbits (205 geom. realizable; 335 triad orbits; 7,832 fixed-frame triads) | `certificates/case3-alphabet-cuts.json` (816 colorings / 477 cuts) | $\le 24$ on $P \setminus \{p,q,r\}$ | max 209 (total 40,067) | **0** |

### 3.2. Case 0 and Case 2 Symmetry Representatives

| Class | Certificate File | Orbit | Weak | $|A|$ | Edges | Triads | Cuts | States | Representative Exterior Rays |
|---|---|---:|---:|---|---:|---:|---:|---:|---|
| Case 0-1 | `host-1.json` (original pilot) | 24 | 0 | `(3, 3, 2)` | 148 | 28 | 455 | 206 | `(1,-4,-2), (2,-1,3), (5,-2,-4)` |
| Case 0-2 | `host-2.json` (original pilot) | 24 | 0 | `(3, 3, 2)` | 148 | 28 | 451 | 207 | `(1,-4,-2), (2,-1,3), (5,4,-2)` |
| Case 2-01 | `case2-host-01.json` | 24 | 1 | `(1, 3, 2)` | 147 | 27 | 457 | 209 | `(0,1,-3), (2,-3,-1), (5,3,1)` |
| Case 2-02 | `case2-host-02.json` | 24 | 1 | `(1, 2, 2)` | 146 | 27 | 473 | 210 | `(0,1,-3), (4,-3,-1), (5,6,2)` |
| Case 2-03 | `case2-host-03.json` | 12 | 1 | `(1, 2, 2)` | 146 | 27 | 473 | 210 | `(0,3,-4), (5,-4,-3), (5,4,3)` |
| Case 2-04 | `case2-host-04.json` | 24 | 2 | `(1, 2, 1)` | 145 | 28 | 467 | 202 | `(1,-12,-5), (1,-2,5), (7,1,-1)` |
| Case 2-05 | `case2-host-05.json` | 24 | 2 | `(1, 1, 2)` | 145 | 27 | 472 | 206 | `(1,-11,-2), (5,-1,8), (5,1,-3)` |
| Case 2-06 | `case2-host-06.json` | 24 | 2 | `(1, 2, 1)` | 145 | 27 | 465 | 215 | `(1,-10,-5), (5,-1,3), (5,4,-7)` |
| Case 2-07 | `case2-host-07.json` | 24 | 2 | `(1, 2, 1)` | 145 | 28 | 469 | 206 | `(1,-7,-2), (1,-1,4), (5,1,-1)` |
| Case 2-08 | `case2-host-08.json` | 24 | 2 | `(1, 1, 2)` | 145 | 28 | 469 | 206 | `(1,-5,-5), (5,-8,9), (5,2,-1)` |
| Case 2-09 | `case2-host-09.json` | 24 | 2 | `(1, 1, 3)` | 146 | 27 | 468 | 206 | `(1,-4,-4), (4,-5,6), (4,2,-1)` |
| Case 2-10 | `case2-host-10.json` | 24 | 2 | `(3, 1, 1)` | 146 | 27 | 463 | 250 | `(1,-4,-2), (2,-2,5), (8,3,-2)` |

### 3.3. Independent verification

The independent Python implementation in `audit/indep_check.py` enumerates the 276 possible triples with at least one anchored outsider using a common search. It checks 128,292 transported colorings against the directly reconstructed pairs and triples of all 276 hosts. For three weak outsiders it checks all 12,596 pairwise nonorthogonal anchor triples individually. A separate include/exclude search rules out the required hitting sets in each case.

An additional replay in `audit/pc322_recheck_sat.py` uses MiniCard. One Boolean variable per selectable ray records membership in a proposed hitting set. Each cut contributes a positive clause, and one cardinality constraint enforces the size budget. The predecessor instance at budget 30, the 12 host representatives at budget 27 and the 596 anchor representatives at free budget 24 all returned UNSAT.

As a control, the independent Python search found hitting sets at alphabet budget 30 for mixed hosts 01 and 10. Such a hitting set meets each omitted-ray set. Establishing a KS witness at that size would also require proving uncolorability of the selected rays.

### 3.4. Reproduction

From the directory containing this proof and `verify_all.py`, run the complete offline check with Python 3.9 or later and the standard library.

```sh
python3 -IB verify_all.py
```

For the independent all-host and all-anchor replay, use Python 3.10 or later.

```sh
python3 -IB audit/indep_check.py
```

To regenerate the ten mixed-host certificates and the shared alphabet certificate, run the generator in a fresh copy. It reads the bundled predecessor seed and writes to `certificates/`.

```sh
python3 -IB search/generate_certificates.py
```

The optional MiniCard check uses `python-sat==1.9.dev25`.

```sh
python3 -IB audit/pc322_recheck_sat.py .
```

The submission contains the full outputs of the main and independent replays on CPython 3.13.11 (macOS arm64) and the MiniCard replay on CPython 3.12.16. The main replay took about 3 seconds and the all-host and all-anchor replay took about one minute.

### 3.5. Certificate SHA-256 Checksums

| File | Bytes | SHA-256 |
|---|---:|---|
| `pc322-three-outsider-agent-kit/soga-pc322/pair-30.json` | 9,783 | `58db600eefbfc213c536412b8ba3fa2c289a5c431afc9df22bf931fbe69c8e70` |
| `pc322-three-outsider-agent-kit/kochen-specker-three-outsiders/host-1.json` | 25,958 | `d6f130ab5eeb3f75f20fa6f9ddd9482af6339b0b3d2435e04f026fbbaee67778` |
| `pc322-three-outsider-agent-kit/kochen-specker-three-outsiders/host-2.json` | 25,851 | `27d0b8c83b95b6c8a3810bd4f74504375586da75970c58efb99b2400769a92e0` |
| `certificates/case2-host-01.json` | 25,944 | `0697464767e79ad2798013358750b0e8999b9015db648e99d755a9c71ab07607` |
| `certificates/case2-host-02.json` | 26,896 | `6bbb216809c038fb897a8f2e2167f721fe2af98ba1e3e831ff28bb11e8caab04` |
| `certificates/case2-host-03.json` | 26,890 | `c66500524fc1f4ba43e543608ce38ab42494dacad504b38a05ef7a27206a5dbf` |
| `certificates/case2-host-04.json` | 26,600 | `286e271b458c7ceac5d3596ff743fd631be469efbb7ac6614d4176db29ea0e72` |
| `certificates/case2-host-05.json` | 26,847 | `1810f6ff8fb49e6bad34afcb96d073457282aa66c52bb86835b93b8223c8611d` |
| `certificates/case2-host-06.json` | 26,474 | `cdb8d85a012d7dd1689dc24faca3ce9aac3c1da7297f0939833b5d049046a48f` |
| `certificates/case2-host-07.json` | 26,698 | `710dcb548ad09f70e88d616fc92dc63ff88cf1c810d1f81b2067f59b410818ef` |
| `certificates/case2-host-08.json` | 26,712 | `43504b8bac7f8646ee87ad9c3477563a3bb2bf242c6ad669a89c026c1bbbc1ae` |
| `certificates/case2-host-09.json` | 26,627 | `04c6bc0c6b4873d87be03b1b924905c58d371033c12253a49e11d7606f40da79` |
| `certificates/case2-host-10.json` | 26,378 | `165d72b0f32efa9608e2ba3f61c0cbe19ef5bf7fd0d704395934a377043bfe9b` |
| `certificates/case3-alphabet-cuts.json` | 43,646 | `a44997bd551a547ad8932cec15b194ac1447cde963da0a0c04475a16f4e633b8` |
