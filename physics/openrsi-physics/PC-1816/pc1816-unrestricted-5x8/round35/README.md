# Round 35 — Perpendicular type 3 at spectrum $(5,6,10)/21$

**The full fixed-spectrum case is closed.** Suppose two of Alice's qutrit bases contain $u$, two contain $v$, and $u\perp v$. If her reduced state has eigenvalues $(5,6,10)/21$, every perfect quantum strategy with these four bases admits a perfect classical strategy. This rules out a $5\times8$ pseudo-telepathy game in this profile.

The theorem allows **every marginal eigenbasis**, all complex companion bases, an arbitrary finite fifth Alice POVM, pure or mixed shared states and any finite family of finite Bob POVMs. The top eigenray can have unequal weights on $u$ and $v$. No repeated ray needs to be a marginal eigenvector.

## How the equal-weight restriction disappears

Let $w$ complete the orthogonal frame and write
$$
 G=21\rho_A=5I+5aa^*+bb^*,\qquad
 s=1-|a_w|^2,\qquad Z=|b_w|^2,\qquad k=10-G_{ww}=5s-Z .
$$
Here $a,b$ are arbitrary orthonormal eigenvectors for 10 and 6. Since $0\le Z\le s$, we have $4s\le k\le5s$.

[Round 34](../round34/README.md) used $|a_u|^2=|a_v|^2$. To see what changes, put $q=(|a_u|^2-|a_v|^2)/2$, $d=(G_{uu}-G_{vv})/2$, $h=|G_{uw}|$ and $g=|G_{vw}|$. The [spectral identities](identities/PROOF.md) give
$$
 h^2-g^2=40q-2kd,\qquad h^2+g^2=k(5-k)-4Z .
$$
At small and intermediate $k$, using $h,g,d$ directly lets us bound both companion planes even when one coupling vanishes. The middle range uses a disk bound for $(G^2)_{uw}$ around $31h/2$ and its counterpart for $v$. At larger $k$ we choose the orientation using both $q$ and $d$ and retain their effect on the diagonal and coupling together.

## Exhaustive cover

| Closed range | Proof and exact verifier | Scope of the check |
|---|---|---|
| $0\le k\le1/4$ | [Low range](low/PROOF.md) · [Verifier](low/verify.py) | 110 cells, including $a=w$ and zero couplings |
| $1/4\le k\le3/5$ | [Middle range](main/PROOF.md) · [Verifier](main/verify.py) | 216 cells, with the projected plane chosen separately in each cell |
| $s\le1/4,\ 3/5\le k\le5/4$ | [Projected proof](qubit/PROOF.md) · [Verifier](qubit/verify.py) | 69 cells, allowing both signs of the top-weight difference |
| $1/4\le s\le1$ | [Round 32 trace proof](../round32/structure/PROOF.md) · [Verifier](../round32/structure/verify.py) | Five intervals of $C=1-s$, with every middle eigenray allowed |

The last row covers $s\ge1/4$. For $s\le1/4$ we have $0\le k\le5/4$, so the first three rows leave no gap. All four proofs include coincident companion axes and the endpoints of their ranges. None uses a numerical sampling assumption about the eigenbasis.

## Why eight Bob settings fail

If there were no perfect classical strategy, every Alice word would have to be excluded at some Bob setting. The [word determinant test](../round33/schur/PROOF.md#the-same-fifth-outcome) then constrains every ray $f$ in a rank-one refinement of Alice's fifth measurement. In some cells a single plane already contradicts these conditions. In the other cells we combine both planes on the **same** $f$. After orienting the frame, this yields inequalities of the form
$$
 300|f_v|^2\ \ge\ \tau |(Gf)_w|^2-\kappa |(Gf)_u|^2 .
$$
Their pointwise maximum with the single-plane bounds can be used before summing over the fifth measurement. A strict affine bound on the whole projected sphere contradicts completeness. The proof never needs to count Bob's settings.

The reference run used 110 low and 112 middle cells with coupled inequalities. The [rational support checker](supports.py) proved 4,662 such inequalities by positive principal minors, and the [joint trace tests](low/traces.py) contributed 28,429 additional rows. The other 104 middle cells and all 69 upper cells used a single projected plane. The three new covers together checked 21,399,882 final pairs of closed companion-axis patches, in addition to the local checks and the Round 32 replay.

## Reproduction

From the project directory run

```sh
bash round35/verify_all.sh
```

The [driver](verify_all.sh) checks the [file digests](SHA256SUMS), runs an independent [polynomial identity verifier](identities/verify.py), checks all three new covers and replays the required part of Round 32. Its only dependencies outside this folder in the project are the Round 32 structure verifier and its integer direction table.

Use Python 3.9 or later with the standard library and a C++17 compiler supporting signed 128-bit integers. Set `JOBS=1` for serial replay or select the executables with `CXX` and `PYTHON`. The [sphere checker](cover.cpp) uses floating point to propose directions and affine bounds. Every accepted form and every patch inclusion uses integer or rational comparisons with outward rounding. Counts can change with the proposed directions. An uncovered patch fails the replay.

## Scope

The result removes the entire marginal eigenbasis search at this spectrum for perpendicular type 3. Other spectra in this profile, the general nonperpendicular case and the unrestricted $5\times8$ problem remain open. A natural next target is a certified interval of spectra around $(5,6,10)/21$, retaining the same coupling coordinates and tracking the determinant as the eigenvalues vary.
