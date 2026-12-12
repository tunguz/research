# Round 39 — Perpendicular type 3 at $(12,13,21)/46$

**The requested spectrum is excluded for every marginal eigenbasis and all complex companion bases.** The exclusion includes the closed trace-one neighbourhood
$$
 \boxed{\max_{1\le i\le3}|\lambda_i-c_i/46|\le 1/568,\qquad c=(12,13,21),}
$$
where $\lambda_1\le\lambda_2\le\lambda_3$ are the eigenvalues of Alice's marginal.

The first four Alice measurements are projective qutrit bases. Two contain $u$ and two contain $v$, with $u\perp v$. The fifth Alice measurement can be any finite POVM. For pure or mixed shared states in the stated spectral region and **any finite family of finite Bob POVMs**, a perfect quantum strategy implies a perfect classical strategy. This includes eight Bob settings. The general perpendicular case and unrestricted $5\times8$ remain open.

## Full spectral region

For positive $\rho_A$ set $G=(300/\det\rho_A)^{1/3}\rho_A$ and denote its ordered eigenvalues by $L,M,H$. The [main proof](main/PROOF.md) covers all of
$$
 5.36\le L\le 5.46,\qquad
 5.81\le M\le 5.91,\qquad
 9.42\le H\le 9.52 .
$$
The half-width $1/20$ here is measured from the rational triple $(5.41,5.86,9.47)$. The actual center after determinant normalization is $(12,13,21)(300/3276)^{1/3}$. The two triples differ slightly.

![The full Round 39 region in blue contains the trace-one radius in teal. The inset locates it relative to Round 37.](region.svg)

### Trace-one radius

For distinct indices $i,j,k$ the cube of the normalized eigenvalue is $300\lambda_i^2/(\lambda_j\lambda_k)$. Transferring mass from either other coordinate to $i$ increases it. Its extrema on the trace-one hexagon therefore occur at the upper or lower bound on $\lambda_i$. On each such edge $\lambda_j+\lambda_k$ is fixed and the two coordinate intervals are disjoint, so their product is monotone. Thus the extrema occur among the six permutations of shifts $(-1/568,0,1/568)$ added to the center.

The [rational checker](region.py) verifies all six vertices. With shifts $(1/567,0,-1/567)$ the normalized top eigenvalue falls below $9.42$. That point is outside the box. This comparison concerns containment only and says nothing about the existence of a game there.

## How the proof closes

Let $w$ complete the repeated rays to a frame and put $t=H-G_{ww}$. The [Round 38 population bound](../round38/plane/PROOF.md#the-three-covers) implies $0\le t<61/50$. On this interval the variance at $w$ bounds $t$ in terms of $|G_{uw}|^2+|G_{vw}|^2$. This leaves just the two coupling magnitudes and half the absolute difference of the repeated-ray diagonals to subdivide. The relative complex phase is unrestricted.

The [148 closed boxes](main/cells.txt) cover 364 elementary products, with the other 208 proved empty by [interval bounds](main/chart.py). One companion plane suffices in 90 boxes. The remaining 58 require both planes to constrain the **same fifth outcome**. Equatorial directions give affine inequalities on the projected fifth ray. Combining these with the two-plane bounds yields a contradiction with POVM completeness. The [proof](main/PROOF.md#testing-the-companion-bases-and-fifth-measurement) includes the zero-projection case.

## Two additional exclusions

* **At any spectrum**, rescale to $G_{ww}=1$ and label the larger repeated-ray diagonal $x=G_{uu}\ge G_{vv}=y$. If $x\ge16/25$ then a survivor must have $|G_{uw}|<9/100$. In a tie the implication applies both ways. The [18-box proof](point/PROOF.md) excludes the [Round 38 example](../round38/README.md#what-remains-open) with $x=y=13/20$ and $|G_{uw}|=|G_{vw}|=1/10$, as well as a closed radius $1/100$ in these four entries. The coherence $G_{uv}$ can be arbitrary subject to positivity.
* **At larger $t$**, return to determinant 300. The [557-cell proof](upper/PROOF.md) excludes $H\le101/10$, $M-L\le11/10$ and $t\ge3/4$ jointly, including $L=M$. It selects the repeated ray $i$ maximizing $|G_{iw}|^2+(27/10)G_{ii}$ and uses only its companion plane. This covers spectra beyond the main box with a condition on the eigenbasis.

Neither additional exclusion is needed to deduce the full spectral result.

## Replay

From the project directory run

```sh
JOBS=12 bash round39/verify_all.sh
python3 -B round39/region.py 12 13 21
```

The [combined verifier](verify_all.sh) checks [15 file digests](SHA256SUMS), the spectral conversion, the Round 38 inputs, the [population](point/verify.py) and [upper](upper/verify.py) exclusions, and the [main cover](main/verify.py). It uses Python 3.9 or newer and a C++17 compiler supporting signed 128-bit integers. Set `PYTHON`, `CXX` or `JOBS` as appropriate. The spectrum test accepts three positive proportional weights, including fractions, in any order.

The combined replay passed in 90 seconds with 12 workers. The main run verified 2,828,424 local leaves, 4,696 joint trace rows and 1,217 axial inequalities. Of 16,289,772 terminal axis pairs, 13,499,096 used the projected fifth sphere. The [sphere checker](cover.cpp) uses floating point to propose witnesses and integers to certify them. Counts and timing can vary by compiler. The [illustration](plot.py) is outside the proof path.

## A remaining interior test

One next spectrum is $(19,21,37)/77$. In units $G_{ww}=1$, set $x=y=3/5$, $G_{uv}=0$ and $G_{uw}=G_{vw}=4/35$. The antisymmetric eigenvalue is $21/35$ and the symmetric block has eigenvalues $19/35,37/35$. The spectrum passes the [Round 38 spectral bounds](../round38/README.md) and lies outside the two full neighbourhoods. The larger diagonal is below $16/25$ and, at determinant 300, $t=2(300/(19\cdot21\cdot37))^{1/3}<3/4$. Thus the new additional exclusions also leave this marginal undecided. It supplies a test for the method, with no claim of a winning strategy.
