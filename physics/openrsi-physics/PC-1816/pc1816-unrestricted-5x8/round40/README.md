# Round 40 — Perpendicular type 3 at $(19,21,37)/77$

**The requested spectrum is excluded for every marginal eigenbasis and all complex companion bases.** The same conclusion holds for the entire closed trace-one neighbourhood
$$
 \boxed{\max_i|\lambda_i-c_i/77|\le 1/554,\qquad c=(19,21,37),}
$$
where $\lambda_1\le\lambda_2\le\lambda_3$ are the eigenvalues of Alice's marginal $\rho_A$. The full region extends to $\lambda_1=\lambda_2$.

Alice has four projective qutrit bases, two through $u$ and two through $v$, with $u\perp v$. The fifth Alice measurement can be any finite POVM. For pure or mixed shared states in the stated region and **any finite family of finite Bob POVMs**, a perfect quantum strategy implies a perfect classical strategy. This excludes $5\times8$ pseudo-telepathy in this profile. The complete perpendicular case and unrestricted $5\times8$ remain open.

## Full region

For a positive marginal define
$$
 G=\left(\frac{300}{\det\rho_A}\right)^{1/3}\rho_A,\qquad
 L\le M\le H\ \text{the eigenvalues of }G.
$$
The proof covers the whole strip
$$
 \boxed{10.047\le H\le10.147,\qquad 0\le M-L\le0.646.}
$$
For example $(27,27,50)/104$ lies in the strip, outside the smaller three-interval box below. The [membership test](region.py) cubes the inequalities and compares rationals. It accepts positive proportional weights in any order.

![The purple exclusion extends to equal lower eigenvalues. The blue box contains the dashed trace-one neighbourhood. The inset compares Rounds 37, 39 and 40.](region.svg)

### A direct trace-one criterion

A convenient sufficient condition that requires no rescaling is
$$
 0.479\le\lambda_3\le0.482,\qquad \lambda_2-\lambda_1\le0.030.
$$
Indeed with $z=\lambda_3$ and $\delta=\lambda_2-\lambda_1$ one has
$$
 H^3=\frac{1200z^2}{(1-z)^2-\delta^2},\qquad M-L=\delta H/z .
$$
The first expression increases in both variables. The two extreme corners correspond to the triples $(521,521,958)/2000$ and $(244,274,482)/1000$. The [exact test](region.py) verifies the height bounds at both, and $0.030\cdot10.147/0.479<0.646$ bounds the gap throughout.

### Trace-one radius

The smaller determinant-normalized box
$$
 5.135\le L\le5.235,\qquad
 5.681\le M\le5.781,\qquad
 10.047\le H\le10.147
$$
lies in the full region because $5.781-5.135=0.646$. The normalized cube for coordinate $i$ is $300\lambda_i^2/(\lambda_j\lambda_k)$. Transferring mass from either other coordinate to $i$ increases this expression. On the edges with $\lambda_i$ at either extreme, $\lambda_j+\lambda_k$ is fixed, and the other two intervals are disjoint. Thus their product is monotone on that edge. It suffices to check the six vertices given by adding the permutations of $(-1/554,0,1/554)$ to the center.

The [rational verifier](region.py) checks all six and tests both sides of the full region's boundaries. The shift $(1/553,0,-1/553)$ takes $H$ below $10.047$. This limits containment in the proved region. It gives no evidence of a winning strategy there.

## How the exclusion works

Let $w$ be the common perpendicular and put $t=H-G_{ww}$. A useful reduction is to retain $H$ and the lower eigenvalue difference $\eta=M-L$ explicitly, since $L+M=\sqrt{1200/H+\eta^2}$. This avoids dividing by the lower gap or fixing the orientation of the lower eigenspace.

* **For $0\le t\le3/4$**, the [main proof](main/PROOF.md) bounds $t$ by the variance at $w$. It subdivides the magnitudes of the two couplings to $w$ and half the difference of the repeated-ray diagonals. Of [284 cells](main/cells.txt), 132 use one plane. The other 152 constrain the **same fifth outcome** in both planes before summing over the measurement. All relative complex phases remain allowed.
* **For $t\ge3/4$**, the [upper proof](upper/PROOF.md) works throughout the broader region $H\le10.2$, $\eta\le1.1$. It retains the repeated coordinate $i$ maximizing $|G_{iw}|^2+2.7G_{ii}$ and uses that choice to bound both its population and second moment. An additional cover reduces the threshold to $t\ge0.65$ when $10.04\le H\le10.15$ and $\eta\le0.67$.

### A separate bound at every spectrum

In this paragraph rescale to $G_{ww}=1$ and write $x=G_{uu}\ge G_{vv}=y$, $h=|G_{uw}|$, $g=|G_{vw}|$. The [66-box proof](point/PROOF.md) gives the necessary condition
$$
                         8x+20h<7 .
$$
It applies to both repeated rays at a tie. For the [Round 39 example](../round39/README.md#a-remaining-interior-test), $x=y=3/5$ and $h=g=4/35$, so the left side is $248/35>7$. The inequality also excludes the closed maximum-coordinate radius $3/980$ in these four entries, allowing arbitrary $G_{uv}$ compatible with positivity. This separate argument does not enter the spectral proof.

## Replay

From the project directory run

```sh
JOBS=18 bash round40/verify_all.sh
python3 -B round40/region.py 19 21 37
python3 -B round40/region.py 521 521 958
python3 -B round40/region.py 244 274 482
```

The [combined verifier](verify_all.sh) checked [16 digests](SHA256SUMS), the exact spectral conversion, the [Round 38 inputs](../round38/plane/PROOF.md) and all three new covers. It passed in 165 seconds with 18 workers. It uses Python 3.9 or newer and a C++17 compiler with signed 128-bit integers. Set `PYTHON`, `CXX` and `JOBS` to select the tools and worker count.

| New cover | Cells | Terminal axis pairs | Using projected fifth outcomes |
|---|---:|---:|---:|
| [Lower range](main/verify.py) | 284 | 41,322,309 | 33,820,747 |
| [Upper ranges](upper/verify.py) | 780 | 5,415,417 | 2,394,889 |
| [Linear bound](point/verify.py) | 66 | 8,508,075 | 4,136,494 |

The lower verifier also checked 16,226,412 local leaves, 21,859 joint trace rows and 3,191 axial inequalities. The sphere searches may use floating point to propose witnesses. Acceptance requires rational bounds and exact integer comparisons. Counts and timing may vary with the compiler. The [plot](plot.py) is illustrative and outside the verification path.

## Next test

A natural next goal is to fill the interval between the normalized top eigenvalues of Rounds 39 and 40 for $0\le M-L\le0.646$. The new upper theorem already handles $t\ge3/4$ throughout that interval.

For a concrete lower-range test, take $G_{ww}=1$, $x=y=3/5$, $h=g=2/23$ and $G_{uv}=0$. The antisymmetric eigenvalue is $69/115$ and the symmetric block has eigenvalues $65/115,119/115$. The trace-one spectrum is $(65,69,119)/253$. In determinant-300 units $H\approx9.821$ and $t\approx0.330$. This marginal passes the new linear inequality and lies outside the three full spectral regions of Rounds 37, 39 and 40. It is a test for further exclusions, with no claim of a winning strategy.
