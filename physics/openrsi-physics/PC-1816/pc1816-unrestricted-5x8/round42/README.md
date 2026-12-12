# Round 42 — Connecting the perpendicular type 3 exclusions

**The gap between Rounds 37 and 41 is closed for every marginal eigenbasis and all complex companion bases.** The new result covers the requested interval $9.95\le H\le10.05$ and extends the same lower-gap bound down to $H=9.42$.

Let $\rho_A$ be Alice's positive definite trace-one marginal. Define $L\le M\le H$ to be the eigenvalues of
$$
 G=(300/\det\rho_A)^{1/3}\rho_A .
$$
The new exclusion is the closed region
$$
 \boxed{9.42\le H\le10.05,\qquad 0\le M-L\le1.1.}
$$
Alice has two projective qutrit bases through each of two perpendicular rays $u,v$. Her fifth measurement may be any finite POVM. For pure or mixed shared states in this region and any finite family of finite Bob POVMs, **a perfect quantum strategy implies a perfect classical strategy**. In particular, eight Bob settings cannot give pseudo-telepathy in this profile. Other perpendicular type 3 spectra and unrestricted $5\times8$ remain open.

![The teal extension joins the blue Round 41 region to the pink Round 37 box. The yellow hexagon is the certified neighbourhood of the test spectrum.](region.svg)

## What the connection covers

| Normalized height | Certified lower gap $M-L$ | Proof |
|---|---|---|
| $[9.42,10.05]$ | $[0,1.1]$ | [New lower range](main/PROOF.md) and [upper range](upper/PROOF.md) |
| $[10.047,10.147]$ | $[0,0.646]$ | [Round 40](../round40/README.md) |

The first row contains the entire [Round 37 box](../round37/README.md), since $9.95\le H\le10.05$ and $M-L\le6.05-4.95=1.1$ there. The rows overlap in height on $[10.047,10.05]$. Their union includes all of [Round 41](../round41/README.md). The chart colors the portion above the old gap cap in teal. The new proof also covers the smaller gaps, including $L=M$, at every height in the first row.

## The test spectrum and its neighbourhood

At $p=(20,23,39)/82$,
$$
 H^3=\frac{22815}{23},\qquad (M-L)^3=\frac{135}{299}.
$$
Thus $H\approx9.973116$ and $M-L\approx0.767163$, strictly between the old gap cap $0.646$ and the minimum $0.9$ allowed by the Round 37 box. The [exact membership test](region.py) proves inclusion of the entire trace-one neighbourhood
$$
 \boxed{\max_i|\lambda_i-p_i|\le1/361}
$$
for ordered eigenvalues $\lambda_1\le\lambda_2\le\lambda_3$ of $\rho_A$.

For a trace-one triple $(l,m,h)$, cubing the normalized bounds gives $300h^2/(lm)$ and $300(m-l)^3/(lmh)$. The maximum-norm ball in the trace plane is a hexagon with vertices obtained by adding all permutations of $(-r,0,r)$ to $p$. The coordinate intervals stay positive and strictly ordered even at $r=1/360$.

* Moving weight from $l$ or $m$ to $h$ increases the height cube. On either extreme edge for $h$, the sum $l+m$ is fixed and the product $lm$ increases with $l$. Both height extrema are therefore at vertices.
* The gap cube increases under a transfer from $l$ to $m$. At minimal $l$, moving weight from $h$ to $m$ increases both $(m-l)^3/m$ and $1/h$. At maximal $m$, moving weight from $l$ to $h$ decreases $lh$ while increasing $m-l$. The maximum occurs at the shift $(-r,r,0)$.

All six vertices pass in the new strip alone at $r=1/361$. The maximum height is approximately $10.049994859$, close enough to the endpoint to warrant exact comparison. At $1/360$ the shift $(-r,0,r)$ gives $H>10.05$ and $M-L>0.646$, outside the union. This limits containment in the certified region. It says nothing about whether a winning strategy exists there.

### Direct trace-one tests

Either of these conditions suffices, with no rescaling.

| Largest eigenvalue $\lambda_3$ | Difference $\lambda_2-\lambda_1$ |
|---|---|
| $[0.455,0.4778]$ | $[0,0.0522]$ |
| $[0.455,0.4822]$ | $[0,0.0307]$ |

Indeed, putting $z=\lambda_3$ and $\delta=\lambda_2-\lambda_1$ gives
$$
 H^3=\frac{1200z^2}{(1-z)^2-\delta^2},\qquad
 (M-L)^3=\frac{1200\delta^3}{z((1-z)^2-\delta^2)}.
$$
Both quantities are nondecreasing in $z,\delta$ here, since $(1-z)(1-3z)-\delta^2<0$ is the derivative of the second denominator in $z$. The verifier checks opposite corners against the new and previous strips respectively.

## Why all eigenbases are covered

Write $w$ for the common perpendicular of $u,v$ and $t=H-G_{ww}$. Measuring $t$ on the actual marginal allows the smaller eigenvalues to vary freely subject to the gap bound. No alignment of $w$ or either repeated ray with an eigenvector is required.

* **For $0\le t\le0.60$**, the [main proof](main/PROOF.md) uses two closed bands meeting at $t=1/4$. It bounds the variance at $w$ and the two companion-plane compressions. The [1,151 cells](main/cells.txt) cover height, both coupling magnitudes and half the difference of the repeated populations. Of these, 326 use one plane and 825 combine constraints on the same fifth outcome. In 621 cells the checker also tries tighter bounds conditional on both retained axes accepting the same local form.
* **For $0.58\le t\le0.75$**, the [one-plane proof](upper/PROOF.md) uses a repeated coordinate maximizing $|G_{iw}|^2+2.3G_{ii}$. The gap enters both the variance and the second moment. Bounding these contributions together on 100 spectral subrectangles gives two uniform lower bounds for each outer cell before testing the axes.
* **For $t\ge0.75$**, the [Round 40 broad theorem](../round40/upper/PROOF.md) already applies up to $H=10.2$ and $M-L=1.1$.

## A stronger coherence bound at every spectrum

For this separate result only, rescale to $G_{ww}=1$. Write $x=G_{uu}$, $y=G_{vv}$, $h=|G_{uw}|$, $g=|G_{vw}|$ and $c=G_{uv}$ after rephasing the two couplings to be nonnegative. The [16-box proof](point/PROOF.md) gives a necessary condition for a perfect quantum strategy without a perfect classical strategy,
$$
 0.558\le x,y\le0.61,\quad 0.058\le h,g\le0.10
 \qquad\Longrightarrow\qquad |c|>11/200 .
$$
This widens the [Round 41 domain](../round41/point/PROOF.md) and strengthens the coherence threshold from $0.05$ to $0.055$. It excludes the closed maximum-coordinate radius $1/50$ in $(x,y,h,g,\Re c,\Im c)$ around the test marginal
$$
 \rho_A=\frac{1}{82}
 \begin{pmatrix}22&-1&3\\-1&22&3\\3&3&38\end{pmatrix}.
$$
This matrix has spectrum $(20,23,39)/82$. The radius here measures changes to its entries after rescaling. The spectral theorem above covers **all orientations** at the test spectrum and throughout the $1/361$ spectral neighbourhood.

## Exact replay

From the project directory run

```sh
JOBS=26 bash round42/verify_all.sh
```

The [combined verifier](verify_all.sh) checks [24 file digests](SHA256SUMS), exact spectral conversion and the full marginal partition. It replays the Round 38 population bounds, both required Round 40 covers and all three new covers. It uses Python 3.9 or newer and a C++17 compiler with signed 128-bit integers. The worker count and executables can be selected with `JOBS`, `PYTHON` and `CXX`. The [plot](plot.py) is illustrative and outside the proof.

| New proof | Cells | Terminal axis pairs | Using projected fifth outcomes |
|---|---:|---:|---:|
| [Main](main/verify.py) | 1,151 | 110,081,811 | 89,178,817 |
| [Upper](upper/verify.py) | 209 | 8,479,200 | 4,505,517 |
| [Coherence](point/verify.py) | 16 | 6,765,009 | 6,197,218 |

The combined replay passed in 5 minutes 22 seconds with 26 workers. The main proof also checked 76,822,764 local leaves, 71,432 joint trace tests, 17,303 common axial inequalities and 156,491 conditional ones. All 1,151 main cells reproduced both terminal counts from the search.

Floating point proposes directions and witnesses, so the counts can depend on the compiler. Acceptance uses rational bounds and integer comparisons on closed patches. Quick checks that omit the sphere replays are

```sh
bash round42/verify_all.sh --checksums
python3 -B round42/main/verify.py --partition
python3 -B round42/region.py --check
python3 -B round42/region.py 20 23 39
```

## Next test

The remaining corner of the bounding rectangle is $10.05<H\le10.147$ and $0.646<M-L\le1.1$. The [Round 40 broad result](../round40/upper/PROOF.md) already covers $t\ge3/4$ there. A concrete lower-range test is
$$
 \rho_A=\frac1{137}\begin{pmatrix}36&-2&4\\-2&36&4\\4&4&65\end{pmatrix}.
$$
The antisymmetric eigenvalue before dividing by 137 is 38 and the symmetric block has eigenvalues 33 and 66. Thus $(33,38,66)/137$ has $H\approx10.13843$, $M-L\approx0.76806$ and $t\approx0.15361$. Its repeated populations $36/65$ after setting $G_{ww}=1$ fall just below the new coherence domain. This is a candidate for another exclusion. No winning game is known there.
