# A wider large-tilt exclusion using one companion plane

Consider perpendicular type 3. Alice has two projective qutrit bases through each of two orthogonal rays $u,v$, with common perpendicular $w$. Allow arbitrary complex companion bases, a fifth finite Alice POVM, and any finite number of finite Bob POVMs. The shared state can be pure or mixed. For positive definite Alice marginal $\rho$, put
$$
G=(300/\det\rho)^{1/3}\rho,\qquad L\le M\le H\ \text{its eigenvalues},\qquad
\eta=M-L,\qquad t=H-G_{ww}.
$$
A perfect quantum strategy implies a perfect classical strategy throughout the union of the two regions below. All decimal endpoints are exact.

| Region | $H$ | $\eta$ | $t$ |
|---|---|---|---|
| Broad | $\le 10.2$ | $\le 1.1$ | $\ge 0.75$ |
| Narrow | $[10.04,10.15]$ | $\le 0.67$ | $\ge 0.65$ |

Both include $M=L$. The only previous exclusion used is [Round 38, plane, stage 0](../../round38/plane/PROOF.md#the-three-covers). This proof applies the estimates of [Round 39, upper](../../round39/upper/PROOF.md) to a new cover. It is independent of the other Round 40 covers.

## Reduction to three variables

Assume a perfect quantum strategy without a perfect classical strategy. Set $x=G_{uu}$, $y=G_{vv}$, $W=H-t$, and rephase to make $h=G_{uw}$ and $g=G_{vw}$ nonnegative. Put $\nu=h^2+g^2$ and $A=L+M=\sqrt{1200/H+\eta^2}$. By stage 0, $x,y<3W/4$, so $x+y=A+t$ gives
$$
5t<3H-2A\le 3H-2\sqrt{1200/H}.
$$
The right side increases with $H$. Evaluating it at $8.9$ and $10.2$ shows that the broad region needs only $H>8.9$ and both regions need only $t<1.8$. Since $L=(A-\eta)/2$ decreases with both $H$ and $\eta$, the spread $H-L$ is below $5.4$. The variance of $G$ in $w$ is $\nu\le(H-L)^2/4$, whence $0\le h<2.7$.

Exchange $u,v$ if necessary so that $h^2+\kappa x\ge g^2+\kappa y$ with $\kappa=2.7$. This gives
$$
d=x-(A+t)/2\ge (\nu-2h^2)/(2\kappa).
$$
The [verifier](verify.py) uses closed cells in $H,t,h$. The broad grid uses the spectral cuts in HIGH and the tilt cuts $0.75,0.85,1,1.2,1.4,1.6,1.8$. The narrow grid splits $H$ at $10.1$ and tests $0.65\le t\le0.75$, since the broad result covers larger $t$. Both use coupling cuts from $0$ to $2.7$ in steps of $0.1$.

## Bounds and projected test

For each cell use the [three-variable estimates](../../round39/upper/PROOF.md#a-three-variable-cover) with $e$ equal to the applicable gap cap. Using subscripts $-,+$ for lower and upper endpoints, first reduce $t_+$ to at most $(3H_+-2A_-)/5$. The code checks
$$
t_+<R=H_--M_+,\qquad 2t_+<S=H_+-L_-,\qquad A_-+t_->2\kappa
$$
whenever the tilt interval survives. Thus $W>M$. The variance and interlacing bounds used are
$$
t(H-M-t)\le \nu\le t(H-L-t),\qquad
L+\frac{h^2}{H-L-t}\le x\le
\min\left(M+\frac{h^2}{H-M-t},H-\frac{h^2}{t}\right).
$$
Combining the first upper bound on $x$ with the choice of plane raises the lower endpoint of $h^2$ to at least
$$
\frac{\nu_-+\kappa(A_-+t_--2M_+)}{2(1+\kappa/(R-t_+))}.
$$

For the [second moments](../../round39/upper/PROOF.md#second-moments-without-an-imbalance-grid) use
$$
(G^2)_{uu}=\frac{300}{H}+\frac{\eta^2}2+Ht-\frac{t^2}2+h^2-\nu+(A+t)d.
$$
Substituting the lower bound on $d$ makes the coefficient of $\nu$ positive and that of $h^2$ negative. This explains the lower bound using $\nu_-$ and $(h^2)_+$ together. The disk for $(G^2)_{uw}$ uses $B=R/(R-t_+)$ and $g^2\le\nu_+-(h^2)_-$. Its real interval is intersected with the direct bound from $(x+W)h+G_{uv}g$. Only strictly reversed intervals justify discarding a cell.

The driver encloses square roots by integer square roots at scale $10^6$ and rounds rational endpoints outward at the same scale. It sends each surviving cell to the unchanged [Round 39 checker](../../round39/cover.cpp) with all six optional inputs zero. The [axis and projected outcome tests](../../round39/upper/PROOF.md#closed-axis-and-outcome-tests) and [integer checks](../../round37/main/PROOF.md#exact-replay) apply as before. Each axis pair is excluded either by the summed determinant test or by the projected test on the full sphere of fifth outcomes. Floating point proposes certificates. The checker verifies all inequalities by integer arithmetic.

## Replay

From the project directory, run the [Round 38 population verifier](../../round38/plane/verify.py) and then `python3 -B round40/upper/verify.py`. The latter defaults to five workers, adjustable with `JOBS`. Counts can vary with the proposed directions.

| Cover | Surviving cells | Axis patch pairs | Using projected test | Greatest total axis depth |
|---|---:|---:|---:|---:|
| Broad | 758 | 4,654,491 | 2,004,153 | 17 |
| Narrow supplement | 22 | 760,926 | 390,736 | 16 |
| Total | 780 | 5,415,417 | 2,394,889 | 17 |
