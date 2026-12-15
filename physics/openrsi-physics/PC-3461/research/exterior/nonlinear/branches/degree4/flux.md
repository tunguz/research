# A degree-four volume comparison with both rotations free

There is a finite-amplitude obstruction that uses only lapse and spatial geometry on a short exterior slab, together with the prescribed inner mean curvature. The key is to combine the fourth moment with the mean so the angular weight is nonnegative. Both angular shifts then enter through a sum of squares with a favorable sign.

The comparison excludes every smooth match in the two explicit regions of observables below. The [six known roots](../hunt.md) fall in these regions in floating-point tests. **No bound putting every possible exterior into these regions is known.** The proof does not use any asymptotic vanishing of the transverse shift.

## Slab and data

Use $\operatorname{Ric}(g)=-4g$ and a stationary, biaxial, circular exterior as in the [boundary problem](../../method.md). Suppose the timelike joining surface admits a regular outward spacelike Gaussian normal collar $0\le s\le L$ without focal points, with the principal orbits timelike and the angular metric positive definite. Take $s$ to be proper distance and transport the given angular label $\mu\in[-1,1]$ along the normals. The normals stay orthogonal to the Killing fields by geodesic conservation of the Killing momenta. In this chart
$$
 g=ds^2+h_s,\qquad
 h_s=-N^2dt^2+a\,d\mu^2+
 Q_{ij}(d\phi^i+\Omega^i dt)(d\phi^j+\Omega^j dt),
 \quad \gamma=a\,d\mu^2+Q_{ij}d\phi^i d\phi^j .
$$
Here $\gamma$ is spatial and $Q$ is the positive two-rotation block. The shifts $\Omega$ include both $W$ and $V$ of the solver, with no restriction on their size, direction or derivatives. Define
$$
 U(s,\mu)=\frac{N\sqrt{\det\gamma}(s,\mu)}{N\sqrt{\det\gamma}(0,\mu)},\qquad
 \widehat R=R(\gamma)-2\frac{\Delta_\gamma N}{N},\qquad
 K(s,\mu)=\partial_s\log U .
$$
$K$ is the Lorentzian trace of the second fundamental form with the increasing-radius normal. The volume ratio is unchanged under constant clock rescaling. These observables refer to a specific joining surface and identification of its angular labels.

Let $K_-$ be the corresponding trace of the inner data with the same normal orientation. For $H=K(0,\mu)-K_-(\mu)$ write
$$
 \langle F\rangle=\frac12\int_{-1}^1 F(\mu)\,d\mu,\qquad
 \bar H=\langle H\rangle,\qquad
 c_4=9\langle P_4 H\rangle .
$$
Smooth joining requires $\bar H=c_4=0$. The [original scalar closure](../../method.md#4-two-extra-matching-conditions) only sets the average **timelike component** jump to zero. The additional numerical experiment below directly sets $\bar H=0$.

## Comparison theorem

For $-1\le\alpha\le7/3$ put
$$
 w=1+\alpha P_4,\quad m(s)=\langle wU\rangle,\quad
 A=\langle w K_-\rangle,\quad
 \mathcal R(s)=\frac{\langle wU\widehat R\rangle}{m(s)} .
$$
Since $-3/7\le P_4\le1$, $w\ge0$ and $\langle w\rangle=1$. Use
$$
 C(s)=\cosh(\sqrt{14}\,s),\qquad
 S(s)=\sinh(\sqrt{14}\,s)/\sqrt{14}.
$$
If $\mathcal R(s)\ge-2$ throughout the slab, then
$$
 \boxed{\bar H+\frac{\alpha}{9}c_4
 \ \le\ B=\frac{m(L)-C(L)}{S(L)}-A .} \tag{1}
$$
In particular a smooth match requires $m(L)\ge C(L)+S(L)A$. This uses neither the normal derivatives of the proposed outer metric at the join nor a rotation estimate as inputs.

**Proof.** Let $B_{ab}=\frac12\partial_s(h_s)_{ab}$. The Gauss equation and the normal Ricci equation give
$$
 R(h_s)=-12+K^2-B_{ab}B^{ab},\qquad
 \partial_s K=4-B_{ab}B^{ab}.
$$
No positivity assumption on the indefinite contraction is needed. Subtracting gives
$$
 U''=(16+R(h_s))U . \tag{2}
$$
The intrinsic scalar of a timelike wall is
$$
 R(h_s)=\widehat R+\mathcal E,\qquad
 \mathcal E=\frac{Q_{ij}\,\partial_\mu\Omega^i\partial_\mu\Omega^j}{2aN^2}\ge0 . \tag{3}
$$
For a direct check use proper meridian length $\ell$ and the three-dimensional Killing block $G$ on the wall. Write $J=G^{-1}\partial_\ell G$ and $\sigma=\log\sqrt{-\det G}$. The [intrinsic Gauss calculation](../audit.md#independent-geometric-checks) gives $R=-2\sigma''-(\sigma')^2-\operatorname{tr}(J^2)/4$ with primes now in $\ell$. The determinant is independent of $\Omega$. At a point a rigid time-frame rotation sets $\Omega=0$ while preserving $\partial_\ell\Omega$. Relative to the zero-shift expression the cross entries change $\operatorname{tr}(J^2)$ by $-2Q_{ij}\partial_\ell\Omega^i\partial_\ell\Omega^j/N^2$. The zero-shift scalar is $\widehat R$ by the same formula. Thus (3) holds even in an ergoregion. Expressions at the axes are interpreted by regular limits.

Multiplying (2) by $w$, averaging and using (3) yields the exact identity
$$
 m''-14m=m(\mathcal R+2)+\langle wU\mathcal E\rangle,\quad
 m(0)=1,\quad m'(0)=A+\bar H+\frac\alpha9 c_4 .
$$
Integrating twice with kernel $S$ gives
$$
 B=\bar H+\frac\alpha9 c_4+
 \int_0^L\frac{S(L-s)}{S(L)}
 \left[m(s)(\mathcal R(s)+2)+\langle wU\mathcal E\rangle(s)\right]ds . \tag{4}
$$
Both terms in the integral are nonnegative under the stated hypothesis. This proves (1). The same proof works with any positive reference $k^2$ in place of $14$ and curvature floor $k^2-16$ in place of $-2$.

**Without a curvature floor**, (4) still implies
$$
 \bar H+\frac{\alpha}{9}c_4
 \le B+\int_0^L\frac{S(L-s)}{S(L)}m(s)\,[-2-\mathcal R(s)]_+\,ds . \tag{5}
$$
Thus a smooth match with a negative $B$ must make up the whole deficit through sufficiently low spatial and lapse curvature. A large angular shift gradient increases the required deficit. The equations still couple the spatial geometry and lapse to the shifts, so changing the rotations can change both $m$ and $\mathcal R$.

## Two explicit excluded regions

Take $L=1/10$ in AdS units and $\mathcal R\ge-2$. Each row is a sufficient condition on any candidate with the indicated observables. The last column assumes $\bar H=0$.

| Motivating horizon | $\alpha$ | Lower bound on $A$ | Upper bound on $m(L)$ | Consequence | Consequence at zero mean |
|---|---:|---:|---:|---:|---:|
| $-6$ | $-1$ | 3.84 | 1.462 | $\bar H-c_4/9<-0.018$ | $c_4>0.162$ |
| $+4$ | $7/3$ | 3.83 | 1.457 | $\bar H+7c_4/27<-0.056$ | $c_4<-0.216$ |

All the decimals in this table are exact. For each row with right-hand side $-\delta$, replace $C(1/10)$ and $S(1/10)$ by the sums through $j=3$ with terms $(14/100)^j/(2j)!$ and $(14/100)^j/[10(2j+1)!]$, respectively. The lower sums still give $C+S(A-\delta)>m(L)$, checked with rationals in [flux.py](flux.py). This verifies the implications, without certifying that a given numerical metric satisfies the hypotheses.


**A necessary alternative without an assumed curvature floor.** Keep the same bounds on $A$ and $m(L)$ in each row. Any smooth match must then have
$$
 \inf_{0\le s\le1/10}\mathcal R(s)<
 \begin{cases}
 -9/4 &(\alpha=-1),\\
 -3 &(\alpha=7/3).
 \end{cases}
$$
Indeed use $k^2=55/4$ and $13$ in the two rows, respectively. If the indicated lower curvature floor held, the same positive sums, with $14$ replaced by $k^2$, would force $m(L)>1.462402$ and $m(L)>1.457059$, respectively. Thus a candidate in the observed volume range must develop a measurable drop in this angular average. The bounds on the inner data and the endpoint volume ratio are still hypotheses.

## Numerical application

For each of the two cuts we took the three [stored Newton roots](../hunt_roots.npz) and solved the outer equations afresh at $32\times8$, $44\times10$ and $52\times12$ with reference power three. We used two choices of scalar matching condition.

* [Original closure](flux.csv) retains the average timelike component and Komar conditions. These roots have small nonzero $\bar H$, so the relevant test is the combined moment in (1).
* [Zero-mean closure](flux.mean.csv) retains the Komar condition and solves for $\bar H=0$ directly. Each of the three seeds per horizon is first corrected on the coarse grid and then refined. Their labels follow the original seeds. This tests the fourth moment alone. The two closures need not have the same roots.

On the original closure, the calculated inner $A$ was 3.848865 for $-6$ and 3.835264 for $+4$. With the floor $-2$ these require $m(L)\ge1.464751$ and $1.463359$ respectively for a match, rounded to six decimals. The measured values at $52\times12$ are

| $\tau$ | Root | $m(1/10)$ | Smallest sampled $\mathcal R$ | $B$ | $\bar H+\alpha c_4/9$ |
|---:|---:|---:|---:|---:|---:|
| −6 | 0 | 1.461430 | −1.49598 | −0.032447 | −0.064730 |
| −6 | 1 | 1.461389 | −1.49854 | −0.032849 | −0.065061 |
| −6 | 2 | 1.461630 | −1.49140 | −0.030489 | −0.062896 |
| +4 | 0 | 1.456117 | −1.73368 | −0.070753 | −0.091410 |
| +4 | 1 | 1.456065 | −1.73658 | −0.071260 | −0.091843 |
| +4 | 2 | 1.456310 | −1.72921 | −0.068866 | −0.089648 |


The zero-mean solves give $|\bar H|<1.41\times10^{-10}$ at $52\times12$. Their largest sampled outer Einstein residual is below $8.60\times10^{-5}$ and the induced metric mismatch is below $6.31\times10^{-12}$ in the [solver diagnostics](../../method.md#5-numerics-and-checks).

| $\tau$ | Seed | $m(1/10)$ | Smallest sampled $\mathcal R$ | $B$ | Direct $c_4$ |
|---:|---:|---:|---:|---:|---:|
| −6 | 0 | 1.460974 | −1.49595 | −0.036903 | +0.622653 |
| −6 | 1 | 1.460865 | −1.49851 | −0.037970 | +0.631611 |
| −6 | 2 | 1.461071 | −1.49143 | −0.035949 | +0.615163 |
| +4 | 0 | 1.455957 | −1.73367 | −0.072320 | −0.358624 |
| +4 | 1 | 1.455866 | −1.73656 | −0.073212 | −0.361779 |
| +4 | 2 | 1.456061 | −1.72922 | −0.071306 | −0.355192 |

The inequality gives a conservative estimate of the fourth moment even without using the measured direct trace. For example at zero mean with $\alpha=-1$ it gives $c_4\ge -9B$. The positive shift contribution to (4) never exceeds $1.37\times10^{-5}$ across the finest grid of both tables. Its size is not needed for the sign argument.

## Reproduction and checks

From this directory with the [solver dependencies](../../README.md#reproduce) and assertions enabled, run

~~~sh
python3 -B flux.py --exact
python3 -B flux.py
python3 -B flux.py --mean
~~~

The first command checks only the rational inequalities. The others regenerate the original and zero-mean tables separately. Single-threaded BLAS is recommended for the refinements. The script follows unit normals in the two-dimensional orbit metric with fourth-order Runge–Kutta. It differentiates the angular map in the original labels at Gauss–Legendre nodes and pulls back the metric along that map to obtain $U$ and the intrinsic curvatures. It compares (3) with the direct Killing-block scalar. There are 40 angular nodes and 16 equal steps across the slab. On the finest grid it repeats the calculation with 32 nodes and 12 steps. The changes in $m(L)$, the sampled minimum $\mathcal R$, $B$ and $c_4$ were below $2\times10^{-5}$, also when comparing the two finest exterior grids.

For a numerical metric let $E=\operatorname{Ric}+4g$. The right side of (2) acquires $U(E_{ss}-\operatorname{tr}_g E)$. The script computes this contribution independently from the [physical equations](../../gram.md), integrates the signed terms of (4) by Simpson quadrature and checks the unaveraged identity against a direct trace. Across both $52\times12$ series the extra weighted integral was below $4.4\times10^{-8}$ in magnitude. The maximum pointwise discrepancy after including the defect was below $5.6\times10^{-7}$. A homogeneous Kerr control with $\alpha=-1$ at both depths gives $B>0$ and $|c_4|<10^{-8}$.

The numerical checks do not enclose a continuum solution or certify a regular collar. In particular the sampled minimum of $\mathcal R$ is not a proven interval bound. A true exterior could have a different volume growth, lower weighted curvature, another identification of the inner data or no normal collar of this width. No implication from round infinity alone to these bounds has been established.
