# A quantitative start for either sign

[Checker](window_core.py) · [Record](window_core.json) ·
[Tests](../../../tests/test_reduced_window_core.py) ·
[Next returns](window_exterior.md)

Use the [section family](section_proof.md) on the initial generator, with
\(W_0=f+pZ\), \(W_i=(-1)^iw(iT,\cdot)\), \(t_i=\eta p\mu^i\).
For either sign of \(p\), assume
\[
 n\ge44,\qquad .000003303125\le u=|t_{n-1}|\le.0003624.
\]
Then the solution exists on the core through \(j=n-21\) and satisfies
\[
 \max_{0\le i\le j}\|W_i-f\|_{q_w}<3\,10^{-43},\qquad
 E_j=\frac{\|W_j-f-t_j V-t_j^2Q_2\|_{q_w}}{t_j^2}<5\,10^{10}.
\]
Here \(q_w,V,Q_2\) are the polygon, physical growing direction and
quadratic template of the [family proof](family_proof.md). The later
propagation uses the relaxed bounds \(10^{-20},1.3\,10^{11}\).
The quantitative proof below uses the inner contour estimate of the
[spectral proof](continuum_spectral.md), in addition to the growing line.
The qualitative small-trajectory theorem remains independent of the count.
No invariant manifold estimate enters this argument.

## 1. A forced resolvent at the true phase

Use the notation of §§1–4 of [the spectral proof](continuum_spectral.md),
with the actual source, period \(L=2\pi\), decay weight \(.045\),
\(|z|=.9\) and boundary condition \(U(L)=-zU(0)/q_\lambda\) at
the **binary** phase. Add an arbitrary bulk force \(a\in L^2([0,L],H)\).
In the low and high equations replace the residual input \(g\) by
\(g+a\), leaving the definition of \(g\) unchanged. In particular,
the finite observation bound gives
\(\|g\|\le\sum\epsilon_i\|\Pi_i p\|\) as before.
The periodic weight calculation in (5) gives
\(\|g\|\le.75\|g+a\|\), using all 1,024 high-input cells.
Consequently \(X=\|g+a\|\le4\|a\|\). These are bulk norms in time.

The high energy inequality there gives
\[
 \|h\|\le33 X,\qquad \|PNh\|\le4 X,\qquad
 \|\sqrt\nu\,\tau_h\|\le2 X .
\]
Indeed the dissipation is at least \(.045+.1683/2-.09624\),
the weight ratio is below 1.04 and the high-input norm below .12.
The sums over bands of the two finite control gains are below
4,800 and 63. Adding the high and low outputs yields
\(\|U\|\le (33+4800\cdot5+63\cdot2)X<10^5\|a\|\)
for nonzero input. For the full energy identity use
\(\|N\|\le222\), including the anchored embedding factor
\(\sqrt{3/2}\), and \(q_\lambda<.896247\). Then
\[
 .008\|U(0)\|^2\le 2\left(222\|U\|^2+\|U\|\|a\|\right),
 \qquad \|U(0)\|\le250\cdot10^5\|a\|.
\]
The integrated trace result applies to these forced solutions.

Let \(\delta\in(0,2\,10^{-13})\) be the true phase offset. To bound
\(Y_+=(zI-A)^{-1}x\) put a jump \(x/z\) at \(\delta\) in an otherwise
homogeneous path with the same twisted endpoints. More explicitly,
propagate \(Y_+\) from \(\delta\) to \(L\), take
\(Y(0)=-q_\lambda Y(L)/z\), and propagate to \(\delta-\).
Periodicity gives \(Y(\delta-)=AY_+/z\), hence the indicated jump.
The inverse exists by the previously established separation. Subtract
the following lift, zero off \([\delta,\delta+h]\), with \(h=.002\),
\[
 \left(1-(t-\delta)/h\right)\mathcal E(t,\delta)x/z
\]
where \(\mathcal E\) is the weighted linear evolution. The continuous
path now has force \(\mathcal E(t,\delta)x/(zh)\) on that short
interval. Its bulk norm is at most
\(e^{222h}\|x\|/(.9\sqrt h)<40\|x\|\). This follows directly by
the mild identity and requires no derivative of \(x\).
Propagate the preceding initial estimate through \(\delta\), then
restore \(x/z\). The resulting resolvent norm is below \(2\,10^9\).
Thus for the inner projection \(P\) the contour integral gives
\(\|A^iP\|\le 2\,10^9(.9)^i\) for all \(i\ge0\).

Write \(D=\mathcal J W_1\), \(v=\mathcal J V\), \(\Lambda v=1\),
\(r=\rho^{-1}\in(2.87,2.88)\). The remaining two-dimensional gauge
projection \(G=I-v\Lambda-P\) has norm at most \(3800+2\,10^9\),
using the complement estimate at power zero. Its two lines have
eigenvalues \(1,r\). Therefore
\[
 A^iG=\frac{(rI-A)+r^i(A-I)}{r-1}G .
\]
The norm bound \(\|A\|\le2103\) gives
\[
 \|A^i(I-v\Lambda)\|\le 2.88^i
 \left[2\,10^9+\frac{(4206+3.88)(3800+2\,10^9)}{1.87}\right].
\]
Multiplication of the bracket by \(105\|D-v\|_H\) costs less
than .013. The factor 105 is the true-turn weighted embedding.

## 2. The linear discrepancy and the two ray comparisons

Put \(a=w_{*,s}(0,\cdot),\ v_b=f+y f'\). The exact section direction is
\(Z=W_1+(c_b-c_a)a-c_b(a+v_b)\). The
[section coefficients](section_proof.json) give
\(|c_b-c_a|<.015, |c_b|<.014, |\eta-1|<2.32\,10^{-15}\) with
\(\eta=\Lambda D\). The checker evaluates
\[
 a=(b-y)f'+(2b_y-1)f+2y n^3 G-3b_y n
\]
on 32,768 closed physical cells using the certified launch polynomial,
the value and slope errors \(2\,10^{-39},10^{-34}\), and the radial
averages of [the radius equation](operator_transfer.md).
Here \(G\) denotes the normalized physical lapse.
This gives \(\|a\|_{q_w}<132,\ \|a+v_b\|_{q_w}<77\).
Since \(D-\eta v=(I-v\Lambda)(D-v)\), §1 and the exact gauge laws give
\[
 z_i=\mathcal J^{-1}\mu^{-i}A^i(\mathcal J Z/\eta-v),\qquad
 \|z_i\|_{q_w}\le4\theta^i,\qquad \theta=.0288.
\]
We use \(100.15<\mu<100.16\) and \(1/41<q_w<.53\) throughout.

Separate this linear error before attempting any quadratic estimate.
Set \(t=t_i\) and
\[
 b_i=|t|^{-2}\|W_i-f-t(V+z_i)-t^2Q_2\|_{q_w}.
\]
Thus \(b_0=\|Q_2\|_{q_w}<.192\). Suppose \(b_i\le3\,10^{26}\)
and \(|t|\le4\,10^{-44}\). This implies \(\|W_i-f\|_{q_w}<8|t|\),
since \(\|V\|_{q_w}+|t|\|Q_2\|_{q_w}<3.09\).

Use the [fixed-label equations](jacobian_kernel.md) on a return
\(0\le\tau\le.516\), with state \((\log L,M)\). Write \(B\) for RT,
\(P\) for the exact return from \(f+tV+t^2Q_2\) and \(X\) for that from
\(W_i\). Denote by \(A_1,D_i\) the ray variations at \(B\) from initial
waves \(V,z_i\), respectively. All launch densities are one.
The signed domain and swept comparison checks of
[the two-sided reset](negative_family.md#2-reset-on-the-later-side-of-the-clock)
give on the entire return, in the maximum norm of the two fields,
\[
 \max(\|X-B\|,\|P-B\|)\le456|t|,\qquad \|D_i\|\le152\theta^i.
\]
Indeed the homogeneous gain is below 38. Both paths stay strictly inside
the \(10^{-4}\) domain by first contact. Continuation follows as in
[the family proof](family_proof.md#2-proof-of-the-moving-section-estimate).
These estimates concern equal ray times.

Let \(\mathcal R\) be the two constrained sources, keeping the linear
damping of \(M\) on the left. In the equation for \(X-P-tD_i\) the
coefficient is the average of \(D\mathcal R\) between \(P\) and \(X\).
The additional force is its difference from \(D\mathcal R(B)\)
applied to \(tD_i\). By the Hessian bound in §3 and the independent
[unit-source calculation](window_exterior.md#1-a-source-estimate-for-the-early-trajectory),
\[
 |X-P-tD_i|\le t^2\left[b_i A_h+
 198\cdot10^{16}\cdot456\cdot152\,\theta^i\right].                 \tag{1}
\]
Here \(A_h\) is the local homogeneous table from unit weighted initial
momentum. The average coefficient is dominated by the same signed
comparison matrices because the segment stays inside the common domain.
The two nonnegative responses add by linear superposition of upper
inequalities. The initial error has zero density component and
momentum bounded by \(t^2 b_i q_w\). Subtracting the pure solution
before applying a Hessian estimate places \(\theta^i\) on the entire
large additional forcing cost.

## 3. Constraints, Hessian and slope prices

The following estimates only need very coarse constants. All suprema
include the axis by continuous extension. Put \(c=L(0),\,R=\int_0^y L\),
\(U=M/L^2\), and use the ray notation
\[
 N=R^{-2}\int_0^y RLU,\quad g=\exp(2\int_0^y RLN^2),\quad
 J=2R^{-3}\int_0^y R^2 LgN^2,\quad d=RJ,\quad F=2RgN^3-3Nd.
\]
Here \(J\) is the constrained field of [the Jacobian calculation](jacobian_kernel.md),
distinct from the optical Jacobian \(J_o\).
Then \(\mathcal R=(-cd,cL^2F)\).

The checker uses nonnegative triples bounding the value, first derivative
and half the second derivative in the two state variables, in operator
norm. Convolution gives the product rule including mixed directions.
For \(L,R,c\) the relative triple is \(s=(1,1,1/2)\).
For \(R^{-k}\) it is \((1,k,k(k+2)/2)\). Use the independently
checked [field bounds](window_source.json) throughout the whole tube.
For \(U\) use \((30,.21^{-2},0)(1,2,2)\). For \(N\) integrate
\(s^2 U\) against \(RL/R(y)^2\), of mass \(1/2\), then include the
relative inverse square. Replace the constant by the cap 13. The
triple for \(\log g\) is bounded by \(1.01^2 s^2 N^2\) since
\(2\int_0^y RL=R(y)^2\). If its last two entries are \(b,d_2\),
use \(7(1,b,d_2+b^2/2)\) for \(g\). For \(J\) use
\((2/3)s^3(1,3,15/2)g N^2\), since \(\int_0^y R^2 L=R(y)^3/3\),
and replace the constant by 170. Applying the product rule to both
sources gives \(\|D^2\mathcal R\|<10^{16}\). The actual rounded
upper bound in the record is less than \(6.04\,10^{11}\).

We also need \(\|\partial_\tau D_i\|\le10^{22}\theta^i\).
First control \(z_i'\) in **physical** coordinates. On the RT return
\(E=R(1)\le1,\ L>.21\), and the corresponding physical variables
are \(x=R/E,\ w=EM/L^2,\ S=\tau-\log E\). A change of log density of
size \(e\) gives \(|\delta x|\le 2x(1-x)e,\ |\delta S|\le e\) by
subtracting the two normalized means on either side of \(y\).
Converting \(D_i\) to a linear variation \(u\) at fixed \(x,S\)
therefore gives
\[
 \|u\|_\infty\le(23+3\cdot13+445/2+168)152\theta^i<10^5\theta^i
\]
by the [all-phase bounds](family_proof.md#4-matched-radius-throughout-the-earlier-history).
In particular this uses no bound on \(z_i'\).

Write \(D_s=\partial_s+(x-b)\partial_x\) and
\(R_p=2xn^3G-3b_x n\) in physical variables. By the
[linear equation](operator_transfer.md#2-the-linear-equation-and-the-one-boundary-trace),
\[
 D_s u_x=(3b_x-2)u_x+2b_{xx}u+
 \partial_x\{(\delta b)w_x+2(\delta b_x)w+\delta R_p\}.
\]
The terms after \((3b_x-2)u_x\) cost at most \(10^7\|u\|_\infty\).
For a unit variation use \(|\delta n|\le1/2\) and
\(|\delta\log G|\le8\) by differentiating the normalized lapse.
Use \(b_x/x=2A_2(n^2G)\), \(b_{xx}=2n^2G-2b_x/x\) and
\[
 (R_p)_x=2n^3G+6n^2G(w-2n)+4x^2 n^5G
             -3b_{xx}n-3(b_x/x)(w-2n).
\]
The checker prices this formula and its first variation directly.
The same identities give \(\|a'\|\le10^6\), hence
\(\|z_0'\|_\infty<10^7\) using the
[matched slope](family_proof.md#1-initial-direction-and-the-small-trajectory)
and the trial coefficient sum. In particular \(\|V'\|_\infty<30\).

The homogeneous growth for \(u_x\) over the period equals
\(e^T(\phi')^3\), where \(\phi\) is the backward foot, because
\(\phi'=\exp\int(b_x-1)\,ds\) along a ray.
In optical coordinates \(\phi'(Y(\xi))=\rho J_o(\rho\xi)/J_o(\xi)\).
Thus the derivative seminorm
\(d_i=\sup_\xi J_o(\xi)^3|z_i'(Y(\xi))|\) satisfies
\[
 \mu d_{i+1}\le q_0\rho d_i+
  36\cdot130\cdot2\cdot10^7\cdot10^5\theta^i .
\]
Here \(J_o<3.28,\ T<1.723\), and growth from any intermediate time is
at most \(e^{2.8 T}<130\) since \(b_x\le1.6\).
Induction yields \(d_i\le10^{18}\theta^i\). Since \(J_o>.35\),
\(\|z_i'\|_\infty\le3\,10^{19}\theta^i\).

Finally return to the ray system. Denote its two linear variations
by \(\zeta=\delta\log L,\ m=\delta M\) and put \(D_\tau=\partial_\tau+
(y-1)\partial_y\). The exact differentiated identities are
\[
 \begin{split}
 d_y&=2L(gN^2-J),\\
 F_y&=L(U-2N)(6gN^2-3J)+NL(2gN^2+4R^2gN^4-6(gN^2-J)),\\
 (D_\tau+1)\zeta_y&=-\delta(c d_y),\\
 (D_\tau+2)m_y&=\delta(cL^2 F_y)+2(\log L)_y\delta(cL^2F)
                      +2cL^2F\zeta_y .
 \end{split}
\]
The axis singularity cancels using \(RN_y=L(U-2N)\).
The RT bound \(|(\log L)_y|<1200\) follows by integrating
\(d\log L/dS=-b_x\), using \(S<2,\ x_y=L/E<8\),
\( |b_{xx}|\le 2\cdot4^2\cdot2+2\cdot5.19\), and the backward
affine label slope at most one. The bounds on \(S,E\) follow from
the checked terminal RT density as in the family proof.
Integrate first the \(\zeta_y\) row from zero, then the \(m_y\) row
from \(z_i'\). Their time intervals have length less than one.
The first entries after the constants in the preceding triples pay
for each variation with factor \(152\theta^i\).
The equation for \(D_i\) itself now gives the claimed bound on
\(\partial_\tau D_i\), including the term \((1-y)\partial_y D_i\).

## 4. Freezing the output at the RT crossing

Use the actual crossing \(\tau_X\) of \(S=T\) and the RT crossing
\(\tau_*\). On \([.513135,.513146]\) the RT slope exceeds 3.30 and
\(\tau_*\) has more than \(10^{-12}\) clearance at either end.
Since \(|S_X-S_B|\le456|t|\), continuity brackets the crossing there,
uniqueness follows from the positive clock speed, and
\(\lambda=(\tau_X-\tau_*)/t\) has \(|\lambda|<140\).
All terminal occurrences of \(B,A_1\) with a star are at \(\tau_*\).

The checker reconstructs the degree-four density and momentum series
from the five exact ray packets and uses the authenticated dual
value and slope enclosures. It repeats the one-sided radial
second-difference argument with error .001 and evaluates the differentiated
equations of [the family proof](family_proof.md#2-proof-of-the-moving-section-estimate)
on this entire time interval. The resulting absolute bounds are

| State in log density and momentum | First component | Second component |
|---|---:|---:|
| \(B_\tau\) | 5 | 24 |
| \(B_{\tau\tau}\) | 60 | 250 |
| \((A_1)_\tau\) | 100 | 100 |

For the pure trajectory the certified [two-sided forcing](negative_family.md#2-reset-on-the-later-side-of-the-clock)
bounds its discrepancy from the corrected proposal by \(.000208t^2\)
in log density and momentum. In \(L,M\) the proposal is exactly
the base plus the true first variation times \(t\), plus \(t^2H\).
The recorded high polynomials give \(|H_L|,|H_M|<20\) and the
linear density coefficient has size below two. With \(L_B>.20\)
and the log segment above .19, the extra quadratic log term costs at most
\(20/.20+3^2/(2\cdot.19^2)\). Thus in log variables
\(\|P-B-t A_1\|\le300t^2\) on this terminal interval.
Together with (1), Taylor's formula gives
\[
 X(\tau_X)=B_*+t\left(A_{1,*}+D_{i,*}+\lambda B_{\tau,*}\right)+t^2 H_X ,
\]
\[
 |H_X|\le b_i A_h+C_p+C_d\theta^i,\quad
 C_p=300+140\cdot100+250\cdot140^2/2,\quad
 C_d=198\cdot10^{16}\cdot456\cdot152+140\cdot10^{22}.
\]
Here the table \(A_h\) covers all eight time strips on the final slab.
Independently, the displacement \(X(\tau_X)-B_*\) is bounded by
\((1200,4000)|t|\) using the first time derivatives and the swept
estimate of §2.

At each fixed label put \(f_0=(w_\tau+f'(x)x_\tau)/S_\tau\)
at the RT crossing and freeze this scalar. Use the functional
\[
 \Phi=w+f(x)-f_0(S-T),\qquad
 \Psi=\Phi+\mu t(V+z_{i+1})(x)+\mu^2t^2Q_2(x).
\]
The constant and linear coefficients vanish. Indeed \(\Phi=0\)
and \(\Phi_\tau=0\) at the base crossing. For a wave variation
\(V+z_i\), evaluate at its own clock crossing. The movement in
time multiplies \(\Phi_\tau=0\) and the radius movement differentiates
the identically zero base sum \(-f+f\). The fixed-clock signed
evolution of this direction is exactly \(\mu(V+z_{i+1})\).
This gives the cancellation with the displayed sign for either input.
At the actual crossing the supremum of \(|\Psi|/q_w(x)\) over labels
is exactly \(\mu^2 t^2 b_{i+1}\) by the radial bijection.

For the first derivative of \(\Phi\) on \(b_i A_h\) the checker
evaluates the signed row (2) of the family proof at \(B_*\) with
\(P'_t=f'\). It retains the two separate integrals to either side of
the label. The denominator uses the weight on the entire interval
of radii enlarged by \(10^{-14}\), which contains the actual radius.
On 32,768 cells the result is less than 1,500 per unit of \(b_i\).
This is the step requiring a spatially resolved gain. The two scalar
terms of \(H_X\) can use the much larger cost \(41C\) with
\(C=23+3\cdot15+445+170\).

For clarity, parametrize the straight state segment with initial
velocity \((X(\tau_X)-B_*)/|t|\) and length \(|t|\). Write
\(z=1200,m=4000\) for its component bounds. Along it
\(|(\log E)'|\le z,\ |(\log E)''|\le z^2\) by the mean and
variance identities. The normalized radius has
\(|x'|\le z,\ |x''|\le6z^2\) by differentiating \(Ex=R\).
Also \(E/L^2<23,\ |w|<15\) by the RT bounds and the displacement.
The verified \(|f_0|<170\) gives the following upper bound on
\(|\Phi''|\), since only the affine time term involves \(\tau\),
\[
 H=15\cdot10z^2+2\cdot23\cdot3zm+18000 z^2+445\cdot6z^2+170z^2.
\]
The displaced \(V,z_{i+1}\) use §3, and \(|Q_2|<1\). Consequently
\[
 \begin{split}
 \mu^2 b_{i+1}
 &\le1500b_i+41(CC_p+H/2+\mu\,30z+\mu^2)\\
 &\quad+41(CC_d+\mu\,3\cdot10^{19}z)\theta^i,\\
 b_{i+1}&\le.15 b_i+2\cdot10^9+10^{26}\theta^i .
 \end{split}
\]

## 5. Uniformity and replay

For every \(i\le j=n-21\), \(|t_i|\le.0003624/100.15^{20}<4\,10^{-44}\).
Summing the two geometric series gives for \(i\ge1\)
\[
 b_i\le 3\,10^9+2\,10^{26}(.15)^{i-1}<3\,10^{26}.
\]
The initial bound in §2 and this strict estimate inductively close
all return assumptions. At \(j\ge23\) the last linear term satisfies
\[
 E_j\le b_j+\frac{4\theta^j\,100.16^{20}}{.000003303125}.
\]
The two contributions are at most 3,149,636,553 and 46,030,799,500.
The earlier weighted histories use \(8|t_i|\) directly.
This argument handles unbounded \(n\) with a single comparison.

~~~sh
.venv/bin/python -B output/verification/reduced/window_core.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_window_core.py
~~~

The checker rebuilds the gauges, terminal derivatives and physical
response, and checks the analytic constants with rational arithmetic
and Arb. Its spatial interval primitives are those of
[the checked kernels](machine_kernel.md) and [the graph residual](graph_residual.md).
It authenticates the predecessor reports listed in the record,
including [the unit source](window_source.py), without rerunning
the spectral or full ray propagation. The analytic identities,
continuation and inductions above are mathematical arguments.
