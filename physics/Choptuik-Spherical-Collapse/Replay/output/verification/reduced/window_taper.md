# Quantitative initial cone on the enlarged interval

[Checker](window_taper.py) · [Record](window_taper.json) ·
[Tests](../../../tests/test_reduced_window_taper.py) · [Spacelike end](spacelike_end.md)

In units \(R_0=1\), fix \(c=10^{-50}\) and take both signs and zero in
\(|p|\le 4\cdot10^{-90}\). The [prescribed compact taper](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
gives the estimates
\[
 |Q_x|<.77,\qquad
 \sup_{x>0}\frac{|Q(x)-e^{-5x/2}Q(0)|}{1-e^{-5x/2}}<.0077,\qquad
 |C_p|<.035,\qquad M_B(0)<.1522 .
\]
Here \(x=\log r\ge0,\ Q(x)=r w_p(r)\), and \(r\psi=C_p\) beyond
\(e^5\). These inequalities use the generator starting at exactly 1.
They replace the qualitative shrinking of the parameter interval in
[the exterior estimate](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch)
and [the initial divided difference](causal_proof.md#initial-divided-difference).
In particular, \(c^2=10^{-100}\) is too small to serve as our upper bound
for both perturbations.

## 1. The section direction on the full join

Let \(f\) be the exact rising RT wave. In the [section convention](section_proof.md#1-finite-changes-of-generator-and-the-linear-section)
write \(A_j h=\int_0^1 t^j h(tr)\,dt,\ n=A_1f,\ g_*=\exp(2\int_0^r t n^2\,dt)\),
\(G=g_*/\bar g_*(1),\ b=A_0G,\ \bar g_*=A_0g_*\). The time and radius
directions are
\[
 a=(b-r)f'+(2b'-1)f+2rn^3G-3b'n,\qquad V=f+rf' .
\]
They continue by these formulas wherever the RT wave extends near 1.

Write \(t=2r-1\). The checker forms \(W_1=2N_1+(1+t)\partial_t N_1\)
from the [193 dyadic coefficients](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
of \(N_1\). Indeed, \(T_j'=jU_{j-1}\) with \(U_{j-1}\) the sum of
\(2T_i\) for \(i=j-1,j-3,\ldots\ge0\), counting \(T_0\) just once.
Apply \(2tT_i=T_{i+1}+T_{|i-1|}\). All resulting coefficients \(w_j\)
agree exactly with the [wave source](ray_residual.py). For \(1<t\le1+4c\)
use \(t=\cosh z\), so \(0<z\le\sqrt{8c}\). On the entire interval
\(-1\le t\le1+4c\) we have \(|T_j|\le E=e^{192\sqrt{8c}}\) and
\(|T_j'|\le j^2 E\) for \(j\le192\). Hence
\[
 |W_1|\le E\sum_j |w_j|<1.45,\qquad
 |W_1'|\le2E\sum_j j^2|w_j|<89 .
\]
From \(\sum_j(-1)^j w_j\) and \(-2\sum_j(-1)^j j^2 w_j\) at the axis,
and the [true-turn jets](section_proof.json), we obtain
\[
 \alpha=W_1(0)/a(0),\qquad
 \beta=(W_1'(0)-\alpha a'(0))/(2f'(0)),\qquad
 |\alpha|<.028,\quad|\beta|<.014 .
\]
The prescribed \(Z=W_1-\alpha a-\beta V\) satisfies \(Z(0)=Z'(0)=0\).

Use \(S=b'/r=2A_2(n^2G),\ b''=2n^2G-2S,\ G'=2rn^2G,\ rn'=f-2n\).
Then, with the continuous values at zero,
\[
 a'=(b-r)f''+(3b'-2)f'+2b''f+2n^3G+6n^2(f-2n)G
             +4r^2n^5G-3b''n-3S(f-2n).
\]
On \(0\le r\le1\) use \(0<b\le b(1)=1\) and the
[RT background enclosures](family_proof.py#L48) on all \(1024\times384\)
phase and radius boxes. The absolute bounds for \(f,f',f'',n,G,b',S,a\)
are \(13,445,18000,3.84,1.65,1.6,5.19,168\), respectively. This yields
\(|Z|<13,\ |Z'|<1300\) there.

For \(1\le r\le r_*=1+2c\), take \(u=f(1),\ v=f'(1)\) and the
[Cauchy bound](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch)
\(|f''|\le M=10^{34}\). Taylor's formula gives
\(|f|\le|u|+2c|v|+2c^2 M<.184,\ |f'|\le|v|+2cM<.66\).
Consequently \(|n|\le7\) by the full radial average, and
\(G\le1.65\exp(4cr_*7^2)<2\). Use \(0<b\le G,\ |b-r|\le2\),
\(S\le2\cdot7^2\cdot2/3,\ b'\le r_* S\) in the same expressions.
This gives \(|Z|<100,\ |Z'|<10^{34}\) on the join. We use the looser
uniform bounds \(10^4,10^{36}\), respectively, so
\[
 |pZ|\le\delta=4\cdot10^{-86},\qquad
 |pZ'|\le\delta_1=4\cdot10^{-54}
 \quad (0\le r\le r_*).
\]

## 2. Explicit cutoff errors

Use the fixed decreasing smooth step
\(\theta(t)=\eta(1-t)/(\eta(t)+\eta(1-t))\) where
\(\eta(t)=e^{-1/t}\) for \(t>0\) and zero otherwise. Put
\(\chi=\theta((r-1-c)/c),\ \Theta=\theta(\log r-4)\). We use
\[
 w_p=\chi(f+pZ)+(1-\chi)u r^{-7/2}\Theta
\]
where terms with zero cutoff are omitted. Both joins are flat at
their endpoints. For \(0<t\le1/2\), bound the two terms in
\(|\theta'|=\theta(1-\theta)(t^{-2}+(1-t)^{-2})\) by
\(t^{-2}e^{2-1/t}\le4\) and \(4\). Reflection gives \(|\theta'|\le8\).

On \(1\le r\le r_*\) put \(F=r^{7/2}(f+pZ)\). Retaining the
cancellation \(7u/2+v=.0182084423\ldots\) gives
\[
 |r F'|\le L=r_*^{7/2}
 \left(|7u/2+v|+\tfrac72(2c|v|+2c^2 M+\delta)
             +2c|v|+r_*(2c M+\delta_1)\right)<.019 .
\]
Thus \(|F-u|\le B=2cL+\delta<.04c\), with \(|u|+B<.184\).
Before multiplication by \(\Theta\), the coefficient \(\chi F+(1-\chi)u\)
differs from \(F(1)\) by at most \(Lx\). Indeed the constant alternative
first enters for \(x\ge\log(1+c)\), and \(\delta<L\log(1+c)\).
Since \(Q=e^{-5x/2}\Theta(\chi F+(1-\chi)u)\) for \(x\ge0\), we get
\[
 \begin{aligned}
 \frac{|Q(x)-e^{-5x/2}Q(0)|}{1-e^{-5x/2}}
  &\le 2L/5+.184/(e^{10}-1)<.0077,\\
 |Q_x|&\le (5/2)\,.184+L+8r_*B/c+8(.184)e^{-10}<.77 .
 \end{aligned}
\]
The first estimate extends to the derivative limit at \(x=0\). Both
last terms involving \(e^{10}\) use support of the far change in \(x\ge4\).

## 3. Scalar tail and initial Bondi mass

Recover \(h=-\int_r^\infty w_p,\ \psi=A_0h,\ q=h-\psi=r A_1 w_p\),
\(g=\exp(2\int_0^r q^2/t\,dt),\ \bar g=A_0 g,\ k=g/\bar g-1\).
All radial formulas use the same scalar constant. On \([0,1]\) the change in
\(A_1 w_p\) is at most \(\delta/2\), and the change of \(\log g\) at
most \(\ell=(3.84+\delta/4)\delta\). This follows by integrating
\(2t(2\cdot3.84+\delta/2)\delta/2\). The same bound holds for the
change of \(\log\bar g\) by positivity of the average. With
[unperturbed unit edge](causal_proof.json) \(q_*=.087619201\ldots\),
\(k_*=.430966162\ldots\), we get
\[
 |q(1)-q_*|\le\delta/2,\quad |k(1)-k_*|\le
 (1+k_*)(e^{2\ell}-1)=\epsilon_k,\quad
 |q(1)|<.088,\quad 0<k(1)\le k_+=k_*+\epsilon_k<.431 .
\]
Because \((rq)'=Q\), for \(r\ge1\) we have
\(|rq|\le.088+2(.184)/3<.211\). Beyond \(e^5\), \(h=0\) gives
\(rq=-r\psi=-C_p\). From \(1-2m/r=\bar g/g\) we have
\(0\le m'=(\bar g/g)q^2\le q^2\), and hence
\(M_B(0)\le k_+/(2(1+k_+))+.211^2<.20\). This already permits
\(D=1,\ V=1024\) in the [large-radius construction](spacelike_end.md).

For the sharper bounds put \(b_1=2u/3,\ a_1=q_*+b_1,\ y=1/r\).
Integrating the power \(u r^{-5/2}\), bounding the join error by
\(B r^{-5/2}\) and dropping the full power beyond \(e^4\) for the error
estimate gives
\[
 |rq-(a_1-b_1 y^{3/2})|\le\varepsilon=\delta/2+2B/3+|b_1|e^{-6}.
\]
Thus \(|C_p|\le|a_1|+\varepsilon<.035\). In the variable \(y\) the tail integral
of \(q^2\,dr\) equals the squared \(L^2(0,1)\) norm of \(rq\). Consequently
\[
 M_B(0)\le\frac{k_+}{2(1+k_+)}
     +\left(\sqrt{a_1^2-4a_1 b_1/5+b_1^2/4}+\varepsilon\right)^2<.1522 .
\]

## Replay

The checker authenticates the four earlier records and the signed mode,
rebuilds the wave with exact rational arithmetic, and evaluates the
bounds in 384-bit Arb arithmetic. Only the RT enclosures and section
jets of those records enter the estimates. This argument concerns the
initial cone. The subsequent evolution requires separate estimates.

~~~sh
.venv/bin/python -B output/verification/reduced/window_taper.py
.venv/bin/python -B -m pytest -q tests/test_reduced_window_taper.py
~~~
