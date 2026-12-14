# Global confinement at order eleven

Use the notation of [the finite extension, §§1–3](ODD_EXTEND.md),
with \(n=11,\ l=14,\ \lambda=210,\ b=10/622,\ r=10^{-9}\).
In particular the reference values are
\(m=(1-b)/3,\ \alpha=2(1-m),\ \beta=2(1-2m),\ K_{11}=m^3\alpha^2\beta\).
For any regular profile of order eleven with
\[
                  K\ge K_{11}\exp(-b^2r)
\]
we prove
\[
 \boxed{\quad \sigma<.0099,\qquad \sqrt{s^2+Z^2}<.0089 .\quad}     \tag{1}
\]
Here \(\sigma^2=\langle G/m-1\rangle_x/b+r\) in the volume
variable. The phase parameters \(s,Z\) are the coefficients of
\(F=\log(G/m)/b\) in the orthonormal Legendre modes of degrees
1 and 14 for \(dX/2\). The proof includes affine resonances
and makes no assumption on the component containing the profile.
The [rational verifier](eleven_bound.py) checks the changes
in constants and all finite comparisons below. The analysis
is outside Lean.

## 1. Mean and length bounds at this degree

Put \(\varepsilon=b^2r\). We have
\[
 b<.01608,\quad \alpha<1.3441,\quad\beta<.6882,\qquad
 K\ge K_{11}(1-\varepsilon)>.043837.
\]
The order-10 row of [the medium phase bounds](MEDIUM_PHASE.md)
therefore gives
\[
              h=H/b>.821,\qquad G^2P<.0519,\qquad
              e^u=G^2P/(m^3\alpha)<1.095 .
\]
This invokes only the absolute angular cutoff and length estimate
of that row. We redo the smoothed inequality at this \(b\) below.

Write \(e=G/m-1,\ f=\log(1+e),\ k=\log(K/K_{11}),\
v=u-3f,\ j=3f-2u+k,\ R_u(y)=\exp y-1-y\) and
\(S=3R_u(f)+2R_u(v)+R_u(j)\). The arguments of
[the shifted mean calculation](ODD_EXTEND.md#1-bounds-on-all-competitors)
give the same estimates (1) and (3) there. Explicitly, let
\(T=\langle e\rangle_x,\ c_b=(4b+5)/((b+2)(2b+1))\). We have
\(2.4<c_b<2.5,\ \langle S\rangle_x+k=3bc_bT\) and
\(\langle1/(1+e)\rangle_x\le\exp(\varepsilon/3)(1-(1-bc_b)T)\).
Thus \(T/b\ge-r/(3c_b),\ \sigma^2>.86r,\ |T|\le b\sigma^2\),
\(\langle1/(1+e)\rangle_x<1.001,\ 1+T<1/(1-b)<1.017\).
In particular
\[
 \begin{aligned}
 |k|,\ \langle S\rangle_x&\le7.5 b^2\sigma^2,\\
 \|f\|_{2,x}^2&\le\langle e^2/(1+e)\rangle_x
                 \le bc_b T+\varepsilon\le2.5 b^2\sigma^2,\\
 \langle |e|\rangle_x,\ \langle|1/(1+e)-1|\rangle_x&\le1.6 b\sigma,\\
 (\|v\|_{2,x},\|j\|_{2,x},\|u\|_{2,x})&\le(4,8.8,7.3)b\sigma .
 \end{aligned}                                                      \tag{2}
\]
The last line follows again from the positive parts, since
\(3f+2v+j=k\ge-\varepsilon\) and
\(3f_+^2+2v_+^2+j_+^2\le2S\). The respective bounds before
rounding are \((\sqrt{15},\sqrt{75},\sqrt{52.5})b\sigma\)
plus \(\varepsilon\) in each entry.

For the mean-square estimate put \(Y=1+e,\ z=\exp(u)/Y^2,\ a=1.095\)
and \(S_0=3Y+(2z+z^{-2})/Y-6\). Then
\[
 \langle S_0\rangle_x=3bc_b T+(\exp(-k)-1)\langle\exp j\rangle_x
                  \le 3bc_b T+6\varepsilon\le7.5b^2\sigma^2
\]
by \(\langle\exp j\rangle_x=1-4mT/\beta<3\).
As in the [finite even estimate](FINITE_EVEN.md#2-inputs-and-a-stronger-mean-square-estimate),
\[
 S_0=\frac{3e^2+(2z+1)(1-z)^2/z^2}{Y}
    \ge\frac{3e^2+(Y^2-a)_+^2/a^2}{Y} .
\]
We claim \(3e^2\le c S_0\) with \(c=1.06\). This follows immediately
for \(Y\le c\). For \(c<Y\le a\), the ratio
\((Y^2-a)/(Y-1)=Y+1-(a-1)/(Y-1)\) is increasing, and
\(c(c^2-a)^2/(c-1)^2>3a^2(a-c)\). For \(Y\ge a\) the ratio is
at least \(Y\) and \(cY^2>3a^2(Y-c)\) by its negative discriminant.
Hence \(\langle e^2\rangle_x\le2.65 b^2\sigma^2\).

For the flux remainders \(N_f,D_u\) of the finite extension use
\[
 \begin{aligned}
 \langle N_f\rangle_x,\ \langle Q(1+e)f_x^2\rangle_x
       &\le N_0 b^2\sigma^2,\qquad N_0=5.041,\\
 \langle|D_u|\rangle_x&\le6b^2\sigma^2,\qquad
 \|Qu_x\|_\infty\le(16+6\sigma)b^2\sigma .
 \end{aligned}                                                      \tag{3}
\]
Indeed \(3.75\alpha<5.041\) suffices for both tests of the first
flux. For the second, use \(D_u\ge-\beta\varepsilon\), so that
\(\langle|D_u|\rangle_x\le(6-4m/\alpha)bT+2\beta\varepsilon\)
with \(2\beta<6-4m/\alpha\). Integrating the zero-mean derivative
from either end and using (2) gives the last bound.

To recover the [smoothed test](PHASE_LOWER.md#testing-with-a-smoothed-square-root)
put \(L_b=\sqrt{\log(1+4/b)}\) and take
\(\eta_0=2.5 b^2\sigma^2,\ E_0=\sqrt{1.017\eta_0}\).
These bound the weighted square and the absolute mean in that
proof. The remainder satisfies
\(\langle N_f\rangle_x\le(2+b)\eta_0<2.017\eta_0\).
The bound \(1.28\) for the centered smoothed weight still holds.
Thus with \(W=4\sqrt{1-x^2}/\pi\) we obtain
\[
 \begin{aligned}
 \langle We\rangle_x
 &\ge T-\eta_0-.32 b L_b\sqrt{\eta_0}\\
 &\quad -.3\cdot1.28\left[
   2.017\eta_0+\sqrt{\eta_0}\big(2b+4(2+b/4)E_0\big)L_b\right]\\
 &\ge b\left[(1-4.44b-7.8bL_b)\sigma^2-r-1.73 bL_b\sigma\right].
 \end{aligned}
\]
In particular \(L_b<2.36,\ 1-4.44b-7.8bL_b>.63\). Jensen yields
\(\delta=1-h\ge(1-b)(.63\sigma^2-r-1.73 bL_b\sigma)\).
The right side exceeds \(1-.821\) at \(\sigma=.60\) and increases
thereafter. We conclude \(\sigma<.60\).

## 2. Spectral exclusion

For \(\sigma<.0004\) the elementary Green bound with
\(z=.0004,\ q=(1-b)(z+\sqrt{10(1/12+1.6bz/4)})\) gives
\(|Q/[b(1-x^2)]-1|\le qz\), since \(|T|\le b\sigma^2\).
Thus \(t=dx/dX\ge(1-qz)/(1+qz)\) and
\(\sqrt{s^2+Z^2}\le\|F\|_2<.00067\) by (2).
For the remaining calculation assume \(\sigma\ge.0004\).
In particular \(T\ge0,\ r/\sigma<4\cdot10^{-6}\).

Apply the [spectral comparison with one projection retained](ODD_EXTEND.md#2-finite-comparison-with-one-projection-retained)
on closed slabs \(y\le\sigma\le z\), taking width .001 up to .03,
then .01 up to .60. The changes are as follows.

* Use \(h_0=.821,\ N_0=5.041\) and replace \(2.625\) in the
  bound \(a_2\) by \(2.65\). In the weighted Legendre estimate
  of \(X_h\) use .60 in place of .54. The coefficient error,
  derivative and energy sums before weighting use the same
  degree-1024 tail bounds, omitting the degree-14 pole.
  The primitive test still holds because \(E_h<2(4/\pi-1)\).
* For the trial space use the [basis norms](verify_basis_norms.py)
  through mode 11, giving \(k_2<1.426\). The
  [fourth-moment comparison](verify_quartic.py) uses the same
  finite sums through that mode. For the last diagonal use the
  actual [Legendre coefficients](verify_basis_moments.py) of its
  kernel with degree 14 omitted in the inverses and included
  in the bound on \(B-B_m\). The bound \(2/h<2.5\) still holds.
  In comparing the projections of \(f\) in the two measures,
  \(1+e\le1/m<3.1\) still holds.
* The [linear cancellation](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family)
  is valid for \(l=14\) by the local bifurcation argument.
  After the same four passes of the gap test and the two flux
  estimates, the remaining condition is again
  \[
           \mathcal A\sigma^2\le C_{14} Z+(1+b_m/E_n)r .           \tag{4}
  \]
  Here \(E_n=210-8/3\), and \(\mathcal A,b_m,C_l\) are exactly
  those of (5) in the finite extension, evaluated with the
  preceding constants. Exclude a slab if
  \(\mathcal A y>C_{14}\sqrt{2.5/t_-}+(1+b_m/E_n)4\cdot10^{-6}\)
  using \(\|F\|_2\le\sqrt{2.5/t_-}\,\sigma\).

All the comparisons in that proof before the entropy test depend
only on the input bounds just verified. The verifier recalculates
them for \(l=14\). All surviving slabs have \(z\le.03,\ t_->.97\).

## 3. Projection estimate on each slab

Retain the slab dependence in the [entropy projection](ODD_EXTEND.md#3-bounding-the-tilt-and-resonant-coefficient-together).
Set
\[
     q_*=9 b z\sqrt{32}<.025,\quad
     c_*=2-\frac1{1-q_*},\quad
     u_*=\frac{D_*\sqrt{29}}{210-3},
\]
where \(D_*\) is the second flux bound of that comparison.
Indeed \(8.8/\sqrt{t_-}<9\), so by (2) the projections of
\(f,v,j\) onto degrees 1 and 14 have sup norms at most \(q_*\).
For any of these three functions \(Y\) and its projection \(p_Y\),
\[
 R_u(Y)\ge Y p_Y-[(1+p_Y)\log(1+p_Y)-p_Y],\qquad
 \langle R_u(Y)\rangle\ge \tfrac12 c_* \|p_Y\|_2^2 .
\]
Use \(|U_l|\le u_*\sigma^2\) by the projected second flux and
\(|Z|\le\sqrt{2.5/t_-}\,z\). The same quadratic form as in (6)
of the finite extension gives
\[
 3(s^2+Z^2)+12 Z^2\le A_*\sigma^2,\qquad
 A_*=\frac{7.5}{t_-c_*}+12\sqrt{2.5/t_-}\,z u_* .
\]
Now let
\[
 a_*=(1+b_m/E_n)r/\max(.0004,y)^2,\qquad
 D=C_{14}/(\mathcal A-a_*) .
\]
The verifier checks \(\mathcal A>a_*\). By (4),
\(\sigma^2\le D Z\), and consequently
\[
        \sigma\le D\sqrt{A_*/15},\qquad
        \sqrt{s^2+Z^2}\le A_*D/12 .
\]
Discard a slab when the new upper bound on \(\sigma\) lies below
\(y\). The calculation excludes 10 slabs by shift, 24 by fourth
moments, 15 by gap, 15 by the last diagonal and 13 by entropy.
On the ten remaining slabs the upper bounds are respectively
.009811313627 and .008808335726. This proves (1).

Replay the inherited medium phase row and the new rational comparisons
with the following commands.

~~~sh
python3 -B verify_medium_phase.py
python3 -B eleven_bound.py
~~~
