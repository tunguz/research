# Odd maxima and the upper transition diagrams from order 13

The [wider finite proof](FINITE_WIDE.md) extends both counting
tables here down to \(K_n\exp(-10^{-5}b^2)\) using the chart
and projection estimates below.

Take the ordered axes in the normalization \(\Lambda=-1,\ c=1\).
Write
\[
 l=n+3,\quad\lambda=l(l+1),\quad b=\frac{10}{3\lambda-8},\quad
 m=\frac{1-b}3,\quad\alpha=2(1-m),\quad\beta=2(1-2m),\quad
 K_n=m^3\alpha^2\beta.
\]
We prove the following finite extension of [the phase chart](PHASE_CHART.md).

* At each order \(13\le n\le196\) the whole order surface over
  \(K\ge K_n\exp(-10^{-9}b^2)\), including affine resonances,
  is one disk with one critical point, a nondegenerate maximum.
  **Both counting tables** in [the slope and angular theorem](PHASE_COUNTS.md)
  hold with this lower bound.
* For the 92 odd orders \(13,15,\ldots,195\) the maximum is attained by
  one non-affine profile. It is reflection symmetric, with negative
  first-axis sign. Its value \(M_n\) is given by the convergent
  formula in §7, and
  \[
                      140<l^9\log(M_n/K_n)<200.
  \]
  These orders occur at every \(0<K\le M_n\), by
  [continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
  below \(K_n\). For even orders the maximum on the completed surface is
  the homogeneous seed, consistent with [even rigidity](FINITE_EVEN.md).

The extensions to [11](ELEVEN_PEAK.md), [9](NINE_PEAK.md),
[7](SEVEN_PEAK.md), [5](FIVE_GLOBAL.md), [3](THREE_GLOBAL.md)
and [1](ONE_GLOBAL.md) prove the same conclusions at those odd
orders using separate constants. Together with the existing
result for \(n\ge197\) (which uses width \(10^{-12}b^2\) for
slope counts), this covers every odd maximum.
At any order the count only concerns the specified upper interval.
Additional components or changes in the level sets further down
are not settled here. The proof uses analysis and exact arithmetic,
and is outside Lean.

## 1. Bounds on all competitors

Start with any regular profile, including a possible affine resonance,
admitting a mode of **exactly** order \(n\) in the stated range.
Use the notation of [odd confinement](ODD_RIGIDITY.md), with
\(r=10^{-9}\), \(\varepsilon=b^2r\),
\[
 \begin{gathered}
 A=1-x^2,\quad e=G/m-1,\quad f=\log(1+e),\quad
 u=\log(G^2P/(m^3\alpha)),\quad k=\log(K/K_n)\ge-\varepsilon,\\
 v=u-3f,\qquad j=3f-2u+k,\qquad
 T=\langle e\rangle_x,\qquad \sigma^2=T/b+r .
 \end{gathered}
\]
Use \(dx/2\) for subscript \(x\) and \(dX/2\) otherwise. Define
\[
 \begin{gathered}
 H=\left(\pi\bigg/\int_{-1}^1 Q^{-1/2}\,dx\right)^2,\qquad
 h=H/b=1-\delta,\quad \theta=\sqrt H\int_{-1}^x Q^{-1/2}\,dy,\\
 X=-\cos\theta,\quad d=1-X^2,\quad t=dx/dX,\quad
 g=t_\theta/t,\quad a=((1-b)e/b-\delta)/h,\\
 F=f/b,\quad U=u/b,\quad p=\sqrt3 X,\quad
 \eta=\sqrt{2l+1}P_l(X),\quad s=\langle pF\rangle,\quad
 Z=\langle\eta F\rangle.
 \end{gathered}
\]
Here \(P_l(1)=1\). Write \(R_u(y)=\exp y-1-y\). The fluxes are
\[
 \begin{aligned}
 (Qf_x)_x&=-b\lambda f+\alpha u+N_f=2mf+\alpha v+N_f,\\
 (Qu_x)_x&=-2bu+D_u,\qquad u_{xx}\le0,\\
 N_f&=2mR_u(f)+\alpha R_u(v),\\
 D_u&=6mR_u(f)+\alpha R_u(v)+\beta R_u(j)+\beta k.
 \end{aligned}
\]
We give the changes in the [shifted mean proof](ODD_BELOW.md#2-the-shifted-mean)
explicitly. Throughout \(b<.0124,\ \alpha<1.342,\ \beta<.685\),
\(2.4<c_b=(4b+5)/((2+b)(1+2b))\le2.5\). The same integrated
identities give
\[
 \begin{gathered}
 -1<T<b/(1-b),\qquad
 \langle S\rangle_x+k=3b c_b T,\qquad
 S=3R_u(f)+2R_u(v)+R_u(j),\\
 \langle1/(1+e)\rangle_x\le e^{\varepsilon/3}(1-(1-bc_b)T).
 \end{gathered}
\]
In particular \(T/b\ge-r/(3c_b),\ \sigma^2>.86r,\ |T|\le b\sigma^2\).
Consequently
\[
 \begin{gathered}
 |k|,\ \langle S\rangle_x\le7.5b^2\sigma^2,\qquad
 \langle e^2/(1+e)\rangle_x\le bc_bT+\varepsilon\le2.5b^2\sigma^2,\\
 \|f\|_{2,x}\le\sqrt{2.5}b\sigma,\qquad
 \langle|e|\rangle_x,\ \langle|1/(1+e)-1|\rangle_x\le1.6b\sigma.
 \end{gathered}                                                     \tag{1}
\]
For the last two inequalities use Cauchy–Schwarz with
\(1+T<1.015,\ \langle1/(1+e)\rangle_x<1.001\).
By [the medium phase rows](MEDIUM_PHASE.md) we have \(G^2P<.05127\)
and \(h>h_0\), taking
\[
 h_0=.85,\ .904,\ .930,\ .952
 \quad\text{for }l=16\ldots20,\ 21\ldots28,\ 29\ldots38,\ 39\ldots199
\]
respectively. The verifier checks the corresponding absolute cutoffs
against \(K_n(1-\varepsilon)\). In particular \(\exp u<1.08\).
As in the shifted proof, putting \(z=\exp(u)/(1+e)^2\), the mean of
\(3(1+e)+(2z+z^{-2})/(1+e)-6\) is at most
\(3bc_b T+6\varepsilon\le7.5b^2\sigma^2\). This uses
\(\langle e^j\rangle_x=1-4mT/\beta<3\).
The [pointwise and flux tests](FINITE_EVEN.md#2-inputs-and-a-stronger-mean-square-estimate)
therefore yield
\[
 \begin{aligned}
 &\|e\|_{2,x}^2\le2.625 b^2\sigma^2,\qquad
 \langle N_f\rangle_x,\ \langle Q(1+e)f_x^2\rangle_x
                    \le N_0b^2\sigma^2,\quad N_0=5.04,\\
 &\langle|D_u|\rangle_x\le(6-4m/\alpha)bT+2\beta\varepsilon
                    \le6b^2\sigma^2 .
 \end{aligned}                                                     \tag{2}
\]
The first flux uses \(3.75\alpha<5.04\), the second uses
\(D_u\ge-\beta\varepsilon\) and \(2\beta<6-4m/\alpha\).
In the [smoothed length test](MEDIUM_PHASE.md#smoothed-lower-length-estimate)
the same error allowance \(2.5b^2\sigma^2\) still works by (1),
and \(\langle N_f\rangle_x\) is at most \(2+b\) times this allowance.
Only the main term changes to \(T/b=\sigma^2-r\), as in
[the shifted calculation](ODD_BELOW.md#3-recovering-the-spectral-comparison).
This gives
\[
 \delta\ge(1-b)(.67\sigma^2-r-1.73 b\sqrt{\log(1+4/b)}\,\sigma).
\]
Using \(b\sqrt{\log(1+4/b)}<.0141\cdot2.38\) gives \(\sigma<.54\).

We also have
\[
 \|v\|_{2,x},\ \|j\|_{2,x},\ \|u\|_{2,x}
       \le(4,\ 8.8,\ 7.3)b\sigma,\qquad
 \|Qu_x\|_\infty\le(16+6\sigma)b^2\sigma .                         \tag{3}
\]
Indeed \(3f+2v+j=k\) and \(3f_+^2+2v_+^2+j_+^2\le2S\).
The negative parts satisfy \(2v_-\le3f_++j_++\varepsilon\),
\(j_-\le3f_++2v_++\varepsilon,\ u_-\le v_++j_++\varepsilon\).
Also \(u_+\le3f_++v_+\). Applying weighted Cauchy–Schwarz pointwise
according to sign gives bounds \(\sqrt{2S},\sqrt{10S},\sqrt{7S}\)
respectively, each plus \(\varepsilon\). Use (1) and integrate the
zero-mean flux derivative from the two ends for the last assertion.

## 2. Finite comparison with one projection retained

This section specifies the rational tests in
[the bound verifier](odd_extend_bounds.py), functions **legendre**,
**kernel**, **spectral** and **confinement**.
Assume \(\sigma\ge.0003\), so \(T\ge0,\ r/\sigma\le4\cdot10^{-6}\).
Use closed slabs \(y\le\sigma\le z\) of width .01 through .54,
merging the first two only for \(l=16\).

### Length and trial spaces

By the [Green kernel bound](FINITE_EVEN.md#3-relative-length-shift) set
\[
 x_*=\sqrt{10(1/12+1.6bz/4)},\qquad q=(1-b)(z+x_*),\quad L=1-qz>0 .
\]
Then \(1-q\sigma\le Q/(bA)\le1+x_*\sigma\) and
\(|\delta|\le q\sigma\). In the volume variable use
\[
 H_*=4\sqrt A/\pi-1,\quad H_l=\langle H_*\eta\rangle_x,\qquad
 \widetilde H=\lambda(\lambda-\mathcal D_x)^{-1}(H_*-H_l\eta),
 \quad\mathcal D_x=-\partial_x(A\partial_x),
\]
evaluating \(\eta\) at \(x\) and suppressing degree \(l\).
Use the [Legendre sums and tails](verify_legendre_sums.py) through
1024, omitting \(l\) in every inverse and charging its full coefficient
to the absolute coefficient error \(E_h\). For
\(\phi=\sqrt A\,\widetilde H_x\), bound
\(\langle\phi^2/(1+e)\rangle_x\) by \(X_h\), above the larger root of
\(X=\langle\phi^2\rangle_x+\sqrt{2.5}\,b\cdot .54\|\phi\|_\infty\sqrt X\)
by (1). The bound \(E_h<2(4/\pi-1)\) gives
\(\langle\widetilde H u\rangle_x\ge0\) by the integrated
Legendre test and concavity in the finite even proof.

Test the first flux with \(\widetilde H\). The derivative error
uses (2) and \(|Q-bA|\le bAq\sigma\). Thus, as in
[the odd comparison](ODD_RIGIDITY.md#lower-bound-with-the-resonant-term-retained),
\[
 b\lambda\langle(H_*-H_l\eta) f\rangle_x
 \ge-[(1+E_h)N_0+q\sqrt{X_hN_0/(Lb)}]b^2\sigma^2.
\]
The arcsine Jensen estimate for \(\delta\), using
\(e=f+R_u(f)\), now gives
\[
 \delta\ge (1-b)(d_p\sigma^2-r+H_l Z_x),\quad
 Z_x=\langle\eta f\rangle_x/b,\qquad
 d_p=1-2.5b-\frac{(1+E_h)N_0+q\sqrt{X_hN_0/(Lb)}}{\lambda}>0.
                                                                    \tag{4}
\]
Put \(d_c=(1-b)(|H_l|\sqrt{2.5}+4\cdot10^{-6})\) and
\(d_-=(1-b)d_p y-d_c\). We have \(\delta/\sigma\ge d_-\) and
\(h_-\le h\le h_+\), initially \(h_-=\max(h_0,L),\ h_+=1+d_c z\).
Discard the slab if \(d_-y>1-h_-\). The
[phase comparison](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
bounds
\[
                   L/h\le t\le(1+x_* z)/h .
\]
Write \(t_-=L/h_+,\ t_+=(1+x_* z)/h_-\).

Let \(E_n=\lambda-8/3,\ E=E_n/h\), and use
\[
 G=\begin{cases} E_n d_- y& d_-\ge0,\\-E_n d_c z& d_-<0,\end{cases}
 \qquad S_g=\sum_{i=1}^{l-3}\frac1{G+i(2l+1-i)} .
\]
Thus \(E-E_n\ge G>-2l\) and all lower gaps are positive.
Start \(T_*=q\) as an upper bound for \(\delta/\sigma\). On each
of four passes first decrease it to at most \((1-h_-)/y\) if \(y>0\).
Set
\[
 \begin{aligned}
 a_2={}&(1-b)^2\,2.625+\max\left(d_c^2+2d_c z,\
            T_*^2-2(1-b)T_*(y^2-r)_+/z\right),\\
 A_0={}&\sqrt{a_2}/h_-,\qquad M=(35/6)k_2\sqrt{a_2/(Lh_-)} .
 \end{aligned}
\]
In the square of \(ha\) divided by \(\sigma^2\) the two terms
depending on \(D=\delta/\sigma\) are
\(D^2-2(1-b)D(\sigma^2-r)/\sigma\). Convexity on \([-d_c,T_*]\)
gives the displayed bound. Thus \(\|a\|_{2,x}\le A_0\sigma\)
and \(\|a\|_2\le\sqrt{a_2/(Lh_-)}\sigma\), retaining \(h\) in \(L/h\).
The reference product bounds \(k_2,k_\infty\) through index \(n\)
come from [exact polynomial integration](verify_basis_norms.py).
By the [Riccati estimate](EFFECTIVE_EVEN.md#the-mode) the potential
satisfies \(\|V\|_2\le(35/6)\|a\|_2\), so its trial matrix entries
are bounded by \(M\sigma\).

At \(l<18\) and \(G>0\) we may first exclude a slab by
[the quartic test](FINITE_EVEN.md#4-a-spectral-test-with-fourth-moments)
with gaps \(G+E_n-E_i\) and potential bound \(Mz/k_2\).
Otherwise the verifier checks \(Mz S_g<1\). Decrease \(T_*\)
if possible to \(M/[E_n(1-Mz S_g)]\). Indeed for \(\delta>0\)
use the weighted trial-space inequality
\(1\le M\sigma(S_g+1/(E-E_n))\) and \(E-E_n\ge E_n\delta\).
For \(\delta\le0\) the bound is automatic. Exclude if \(d_->T_*\),
else improve \(h_-\) to at least \(1-T_* z\) before the next pass.

### The diagonal

Use the bounds from the final pass. Put
\[
 \begin{gathered}
 W=A_0\sqrt{t_+}/t_-,\quad w_0=\sqrt{2/3}W,\quad
 d_\delta=\max(T_*,d_c),\quad t_x=(q+d_\delta)/h_-,\\
 Z_c=t_x\sqrt{3.1N_0/(L b t_-^3)}
                  +2.5(1+1/t_-)b\sqrt{2l+1},\qquad d_0=d_p-|H_l|Z_c.
 \end{gathered}
\]
Then \(\|g\|_\infty\le w_0\sigma,\ \|g/\sqrt d\|_2\le W\sigma/\sqrt3\)
by [the two-ended estimate](FINITE_EVEN.md#5-controlling-the-final-diagonal).
The phase comparison gives \(\|t-1\|_\infty\le t_x\sigma\).
Also \(|Z-Z_x|\le Z_c\sigma^2\) by interpolating \(X\) to \(x(X)\)
as in [odd confinement](ODD_RIGIDITY.md). Indeed replacing \(f\)
by \(e\) costs the second summand, and
\(\|\sqrt A e_x\|_{2,x}\le\sqrt{3.1N_0 b/L}\,\sigma\)
by (2) and \(1+e\le1/m<3.1\).
The interpolation has derivative at least \(t_-\) and the displacement
is at most \(t_x\sigma(1-|X|)\). Consequently (4) holds with
\(d_0,Z\) in place of \(d_p,Z_x\).

Let \(p_*=e_n^2\) for the \(X\)-normalized reference mode and use
the same integral operator \(\mathcal T\) as in
[the diagonal formula](ODD_RIGIDITY.md#upper-bound-with-the-resonant-term-retained).
Put
\[
 \begin{gathered}
 B=35(-p_*/6+\mathcal T^*p_*/2),\quad
 C=35(p_*/4-\mathcal T^*p_*/2),\quad
 \langle p_* V\rangle=\langle Ba+Cg^2\rangle,\\
 B_m=\langle B\rangle,\quad B_l=\langle B\eta\rangle,\quad
 \widehat B=B-B_m-B_l\eta,\quad
 \mathcal D=-\partial_X(d\partial_X),\\
 \rho=(\lambda-\mathcal D)^{-1}\widehat B,\qquad
 \rho_2=(\mathcal D-2/h)^{-1}\rho .
 \end{gathered}
\]
Both inverses act on even functions orthogonal to \(1,\eta\).
Write \(b_m,b_s,r_1,r_2,r_0\) for upper bounds on
\(|B_m|,\ \|B-B_m\|_\infty,\ \|\rho\|_\infty,\ \|\rho_2\|_\infty,\
\|\rho\|_2\) respectively.

For \(l\ge40\) use the bounds \(35/6,\ (35/2)k_\infty+35/6\)
and \(\|\widehat B\|_2\le P_*=(35/6)k_2\), as in
[the finite calculation](FINITE_EVEN.md#5-controlling-the-final-diagonal).
Take \(r_0=P_* /(2l)\) and the two Legendre inverse sums with
\(2/h\le2.5\), suppressing \(l\) before summation.
For \(l<40\) use [the exact diagonal expansion](verify_basis_moments.py)
\(B=B_{\rm poly}(d)+c\sqrt d\). Enclose \(\pi/4\) by Machin's
identity and take absolute sums of the Legendre coefficients
through degree 512, or weighted squares for \(r_0\). The
degree \(l\) term is included in \(b_s\), removed in the three
inverse estimates. With \(N=512\), the tails in \(b_s,r_1,r_2\)
after dividing by \(|c|\pi/4\) are bounded respectively by
\(3/(2N),2/(3N^3),2/(5N^5)\). The tail in \(r_0^2\) after
dividing by \((c\pi/4)^2\) is bounded by \(1/(2N^8)\), all by
\(|[P_i]\bigl(4\sqrt d/\pi\bigr)|\le3/i^2\) for even \(i\ge2\).

With \(w=\sqrt d\,g,\ J_0=16+6z\), set
\[
 D_*=\frac{6+J_0 W/\sqrt3}{t_-h_-},\qquad
 f_g=w_0\sqrt{(r_0^2+r_1^2\,1.6 b z/t_-)N_0 b/(t_-h_-)} .
\]
The transformed flux equations are
\[
 H(\lambda-\mathcal D)f=\alpha u+N_f-\lambda b\delta f-Hw f_X,
 \qquad H(\mathcal D-2/h)u=-D_u+Hw u_X .
\]
By (2), (3) and \(Qu_x=Hdt u_X\), the right side of the second
equation has \(L^1\) norm at most \(HD_* b\sigma^2\). Thus
\(|\langle\rho u\rangle|\le r_2D_* b\sigma^2\).
Using (1), (2) with weights \(1/(1+e)\) and \(1+e\) in
Cauchy–Schwarz gives \(|\langle\rho w f_X\rangle|\le f_g\sigma^2\).
Testing the first flux against \(\rho\) now gives
\[
 \frac{|\langle\widehat B f\rangle|}{b}
 +\frac{|\langle(B-B_m)R_u(f)\rangle|}{b}
 \le B_*\sigma^2,\qquad
 B_*=\frac{2.5b\,b_s}{t_-}+\frac{\alpha r_2D_*}{h_-b}
   +\frac{r_1N_0}{t_-h_-}
   +\frac{r_0\lambda\sqrt{2.5}d_\delta}{\sqrt{t_-}h_-}+\frac{f_g}{b}.
\]
The mean satisfies \(|\langle e\rangle|/b\le(1+1.6t_x/t_-)\sigma^2\)
by \(\langle te\rangle=T\). Positivity of \(\mathcal T^*p_*\)
gives \(\langle Cg^2\rangle\le(35/4)w_0^2\sigma^2\).
The trial-space comparison with its last diagonal separated gives
\(E-E_n\le\langle p_* V\rangle+M^2S_g\sigma^2/(1-MzS_g)\).
This needs positive gaps only below \(n\), since the last coordinate
is kept free when maximizing the lower block. Multiplying by \(h\)
and using \(ha=(1-b)e/b-\delta\) yields
\[
 \begin{gathered}
 (E_n+B_m)\delta\le(1-b)B_l Z+J_*\sigma^2,\qquad
 J_*=B_*+b_m(1+1.6t_x/t_-)+h_+(35/4)w_0^2
       +\frac{h_+ M^2 S_g}{1-MzS_g}.
 \end{gathered}
\]
The [exact cancellation](ODD_RIGIDITY.md#4-exact-cancellation-by-the-bifurcating-family)
is valid at each finite even \(l\) by differentiation of the local
branch. For odd \(l\) both sides vanish by parity. It reads
\[
 B_l-(E_n+B_m)H_l=E_n C_l,\qquad
 C_l=\frac{13\lambda-8}{(\lambda-2)(3\lambda-8)}\langle\eta^3\rangle .
\]
Using (4) in its \(Z\) form gives
\[
 \mathcal A\sigma^2\le C_l Z+(1+b_m/E_n)r,\qquad
 \mathcal A=(1-b_m/E_n)d_0-\frac{J_*}{(1-b)E_n}.                  \tag{5}
\]
The verifier checks \(d_0,\mathcal A>0\) where needed, evaluates
\(C_l\) by the central binomial formula in that proof, and discards
the slab if
\(\mathcal A y>C_l\sqrt{2.5/t_-}+(1+b_m/E_n)4\cdot10^{-6}\)
by (1). Only the first slab survives at every degree.

## 3. Bounding the tilt and resonant coefficient together

On each retained slab \(z\le.02,\ t_->.98,\ \|F\|_2\le1.6\sigma\).
The second transformed flux equation gives
\[
 |U_l|=|\langle U\eta\rangle|\le
       \frac{D_*\sqrt{2l+1}}{\lambda-3}\sigma^2 <.65\sigma^2 .
\]
To control the two parameters without any pointwise lower bound
on \(G\), let \(\Pi\) project onto \(p,\eta\) together.
For \(y=f,v,j\) put \(q_y=\Pi y\). By (1), (3),
\[
        \|q_y\|_\infty\le 9b z\sqrt{2l+4}<.014 .
\]
The Legendre transform inequality for the exponential gives
\[
 R_u(y)\ge y q_y-[(1+q_y)\log(1+q_y)-q_y]
         \ge y q_y-1.015 q_y^2/2 .
\]
The last inequality follows by bounding the second derivative.
Thus \(\langle R_u(y)\rangle\ge .985\|\Pi y\|_2^2/2\).
On either projected direction, writing \(a,b'\) for the
coefficients of \(F,U\), the quadratic form from \(S/(2b^2)\)
with each remainder replaced by its squared argument is
\(15a^2-12ab'+3(b')^2\). This is at least \(3a^2\).
On the \(\eta\) direction retain the stronger bound
\(15Z^2-12 ZU_l\). From \(\langle S\rangle_x\ge .98\langle S\rangle\)
and \(|Z|\le1.6\cdot .02\), we obtain
\[
                 3(s^2+Z^2)+12Z^2\le8.2\sigma^2 .               \tag{6}
\]

For \(\sigma\ge.0004\), (5) implies \(\sigma^2\le D Z\) with
\(D=C_l/(\mathcal A-.0065)\), since
\((1+b_m/E_n)r<.0065\sigma^2\). By (6),
\[
           \sigma\le D\sqrt{8.2/15},\qquad
           \sqrt{s^2+Z^2}\le8.2D/12 ,
\]
the latter by maximizing \(8.2DZ-12Z^2\). For smaller \(\sigma\)
use \(\|F\|_2\le1.6\sigma\) to bound the radius by .00067.
This also covers \(\sigma<.0003\), excluded from the spectral
calculation, by the elementary change of measure in §5 below.
Define the parameter disk radius \(\rho_l\) by

| \(l\) | 16 | 18 | 20 | 22 | 24 | 26 | 28 | all others |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(10^6\rho_l\) | 5400 | 3400 | 2400 | 1800 | 1400 | 1100 | 900 | 750 |

The finite calculation proves throughout
\[
       \sigma<.0058,\qquad \sqrt{s^2+Z^2}<.99999\,\rho_l .         \tag{7}
\]

## 4. Analytic chart on a larger ball

We now use exactly the projected iteration in
[the phase chart, §1](PHASE_CHART.md#1-variables-and-projected-equations)
at both parities. Its variables \(F,U,g,\delta\) agree with ours.
In that reference \(v,j,\kappa\) denote our \(v/b,j/b,k/b\).
In the rest of this proof write \(v_s=v/b,\ j_s=j/b,\ \kappa=k/b\).
In particular the scaled remainders are \(R_s(y)=R_u(by)/b^2\),
and the chart has sources
\[
 \begin{aligned}
 N&=2m R_s(F)+\alpha R_s(v_s),\quad
 B=6m R_s(F)+\alpha R_s(v_s)+\beta R_s(j_s),\\
 D&=2\delta U/h+gU_\theta-B/h,\qquad
 J=N/h-\lambda\delta F/h-gF_\theta .
 \end{aligned}                                                     \tag{8}
\]
The letter \(B\) here is independent of the diagonal kernel of §2.
The scalar output is \(\Gamma=\kappa/b=\log(K/K_n)/b^2\).
Our complex parameter ball is
\[
                     |s|^2+|Z|^2<R^2,\qquad R=.019 .
\]
We detail the self-map bounds to specify the role of the
**chart** function of [the verifier](odd_extend_bounds.py).

### The simple eigenvalue

As in [the chart, §2](PHASE_CHART.md#2-the-simple-eigenvalue) use
\(K_i'=\|e_i^2\|_2\) for the reference modes. By the exact basis
calculation \(K_i'<1.9\) for \(i+3\le201\). Through \(i+3=400\)
one may then use \(12.1>4.5\sqrt{\log1200}\) on the rest.
Beyond 400 the [uniform kernel estimate](EFFECTIVE_EVEN.md#uniform-bounds-on-the-reference-basis)
gives \(4.5\sqrt{\log(3(i+3))}\) and the gap is at least
\(3(i+3)^2/4\). Thus an upper bound \(S\) for
\(\sum_{i\ne n}K_i'/|E_i-E_n|\) uses the finite sum and .044 for
the tail, since by integration by parts the tail is at most
\(6(\sqrt{\log1200}+1/(2\sqrt{\log1200}))/400\).
The verifier checks \(S<.52\).

For \(\|V\|_2\le V_*R,\ V_*=7.6\), complementary elimination on
\(|\tau|\le l/10\) has denominator at least \(.95-V_*RS>0\).
The scalar equation for the shift has right side bounded by \(\tau_* R\)
where
\[
 \tau_*=1.9 V_*\left(1+\frac{V_*RS}{.95-V_*RS}\right),\quad
 \Delta=\frac{\tau_*}{E_n-\tau_*R}.
\]
The strict inequality \(\tau_*R<l/10\) gives one simple root by
Rouché and \(|\delta^+|<\Delta R\) for the update \(\tau/(E_n+\tau)\).
For smooth real inputs this root has index \(n\) by continuation
from zero potential with the same spectral boundary, as in the chart.
All upper bounds here and below allow outward rounding. In particular
the verifier uses its computed upper bound for \(\Delta\) as the
input radius factor.

### Strict inclusion

Use the same Banach space of the chart, with the following norm
bounds, each **multiplied by \(R\)**.

| Input | Factor |
|---|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(F_2=1.17\) |
| \(\|F\|_\infty/\sqrt l\) | \(F_m=2.35\) |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(U_2=3,\ U_m=1.9\) |
| \(\|\sqrt d\,U_\theta\|_\infty\) | \(U_z=6.5\) |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(v_2=3.65,\ j_2=4\) |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(g_m=1.04,\ g_d=.75\) |
| \(|\delta|,\ |\kappa|\) | \(\Delta,\ \kappa_m=.031\) |

Put \(v_m=U_m+3F_m,\ j_m=3F_m+2U_m+\kappa_m\). The exponential
factor and bounds on \(|h|,|1/h|\) are
\[
            e_*=(1-bj_m\sqrt l R)^{-1},\qquad h_*=(1-\Delta R)^{-1}.
\]
Thus \(|R_s(y)|\le e_*|y|^2/2\). With
\(a_*=h_*(e_*F_2+\Delta)\), \(\|a\|_2\le a_*R\). The two-ended
projected inverse gives output factors for \(g\) at most
\(\sqrt{2/3},1/\sqrt3\) times \(a_*+g_m^2 R\). Both fit strictly.
The linear contraction for \(\mathcal T/2-I/6\) gives
\(\|V\|_2/R\le(35/6)a_*+(35/4)g_m^2R<V_*\).
The normalized exponential defining \(t\) is regular since
\(\pi g_m R<.1\), and
\[
            \|t\|_\infty\le t_m=(1-\pi g_m R)^{-1},
 \qquad \|t-1\|_2\le t_d R,\qquad t_d=g_m t_m/\sqrt2
\]
by the first Legendre gap.

In (8), bound \(\|N\|_2/\sqrt l,\ \|D\|_1,\ \|D\|_2/\sqrt l,\
\|J\|_2/l\), in units of \(R^2\), by
\[
 \begin{aligned}
 N_2&=e_*[(2/3)F_2 F_m+\alpha v_2v_m]/2,\\
 B_1&=h_*[2\Delta U_2+e_*(2F_2^2+\alpha v_2^2+\beta j_2^2)/2]+g_dU_z,\\
 B_2&=h_*[2\Delta U_2/\sqrt l+
            e_*(2F_2F_m+\alpha v_2v_m+\beta j_2j_m)/2]+g_dU_z/\sqrt l,\\
 J_2&=h_*[N_2/\sqrt l+\lambda\Delta F_2/l]+g_m F_2 .
 \end{aligned}
\]
The inverse of \(\mathcal D-2\) off degrees 0 and 1 has the same
\(L^1\) to \(L^2\) and \(L^2\) to sup bounds .75 as in the chart,
and \(\theta\)-derivative norm on \(L^2\) at most
\(\sqrt6/4<.62\). Thus \(U_\perp^+\) has \(L^2\), scaled sup and
flux bounds \(u_2=.75B_1,\ u_m=.75B_2,\ u_z=2u_2+3.5B_1\),
respectively in units \(R^2\).
For \(R_l\), the inverse of \(\lambda-\mathcal D\) off degrees
\(0,1,l\), the bounds from \(L^2\) into \(L^2\), scaled sup,
and unscaled \(\theta\)-derivative in \(L^2\) are
\(.5/l,\ 1.3/l,\ .55\). These follow from the two nearest gaps
and the same inverse pointwise sum as in the chart.
Use \(r_*=\alpha h_* /(b(\lambda-2))<.41\).
By [partial fractions](PHASE_CHART.md#3-a-holomorphic-ball-with-an-explicit-radius)
the corresponding bounds for \(F_\perp^+\), **dividing the derivative
by \(l\)**, are, in units \(R^2\),
\[
 \begin{aligned}
 f_2&=r_*(u_2+B_2/(2\sqrt l))+J_2/2,\\
 f_m&=r_*(u_m+\sqrt{2l+1}\,B_2/(\lambda-2)+1.3B_2/\sqrt l)+1.3J_2,\\
 f_a&=r_*\,1.17 B_2/\sqrt l+.55J_2.
 \end{aligned}
\]
In the derivative row the removed \(l\) projection costs nothing by
orthogonality, so \(1.17=.62+.55\) suffices.

For the mean \(c^+\) of \(F^+\) and the degree 0 and 1 source
correction in \(U^+\), use the bounds \(c_f,u_e\) in units \(R^2\),
\[
 c_f=\frac3{l^2\sqrt{2l+1}R}
       +\frac{\Delta/R+(1+\Delta R)1.28g_m^2}{1-b}
       +.29 f_2+\frac{1.28 e_* b F_2^2}2,\qquad
 u_e=(b/\alpha)(N_2\sqrt l+h_* g_m F_2 l).
\]
Here \(4\sqrt d/\pi\) has sup below 1.28, centered \(L^2\) norm
below .29 and \(\eta\) moment bounded by \(3/(l^2\sqrt{2l+1})\).
Write \(e_0=b\lambda/\alpha\in(2,3)\). For the tilt coefficient
\(\xi=b(\lambda-2h)/\alpha\) one has \(|\xi|\le e_0,\ |\xi-3|\le3,\
|3-2\xi|\le3\), by \(|\delta|\le\Delta R<1\) and \(\lambda\ge272\).
The output checks use orthogonality before adding source errors.
For clarity the \(L^2\) bounds on \(F^+,U^+,v_s^+,j_s^+\)
in units \(R\) are respectively
\[
 \begin{aligned}
 &\sqrt{1+(c_f^2+f_2^2)R^2},\\
 &\sqrt{e_0^2+(e_0c_f R)^2+(u_2R)^2}+u_e R,\\
 &\sqrt{9+((3-e_0)c_f R)^2+(3f_2R)^2}+(u_e+u_2)R,\\
 &\sqrt{9+((2e_0-3)c_f R)^2+(3f_2R)^2}+2(u_e+u_2)R+\kappa_m .
 \end{aligned}
\]
For the last row the space norm uses the new \(\kappa\), bounded
above in (9) independently of the output \(j_s\) row.
The \(F^+\) scaled derivative and sup bounds
are \(\sqrt{1+1/l+(f_aR)^2}\) and
\(\sqrt{2+4/l}+(c_f/\sqrt l+f_m)R\).
The \(U^+\) scaled sup and flux bounds are
\((\sqrt3 e_0+(e_0c_f+2u_e)R)/\sqrt l+u_mR\) and
\(\sqrt3(e_0+u_eR)+u_zR\). Here 2 bounds the sup of a unit
\(L^2\) combination of \(1,p\). The verifier checks strict
inclusion in all these rows.

The first mean in the \(\kappa\) update uses the new \(F^+\).
Putting \(E_s(y)=(\exp(by)-1)/b\), we have
\[
 |\langle t E_s(F^+)\rangle|\le m_*R^2,\qquad
 m_*=c_f+t_d F_2+t_m e_* b F_2^2/2 .
\]
The remaining remainders use the old input. Thus the mean identity
and \(25\lambda/[b(\lambda-1)(\lambda+4)]<7.51\) give
\[
 |\kappa^+/b|/R^2\le
 7.51 m_*+t_m e_*(3F_2^2+2v_2^2+j_2^2)/2<100,
 \qquad |\kappa^+|<\kappa_m R .                                   \tag{9}
\]
The latter is checked with the computed upper bound in the middle.

### From the iteration to genuine solutions

The strict uniform inclusion gives a unique fixed point holomorphic
in \(s,Z\) by the disk-metric contraction proof of
[the chart, §3](PHASE_CHART.md#existence-uniqueness-and-analytic-dependence).
In particular \(|\Gamma|\le100R^2\). The omitted equations are recovered
by [analytic continuation, §4](PHASE_CHART.md#4-why-this-chart-describes-genuine-solutions),
which applies to both parities by [the parity argument](PHASE_BELOW.md#1-which-parts-of-the-chart-work-at-both-parities).
Indeed near the seed the tilt and transverse Legendre mode give
independent coordinates \(s,Z\) on the known bifurcation sheet.
All omitted flux equations and the additional identity for
\((U_X/t)_X\) hold on that real open set. Their residuals,
paired with interior test functions, are analytic on the connected
ball and hence vanish everywhere. On real inputs \(t>0,\ H>0\),
the regular two-ended phase inverse gives \(g=O(\sin\theta)\),
and \(Q=Hdt^2\) has simple zeros. Boundedness forces vanishing of
the endpoint fluxes, then division by the simple zeros bootstraps
smoothness exactly as in the chart. This gives a continuous
parametrization with continuous inverse by the indicated integrals.
The mode has index \(n\) by the simple eigenvalue argument, including
the regular mode at affine resonances. These facts use no assumption
on the original size of the bifurcation neighborhood.

## 5. Capture of every competitor

The implication back to the fixed point requires bounds on all
the norm rows, beyond the two projections in (7). Here are the
inequalities implemented by **common**. Write \(s_0=.0058\) just
in this section. For \(\sigma\le s_0\) the Green kernel bound
with \(|T|\le b\sigma^2\) gives
\[
 |Q/(bA)-1|,\ |\delta|\le.94\sigma,\qquad
 Q/(bA),h>.994,\qquad .988<t<1/.988.
\]
This uses no sign of \(T\) and gives the small-\(\sigma\) assertion
used in §3. The calculation of §2 with
\(A_0=\sqrt{2.625+.94^2+2s_0\cdot .94}/.994\)
gives \(W<2,\ \|V\|_2<11.4\sigma<7.6 R\). Therefore
\[
 \|g\|_\infty<1.7\sigma,\quad
 \|g/\sqrt d\|_2<1.2\sigma,\quad
 \|\sqrt d\,U_\theta\|_\infty<17\sigma,\qquad
 \|F,U,v_s,j_s\|_2\ \text{componentwise}\le (1.6,7.4,4.1,9)\sigma .
\]
Use (1)–(3) and \(Qu_x=Hdt u_X\) for the last five estimates.
By the [index argument](PHASE_BELOW.md#2-capture-at-the-shifted-level)
the eigenvalue \(E_n/h\) of the genuine mode equals the root of §4,
so its \(\delta\) satisfies the chart restriction.
Using \(11.4\sigma\) in place of \(7.6R\) in that elimination gives
\(\lambda|\delta|<24\sigma\).

### Controlling pointwise values before linear inversion

Put \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\).
For \((Q\phi_x)_x=L+N\) with flux zero at the endpoints,
integrating from either end and then from the center gives
\[
 \sup|\phi-\phi(0)|
 \le\frac1{.994 b}\max_{\pm}\int_0^1
       (|L(\pm x)|+|N(\pm x)|)\operatorname{arctanh}x\,dx .
\]
For \(\phi=f,u\) the linear parts \(2mf+\alpha v,-2bu\)
have \(L^2_x\) norms at most \(6.43 b\sigma,14.6 b^2\sigma\).
The integral of each linear part with the kernel costs at most
\(\sqrt2\) times its norm, since
\(\|\operatorname{arctanh}\|_{L^2(0,1)}\le1\) by
\(2\operatorname{arctanh}x\le.7-\log(1-x)\).

Each remainder \(N_f,D_u\) has absolute value at most \(10e^M\)
and integral on either half at most \(12 b^2\sigma^2\) by (2).
For the increasing majorant \(\frac12\log(2/(1-x))\) place this
mass against the endpoint at density \(10e^M\) to bound its
weighted integral by
\[
     6 b^2\sigma^2\left[1+\log\frac{20e^M}{12b^2\sigma^2}\right].
\]
This rearrangement follows by subtracting the value of the kernel
at the left edge of that endpoint interval. Using
\(\|\phi\|_\infty\le\|\phi\|_{1,x}+2\sup|\phi-\phi(0)|\)
the resulting nonlinear contribution is at most
\((.022+.001M)\sigma\). Here \(u(1+\log(2/u^2))\) increases
up to \(u=.0124s_0\). We get
\[
 \|f\|_\infty\le(19+.001M)\sigma,\qquad
 \|u\|_\infty\le(.65+.001M)\sigma,\qquad
 M\le(59+.005M)\sigma .
\]
Thus \(M<.35,\ 1+e>.65\) and \(|R_s(y)|\le.75|y|^2\) for the
three inputs. From (2) and \(l^2 b>3\) we obtain
\(\|F_\theta\|_2<2l\sigma\).

Put \(M_0=\max(\sigma,\|F\|_\infty,\|U\|_\infty)\), so that
\(\|v_s\|_\infty\le4M_0,\ \|j_s\|_\infty\le5.01M_0\).
Inserting the preceding bounds in (8) gives
\[
 \|D\|_2\le44\sigma M_0+25\sigma^2,\qquad
 \|J\|_2\le19\sigma M_0+(39+3.4l)\sigma^2.
\]
Projecting onto the first two degrees for \(U\), and \(0,1,l\)
for \(F\), then using the same complementary inverses as in §4,
\[
 \begin{aligned}
 \|U\|_\infty&\le14.8\sigma+.75\|D\|_2,\\
 \|F\|_\infty&\le1.6\sqrt{2l+5}\,\sigma+.46\|D\|_2+
                                    1.3\|J\|_2/\sqrt l .
 \end{aligned}
\]
Indeed the coefficient for \(D\) in the second row is at most
\(.41(.75+\sqrt{2l+1}/(\lambda-2)+1.3/\sqrt l)<.46\).
Consequently
\[
 M_0\le4\sqrt l\,\sigma+33\sigma M_0+12\sqrt l\,\sigma^2
                    <5.2\sqrt l\,\sigma ,
\]
where the last bound follows by moving \(33\sigma M_0\) to the left.
Every row of §4 is now strictly satisfied since \(\sigma<.0058\)
and \(|\kappa|\le7.5 b\sigma^2\). The fixed point uniqueness
therefore captures **all** profiles at the stated angular levels.
In particular no chart point with real parameter radius \(\rho_l\)
can have \(K\ge K_n\exp(-r b^2)\), by (7).

## 6. Hessian and transition counts

### A two-variable Taylor certificate

Write \(P_j\) here for the degree \(j\) homogeneous term of \(\Gamma\).
The [jet calculator](odd_extend_jets.py) evaluates each such term
on lines
\[
              (\sqrt3 s,\sqrt{2l+1}\, Z)=(a y,y)
\]
for integer \(a\). This normalization gives rational polynomial
recursions. At order \(j\) in \(y\) follow
[the one-variable recursion](PHASE_CHART.md#polynomial-recursion)
with the following changes.

* Use all degrees in \(X\). In the equation for \(U_j\) solve
  for degrees at least two, projecting away \(1,X\). The
  solvability condition at \(X\) is checked exactly.
* In the equation for \((\lambda-\mathcal D)F_j\), denote by
  \(L_j\) the right side before inserting the mean and \(X\)
  coefficient of \(U_j\). The \(X\) coefficient of \(U_j\) is
  \[
        (b/\alpha)\left((\lambda-2)a\,\mathbf1_{j=1}
                                  -3\langle X L_j\rangle\right).
  \]
  This enforces the prescribed tilt. The Legendre coefficient at
  degree \(l\) of \(F_j\) is one for \(j=1\), zero otherwise
  in the conventional basis. The solvability equation at that
  degree is also checked exactly.
* For \(t_X/t\) solve the phase equation with \(d\partial_X-3X\)
  on all polynomials, matching descending powers down to \(X\).
  The constant residual determines the compatibility constant.
  The Jacobi equation with reference polynomial \(P_l'''\) (here
  \(P_l\) again denotes the Legendre polynomial) yields the
  shift, hence \(\delta_j\) and the mean of \(F_j\). Recover
  the mean of \(U_j\), normalize \(t\), use the mean identity
  for \(\kappa_j\) and check the remaining constant flux equation.

This determines the degree-\(j\) polynomial in \(a\) giving the
line coefficient of \(y^j\). For even \(l\), reflection makes it
even in \(a\), so use the nodes \(a^2\) for
\(a=0,\ldots,\lfloor D/2\rfloor\) through truncation degree \(D\).
For odd \(l\) use \(a=0,\ldots,D\). Polynomial interpolation
and the two square-root scale factors then give every coefficient
of the bivariate polynomial.

From (9), for complex \(x=(s,Z)\), Cauchy on lines through zero gives
\[
                |P_j(x)|\le100 R^{2-j}\|x\|^j .
\]
For \(\|x\|\le\rho_l\) apply Cauchy to the polynomial in any
unit real direction with radius \(\rho_l/j\), using
\((1+1/j)^j<3\). This gives
\[
             \|D^2P_j(x)\|\le600 j^2(\rho_l/R)^{j-2}.
\]
The calculator sums this majorant for all \(j>D\) and chooses
the first \(D\) with tail below one. For \(3\le j\le D\)
it uses \(j(j-1)\rho_l^{j-2}\) times the sum of absolute
coefficients in the normalized \(s,Z\) coordinates, by the product
rule in any unit direction. For \(j=2\) use the exact two diagonal
entries and the absolute off-diagonal contribution. This gives,
at **every** real point of the closed disk,
\[
                  -35I<D^2\Gamma<-8I .                            \tag{10}
\]
The linear coefficient in \(s\) vanishes. That in \(Z\) is
positive for even \(l\) and zero for odd \(l\).

### Angular levels

The boundary lies strictly below \(\Gamma=-10^{-9}\) by §5.
The seed has \(\Gamma=0\), so (10) gives one interior maximum.
For odd \(l\) it is the seed. For even \(l\) it lies on
\(s=0,\ Z>0\) by the linear term, strict concavity and reflection
\((s,Z)\mapsto(-s,Z)\). In particular the unique maximizing
profile then has even \(G\) in the volume variable.
Each ray from the maximum meets each lower level through the
stated cutoff once and transversely. Hence one obtains a disk
with strictly convex completed ovals, exhausting the order at
these levels.

The [monotone affine family](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
meets an oval below \(K_n\) twice. Both intersections are
transverse by the derivative on that family. Indeed its
parameters \(s,Z\) are smooth integrals of the smooth profiles,
and the angular derivative along the affine family is nonzero.
The local signed coordinate is the transverse amplitude
\(G'''(-1)/G(-1)\) of [local bifurcation](BIFURCATION.md).
The chart is locally open in the additional sheet at these
points, for example by continuity, injectivity and invariance
of domain in its two local coordinates. Thus deleting the two
intersections leaves one open arc per sign. At odd \(n\) the
only affine profile with \(K\ge K_n\) is the seed, on the boundary
of the smaller disk over those levels. Removing it leaves a
connected region with negative sign by the variation at
\(Z>0,\ s=0\), since \(P_l'''(-1)<0\). This proves the angular
counts in [the first table](PHASE_COUNTS.md#counts-at-a-fixed-angular-constant)
with our cutoff. In particular every non-affine profile in
the disk belongs to a signed component whose closure meets Kerr.

### Ratio levels

To justify the [second table](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
we need exactly two nondegenerate extrema of the log slope ratio
\(\mathfrak r=\log(k_R/k_L)\) on each completed oval.
From the [slope identities](PHASE_COUNTS.md#curvature-estimate-for-the-log-ratio)
put \(T_s=\langle t E_s(F)\rangle,\ I_s=\langle xt E_s(F)\rangle\),
so \(k_{R,L}/(2b)=1-(1-b)(T_s\pm I_s)\).
Throughout the complex ball \(\|x-X\|_\infty\le t_dR\) by integration
from the two ends. Hence
\[
 |T_s|\le m_*R^2,\quad |I_s-s/\sqrt3|\le I_* R^2,\qquad
 I_*=(1+t_m)t_d F_2+(1+t_dR)t_m e_* b F_2^2/2 .
\]
Put \(L_*=1/\sqrt3+(m_*+I_*)R\). Both normalized slopes differ
from one by at most \(L_*R<1\), so
\[
 |\mathfrak r+2(1-b)s/\sqrt3|
        \le (2I_*+L_*^2/(1-L_*R))R^2 .
\]
The expression on the left vanishes to second order by the
linearization. Cauchy on lines with limiting radius \(R-.0054\)
now gives on the captured disk
\[
             \|D^2\mathfrak r\|<20,\qquad
             \|\nabla\mathfrak r\|
                   \ge 2(1-b)/\sqrt3-20\cdot.0054>1 .
\]
By (10) the angular gradient norm is at most \(35\cdot.0108\).
Thus the oval normal turns at speed at least
\(8/(35\cdot.0108)>20\) in arclength, faster than the gradient
of the ratio turns. Their relative angle increases strictly
through one turn since the second field has zero winding in
the disk. Alignment and anti-alignment occur once each,
transversely. Reflection interchanges the extrema. The signs
and equalities now follow from the [all-order transverse sign
formula](AFFINE_SIGN.md) exactly as in the counting proof.

## 7. Certified odd maxima and replay

For odd \(n\) in the finite range put
\[
 d_0=10^{-10}\lfloor10^{10}\sqrt{2l+1}\rfloor,\quad
 \gamma(y)=\Gamma(0,y/\sqrt{2l+1}),\qquad
 M_n=K_n\exp\left(b^2\max_{0\le y\le d_0\rho_l}\gamma(y)\right).
\]
The interval contains the maximizer strictly inside by (7).
The axial series in [the peak calculator](odd_maximum.py) gives
the coefficients of \(\gamma\) and the bivariate recursion checks
the same coefficients through its truncation. For a truncation
\(P_D\) at any test point \(y\) in the interval, use (9) and set
\[
 q=y/(R d_0),\qquad e_0=100R^2q^{D+1}/(1-q),\qquad
 e_1=(100R/d_0)q^D(D+1-Dq)/(1-q)^2 .
\]
These bound the value and derivative errors. The tangent quadratic
from (10) gives the enclosure
\[
 P_D(y)-e_0\le b^{-2}\log(M_n/K_n)\le
 P_D(y)+e_0+\frac{2l+1}{16}(|P_D'(y)|+e_1)^2 .
\]
It is valid independently of how the test point is selected.
Bisecting by the sign of \(P_D'\) gives convergent bounds since the
derivatives converge uniformly and the true derivative decreases
strictly through zero in the interior. Degree four suffices for
the stated strict gain bounds.

The [verification script](odd_extend_verify.py) uses integer,
rational and polynomial arithmetic with Python and python-flint.
Its square roots and any shortened fractions are bounded by outward
rounding. The reference polynomial and moment checks are imported
directly from the earlier verifiers. The separate example with
decimal output uses Arb only to display the rational enclosures.

~~~sh
python3 -B verify_medium_phase.py
python3 -B odd_extend_verify.py --jobs 4 --record /tmp/pc3461-replay-new.txt
cmp /tmp/pc3461-replay-new.txt odd_extend_table.txt
python3 -B odd_extend_jets.py 13 15 195 --degree 7
~~~

Use a new path for the optional record file. In
[the archived table](odd_extend_table.txt) each row contains
\(l,D,10^6\rho_l\), lower and upper bounds on eigenvalues of
\(-10^4D^2\Gamma\), then lower and upper bounds on
\(10^5l^9\log(M_n/K_n)\) (zeros at even orders).
The [replay summary](odd_extend_replay.txt) records the table digest.
An [independent check](detach_finite_jets.py) with SymPy and
python-flint compares the even-order quadratic terms and the
odd-order linear terms with earlier volume-coordinate formulas.
