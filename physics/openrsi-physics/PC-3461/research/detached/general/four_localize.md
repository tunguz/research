# A two-end enclosure and a test at singular matches

The bounds here apply to **unknown regular solutions**. No assumption of
attachment, a smooth matching equation or proximity to a computed graph
enters the first bound. It applies at every order. For the modified
comparison \(F_1\), Sections 2–3 give additional tests which include
singular points with indefinite matching Hessian.

## 1. The two-end enclosure

Use the [shooting coordinates](../../../UNIFORM_SHOT.md) at **either**
end in its own unit inward slope. Put
\[
 g=G(0),\quad p=P(0),\quad D=\frac K{2gp},\quad
 w=p+D,\quad q=D/w,\quad d=G_{xx}(0)=D-2(1-g)(p-g).
\]
Let \(m\in(1/3,1/2)\) be the upper homogeneous root, with
\(K=F(m)\) for \(F(z)=8z^3(1-z)^2(1-2z)\).
Every complete non-affine profile at \(K>0\) satisfies
\[
\boxed{
\begin{array}{rl}
 0<g\le3/4:&\displaystyle \frac58<\frac{w}{(1-g)^2}<\frac{41}{16},\\[3pt]
 3/4<g<1:&\displaystyle w<\max\left(\frac18,\frac{41}{16}(1-g)^2\right),\\[3pt]
 d>0:& w<25/16,\quad p<2m(1-m)<1/2,\\
 d<0:& g<m,\quad D<17/32.
\end{array}}
\tag{1}
\]
At order four the two ends have opposite signs of \(d\).
Thus one can always start at \(d<0\), which gives \(p>g\) and
\(g<m<1/2\). Alternatively the
[central flux choice](../order_three/reversal.md) guarantees \(g<3/4\)
regardless of the sign. At either such choice the ratio of the upper
and lower bounds on \(w\) is \(41/10\), uniformly down to \(K=0\).
In particular
\[
 \frac{25}{32}g(1-g)^4 q(1-q)
 < K < \frac{1681}{128}g(1-g)^4 q(1-q) .
\]
This also gives a direct restriction on the possibly very small factors
\(g,q,1-q\) at prescribed \(K\). The interval cover does not put all
remaining points on a certified graph of the [patch proof](four_patch.md).

### Proof by an exhaustive interval cover

The [verifier](four_localize.cpp) starts with the single closed box
\([0,1]^2\times[0,48]\) in \((g,q,w)\). The
[axis inequalities](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
and the [energy bound](../../../FIXED_AXIS.md#2-locating-the-high-orders)
give the necessary tests
\[
 K=2g q(1-q)w^2<32/729,\qquad 8g^2p\le1,\qquad
 g/2+3p/16+D/48\le1.
\]
In particular \(w<48\). The interval part proves the two bounds on
\(w\) as a function of \(g\), the extra bound on \(w\) for \(d>0\),
the bound on \(D\) for \(d<0\), and
\[
  d>0,\quad g<1/8\quad\Longrightarrow\quad p<4/9 .
\]
A retained leaf must already imply these bounds using outward
intervals. The code tests each possible sign of \(d\),
which is nonzero on a non-affine match. A box meeting \(d=0\) poses
no problem for the divided flow.

All remaining exclusions are by finite forward integration. Use
\(dx/ds=\sqrt Q\) and the variables
\[
 (G,A,r,u,v)=(G,G_s,Q_x/\sqrt Q,QG_{xx}/d,-Q^{3/2}W/d).
\]
We reuse the [validated initial Taylor series and integration](../positive_orders/README.md#3-interval-cover-and-arithmetic)
with both tilts zero, the three input columns and zero additional
tangent. Degrees 12 and 22 initialize at \(r=32\). The degree-14
flow enclosures include their tails by the same majorants as in the
[order-zero proof](../zero_interval.md#cover-and-arithmetic).
At any accepted sample we require
\[
 0<G<1,\qquad H=GP=G(2G(1-G)+rA+d u)-A^2>0,\qquad 8GH\le1 .
\]
An integration step enclosing a finite state remains in the interior
of a putative regular solution since \(r\) diverges at its right end.

One more exclusion uses the
[early right cap](../order_two/neg_low_phase.md#earlier-entry-into-the-terminal-cap).
Write \(b=-r,\ B=2+b^2/2-6G,\ X=2-b^2/4\). The test applies
if \(b\ge 2.83\), or if \(b\ge b_0,\ B\ge kX\) for some
\[
 (b_0,k)\in\{(1,11/16),(9/8,2/3),(2,5/8)\}.
\]
The barrier argument there uses the regular right endpoint limit
\(-bv/u\to10/3\) and the scalar differential equation for the ratio.
Both hold at every order, for either sign. Thus \(u\ne0\) and
\(2<-bv/u<6\) are necessary. The code excludes a leaf only if
**both** signs of \(u\) fail. It does not count oscillations.

All numerical step choices are proposals. An inconclusive test,
a width limit, or a failed enclosure triggers subdivision. Centers
and radii are dyadic, bisection includes both endpoints and the
program asserts exact coverage and a depth limit of 36. Its leaf
count is checked against the number of splits. The proof is
computer-assisted outside Lean.

From the problem directory, run Python with SymPy and clang++ available.

~~~sh
python3 -B research/detached/general/four_localize.py
~~~

The replay gave 55,128 splits and 55,129 leaves, with maximum depth
32 and 2,088,241 enclosed samples. Of the leaves, 7,306 failed the
initial bounds, 9,041 the warp test, 10,052 the energy or positivity
test, and 23,948 the cap test. The remaining 4,782 pass the interval
part of the enclosure.
These are counts of parameter boxes, with no inference about the
number of matches they contain.

### The angular restrictions

Set \(p_m=2m(1-m)\in(4/9,1/2)\). By the
[strict potential bound](moment_obstruction.md#1-two-necessary-equations-with-an-adaptive-choice-of-axis),
\(g^2p<m^2p_m\). In particular \(g\ge m\) implies \(p<p_m\).
Write \(f(z)=z(1-z)(p_m-z)\), so \(4p_m f(m)=K\).
On \([0,p_m]\), \(f''(z)=6z-2(1+p_m)<0\), and
\(f'(m)=m^2(4m-3)<0\). Also
\[
 f(1/8)>\tfrac18\tfrac78(4/9-1/8)>2/81\ge K/(4p_m)=f(m).
\]

* For \(d>0\), suppose \(p\ge p_m\). Then \(1/8\le g<m\) by
  the interval result and the potential bound. Consequently
  \(K>4gp(1-g)(p-g)\ge4p_m f(g)\ge K\) by concavity.
* For \(d<0\), suppose \(g\ge m\). Then \(m\le g<p<p_m\) and
  \(K<4gp(1-g)(p-g)<4p_m f(g)\le K\) by monotonicity.

For \(d<0\) one also has \(D<(1-g)^3/2\) if \(g\ge1/3\) or
\(g\le1-2m\). Indeed a violation implies
\(p>g+(1-g)^2/4=(1+g)^2/4\), so \(K>F((1-g)/2)\).
For \(g\le1-2m\) this contradicts the decrease of \(F\) on
\([m,1/2]\). For \(1/3\le g<m\) use instead
\[
 F((1-g)/2)-F(g)=g(1-g)^2(3g-1)^2(7g+1)/4\ge0,\qquad
 F(g)>F(m).
\]

## 2. A supporting field at singular points

Normalize the sum of the inward slopes to one and write them as
\(a=1-h,h\), with length \(\ell\). Put
\[
 T=\tfrac23\log K,\quad U=\log(G^2P),\quad \Delta=U_L-U_R,\qquad
 F_1=T-\Phi(\ell,h),\quad
 \Phi=\tfrac23(\sqrt2\log K_{\rm aff}+\log(ah)).
\]
At a smooth stationary point the
[supporting field](structural_slope.md#1-the-two-variables-and-the-maximizing-tangent)
\(Y\) satisfies
\[
 d\ell(Y)=1,\quad dh(Y)=0,\quad dT(Y)=\Phi_\ell>0,\quad
 d\Delta(Y)=\Phi_h .                                            \tag{2}
\]
**At a singular matching point with indefinite angle Hessian, any local
maximum of \(F_1\) also requires a field (2).** Here \(Y\) is a
solution of the linearized equations regular at both ends. It need
not be the velocity of a curve of exact matches. The stronger matrix
test below constrains the same field on all three variations.

For the proof, temporarily return to unit left slope and denote its
length and right slope by \(L,\kappa\), so
\(h=\kappa/(1+\kappa),\ \ell=L/(1+\kappa)\). Use the
[two-cap identity](../../../ADS_ISOLAS.md#1-the-rank-equations)
on the entire shooting space near a regular solution, allowing
nonzero right angle \(\theta\). In its notation
\[
 (1+A)\,dU_L=d\Delta+\tan\theta\,dH+\tfrac32 Z\,dT,\qquad
 A=(\kappa\cos\theta)^{-1},\quad H=2\sqrt3\,h_R+4\theta ,
\]
where \(h_R=-\tfrac12\log P_R\) at a match. At
\(\theta=d\theta=0\), the triple \((T,\Delta,H)\) is a local
coordinate system. Indeed a kernel vector would fix both cap values
of \(U\) by the displayed formula and also fix \(T,H,\tan\theta\),
contradicting the cap immersion unless it is zero.

In these coordinates set \(\Psi=U_L\), and use subscripts for partial
derivatives. Put \(M=(\Psi_T-1,\Psi_\Delta)\), with rows ordered as
\((\ell,h)\). Then
\[
 \Psi_H=\frac{\tan\theta}{1+A},\qquad
 M=(\ell,h)\ \text{on matches},\qquad
 DM=(d\ell,dh)\ \text{at a singular match}.
\]
The last equality follows by differentiating the cap coefficients,
since \(d\theta=0\) and at \(\theta=0\) one has
\(3Z/[2(1+A)]=1+\ell,\ 1/(1+A)=h\).
Thus the exact constraint is \(\Psi_H=0\), and the objective extends
to the ambient function \(f=T-\Phi(M)\).

At the point in question \(D\Psi_H=0\) and
\(Q_2=D^2\Psi_H=h D^2\theta\) is indefinite. Every regular null
direction of this quadratic form is tangent to a two-sided curve
of matches. For a null vector \(v\) with \(Q_2[v,\cdot]\ne0\),
substitute a displacement \(s(v+t w)\) in the constraint and divide
by \(s^2\). Choose \(Q_2[v,w]\ne0\) and solve for \(t=t(s)\) by the
implicit function theorem. These null vectors span by diagonalization
and are dense in the null cone. The maximum therefore gives \(df=0\)
and \(D^2f[v,v]\le0\) on the whole null cone.

There is a real \(\rho\) such that \(D^2 f-\rho Q_2\preceq0\).
To see this choose any \(v_+,v_-\) normalized to quadratic values
\(1,-1\). Rotate the pair by a two-dimensional orthogonal matrix
until the first vector is null. The second is then null by invariance
of the sum of their values. Consequently the sum of their original
\(D^2 f\) values is nonpositive as well. This orders all quotients
\(D^2 f[v,v]/Q_2[v,v]\) on the positive side below all such quotients
on the negative side. Choose \(\rho\) between them.

Now \(Y=(\Phi_\ell,\Phi_h,\rho)\) in these three coordinates obeys
\[
 \boxed{\quad D^2\Psi\,Y=e_T,\qquad
 D^3\Psi[Y,v,v]\ \ge -D^2\Phi[DMv,DMv]\quad
 \text{for all }v\in\mathbb R^3 .\quad}                          \tag{3}
\]
The first equation follows from \(df=0,\ D\Psi_H=0\), and gives
(2). The second is the matrix inequality just proved. By the
[strict slope Hessian bound](four_analytic.md#curvature), the right
side is positive whenever \(DMv\ne0\). In particular the choice
\(v=Y\) requires \(D^3\Psi[Y,Y,Y]\ge-\Phi_{\ell\ell}>0\).
All three first variations are regular to first order because
\(d\theta=0\). This argument leaves the singular case of a
semidefinite angle Hessian separate, including a zero Hessian.

## 3. A slope threshold for the sign of the variation flux

Reflect if necessary to have \(h\ge1/2\) at the profile. The
following test applies whenever (2) is necessary. Let \(h_*\)
be the unique root in \((2/3,3/4)\) of
\[
 \sqrt2(1-h)(3-4h)=(2h-1)^2(3h-1).
\]
The left side decreases and the right side increases there.
Exact squaring places \(678/1000<h_*<679/1000\).

Scale (2) by \(1/\Phi_\ell\) and use a dot for this variation,
so \(\dot T=1\). Then for \(h\ge h_*\) it is necessary that
\[
 \boxed{\dot U_L<0,\qquad \dot U_R>1+\ell,\qquad
        \mathcal F(x)>0\quad\text{on the entire interval}.}
 \tag{4}
\]
Here \(\mathcal F\) is the [first variation flux](../../../ADS_VARIATION.md#pointwise-first-variation).
The endpoint law gives \(\dot U_L=1+\ell+h\Phi_h/\Phi_\ell\),
\(\dot U_R=1+\ell-a\Phi_h/\Phi_\ell\). With
\(P_*=\log K_{\rm aff}\), the sign of \(\dot U_L\) is that of
\[
 S-\frac{2h-1}{\sqrt2\,a},\qquad S=(1+\ell)P_{*,\ell}+hP_{*,h},
\]
since \(P_{*,\ell}>0\). The [six factors](four_analytic.md) give
\[
 S=\tfrac32\left(\frac1{\ell-1/2}+\frac2{\ell+b}+
                  \frac1{\ell+c}-\frac4\ell\right),\qquad
 b=3h-2,\quad c=(3h-1)/2.
\]
For \(h\ge2/3\), the expression
\[
 \tfrac23\ell(\ell-1/2) S
   =\tfrac12-2b\frac{\ell-1/2}{\ell+b}
                -c\frac{\ell-1/2}{\ell+c}
\]
strictly decreases with \(\ell\). Therefore either \(S\le0\)
or it is strictly less than its value at the excluded endpoint
\(\ell=3h-1\), namely \((3-4h)/[(2h-1)(3h-1)]\). This proves the
first sign and the second follows from the endpoint law.
Finally in a fixed-interval gauge
\(\mathcal F(0)=-k_L\dot U_L>0\) and
\(\mathcal F_x=3J/2>0\), where \(k_L>0\) is the rescaled left
slope and \(J=K/(GP^2)>0\). These formulas hold for regular
linearized fields.

Conditions (2)–(4) exclude a candidate if its permissible fields
fail the corresponding tests. Their failure has not been proved
throughout (1). In particular this does not settle order-four
connectivity or exclude every possible interior maximum.
