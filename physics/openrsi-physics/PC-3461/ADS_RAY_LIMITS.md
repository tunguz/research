# Eventual regularity and exact limiting tests on every shooting ray

Keep the [ordered shooting convention](ADS_RAYS.md). Prescribe the two
positive first-axis ratios \(L=P(0)/G(0),\ J=K/(G(0)P(0)^2)\).
The remaining parameter \(g=G(0)\) determines \(K=g^3L^2J\).
The results here allow the whole range of \(K\) on this ray.

**Theorem.** For **each** fixed \(L,J>0\), there is an order \(N(L,J)\)
such that for every \(n\ge N(L,J)\) the number of order-\(n\)
profiles on the ray is one and the same **positive odd integer**.
All of them are non-affine. All are regular points of projection of
the order-\(n\) space to the \((L,J)\) quadrant. In particular each
locally admits a unique real analytic parametrization by these two
ratios. The assertion is pointwise in the chosen ray. It does not
give a uniform cutoff in a neighborhood of every ray.

Here are the limiting tests for the integer. They also give the
leading asymptotics of **all** the individual \(g\)'s as \(n\to\infty\).
Write \(K_*=32/729\). For any limit in \(0<K<K_*\) put
\[
 K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad
 \gamma=\sqrt{3m-1},\quad \omega=\tfrac12\sqrt{25-35m},
 \quad d=\pi\gamma/\omega.
\]

* At an incoming regular half-line tending to \(r=2\gamma\)
  the test is a **one-variable** restriction of the analytic function
  \(\Phi\) in [the band analysis](TAIL_BANDS.md). For each side
  of a root \(g_0\) of multiplicity \(j\) on which this function
  is negative there is one profile, with
  \[
             |g-g_0|\sim c e^{-(n+1)d/j},\qquad c>0. \tag{1}
  \]
  The \(d\) in this formula is evaluated at \(g_0\). Only finitely
  many roots contribute. The precise domains and test are in
  section 2.
* The possible limit at the other sign \(r=-2\gamma\) is present
  precisely on the explicit family of rays
  \[
      L=\frac{(1-m)^2}{1-2m},\qquad
      J=\frac{8m^3}{(1-m)^2},\qquad 1/3<m<1/2. \tag{2}
  \]
  Here there is one profile near \(g_d=1-2m\), with
  \[
                    g_d-g\sim c e^{-2(n+1)d},\qquad c>0. \tag{3}
  \]
* The possible limit at \(K=K_*\) is present precisely at
  \((L,J)=(4/3,2/3)\). There is one profile near \(g=1/3\).
  For \(l=n+3,\ b=10/(3l(l+1)-8)\) it satisfies
  \[
   \log(K_*/K)\sim 5D_0^2 b^2,\qquad
   D_0=\left(\frac1\pi\int_0^\pi(1-\tfrac13\cos v)^{-1/2}\,dv\right)^2 .
   \tag{4}
  \]
  Its limiting tilt in the bounded-deficit problem is \(-1/3\).

These contributions add. The theorem does not compute the number
of negative sides of the first test or assert uniqueness of the
profile on a ray. We use the long-passage theorems cited below.
The [algebra checks](verify_ads_ray_limits.py) concern the special
rays, the variation and the constants.

## 1. Compactness on rays independently of the order

In the notation of [the fixed-\(K\) tail calculation](FIXED_K_TAIL.md)
use \(ds=dx/q,\ q=\sqrt Q,\ r=Q_x/q,\ F=\log G,\ U=\log(G^2P)\),
\(v=F_s,\ p=U_s,\ Z=p^2-3pv+3v^2\). Thus \(p\) in this note denotes
a velocity. Use \(L(x),J(x)\) for the two ratios in the interior.

There is a uniform lower bound on \(g\) for solutions of **all**
orders as \((L,J)\) varies in any compact subset of the quadrant.
To prove it, suppose \(g\to0\). The regular left germ in unit slope
has a continuous limit after subtracting \(\log g\) from both
\(\log G\) and \(\log P\). Indeed the normalized sources are analytic
up to \(g=0\) since \(K/g^3=L^2J\), so the same contraction and
continuation as in [MATCHING.md](MATCHING.md) apply. There \(Q=x(1-x)\)
on \(0<x<1\) in the limit. The normalized logs remain regular on
every compact subinterval of this open interval. In fact the energy
\[
        rp=Z+6G+L(x)+J(x)-4
\]
bounds both velocities wherever \(r\) is bounded, also for the
limiting normalized system. This gives continuation on each such
subinterval and continuous dependence through the first crossing
of \(r=-N\) for any fixed large \(N\). Until that crossing \(G\)
is uniformly small. Subsequently \(r<-N\) by
\(r_s=6G-2-r^2/2,\ G<1\). Hence the whole
[Liouville potential](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\[
                 35G/2-5/2-35r^2/16
\]
is strictly negative. A nonzero regular mode is impossible by
integration by parts in \(s\), since the transformed mode and its
derivative vanish at the two ends. This contradiction includes
affine resonances.

Thus along any sequence on the fixed ray with \(n\to\infty\) we
can pass to a subsequence with positive limiting \(g,K\). The case
\(K\to K_*\) requires the critical pair of section 5 by the
[near-extremal endpoint convergence](NEAR_EXTREMAL_LIMIT.md).
For an interior limit of \(K\), the
[long-interval classification](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
implies one of two possibilities at the first axis.

* There is one long side and \(r\) tends to \(2\gamma\) on the
  limiting first-axis half-line.
* The first-axis half-line tends to \(-2\gamma\). This includes
  the possibility of two long sides. The limiting profile must
  be the particular affine one in (6) of that proof,
  \[
          Q=x(1-\gamma^2x)^2,\qquad G=1-2m+\gamma^4 x.
          \tag{5}
  \]
  Here \(p=P(0)\) in the jet convention of [ADS_RAYS.md](ADS_RAYS.md)
  would be \((1-m)^2\). This gives (2). On that curve the value
  of \(m\) is unique by strict increase of \(L\).

In either case the limiting first-axis state and its orientation
are determined by \(g,L,J\) by germ uniqueness.

## 2. The positive half-line test

Suppose \(g_0\) is a subsequential limit of the first type. Restrict
the analytic charts of [TAIL_BANDS.md, Section 1](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
to
\[
             (K,A)=(g^3L^2J,(\log g,\log(gL))).
\]
Use the positive extreme in that result, with a compact angular
band containing the limiting \(K\) in its interior. The ratio
\(\log(k_R/k_L)-(n+1)d\) stays bounded along a one-long-side
sequence of this orientation by (5) of [FIXED_K_TAIL.md](FIXED_K_TAIL.md).
One may enlarge the extreme region by any fixed amount. Locally
near \(g_0\) all the intersections for large \(n\) therefore have
the exact test
\[
           \phi(g)+e^{-(n+1)d(g)}c_n(g)=0,\qquad
       c_n\longrightarrow c_\infty>0\quad\text{in }C^1. \tag{6}
\]
Here \(\phi\) is the restriction of \(\Phi\). To see the local
inclusion explicitly, any failure on shrinking neighborhoods would
give a sequence converging to the very same initial data, hence to
the same half-line. The incoming cut would converge to the chosen
cut on this half-line, and the other cut to the regular affine end.
The small long-passage boundary problem, including the order phase
condition, then applies by its uniqueness and compactness arguments.
Conversely the zeros on the matching neighborhood give actual
profiles by the same result. This test may equivalently be applied
on the boxes around the compact positive extreme in the band proof.
A restriction identically zero contributes nothing because \(c_n>0\).

We have \(\phi(g_0)=0\), and \(\phi\) cannot be identically zero
there since actual solutions on the fixed ray tend to the point.
The root is isolated. If
\(\phi(g)=A(g-g_0)^j(1+O(g-g_0))\), \(A\ne0\), all nearby zeros
of (6) have \(|g-g_0|\le C e^{-c n}\), by positivity of \(d\)
on a smaller interval. Thus \((n+1)(d(g)-d(g_0))=o(1)\).
Rescale \(g-g_0=e^{-(n+1)d(g_0)/j}z\) and divide (6) by
\(e^{-(n+1)d(g_0)}\). Every zero has \(z\) in a compact annulus
and the rescaled functions converge in \(C^1\) there to
\(A z^j+c_\infty(g_0)\). Its real zeros are simple and correspond
exactly to the negative sides specified in (1). This proves (1)
with \(c=(c_\infty(g_0)/|A|)^{1/j}\), and gives regularity of
the ray projection by the analytic implicit function theorem.
In particular even a multiple limiting zero causes no critical
point on the fixed ray for large orders.

## 3. Crossing the affine double-end curve

Fix (2) and use (5) as reference in this section. All constants
\(\gamma,\omega,m\) in the estimates are those of the reference.
Write \(\eta=\log(g/g_d)\), so \(K=K_d e^{3\eta}\).
In the analytic energy coordinates \((r,p,\Gamma)\) of
[the tail proof](FIXED_K_TAIL.md#one-long-side-or-two),
\[
 \Gamma=(q^2 G_{xx}/G,q^3W),\qquad
 r_s=6G-2-r^2/2,\quad p_s=rp/2-Z,\quad
 \Gamma_s=M\Gamma,\quad
 M=\begin{pmatrix}r-v&1\\-10G&-3r/2\end{pmatrix}. \tag{7}
\]
They are regular near \(p=\Gamma=0\) and bounded \(r\), including
on the finite continuations below, since the coordinate determinant
there is \((6-8m)(6-8m+2\gamma^2)>0\).
At \(p=\Gamma=0\) one has \(G=m,\ v=0\) for every \(r\) at the
reference \(K\), with the corresponding upper root for nearby \(K\).
In particular \(Z=O((|p|+|\Gamma|)^2)\). At \(r=-2\gamma\) the
constant matrix \(M_-\) has eigenvalues \(\gamma/2\pm i\omega\).

Choose a fixed large \(s_0\) and write \(t=s-s_0\). Use subscripts
\(*\) for the reference orbit. Explicitly \(q_*=\sqrt{x}(1-\gamma^2x)\)
and \(\sqrt{x}=\gamma^{-1}\tanh(\gamma s/2)\). Thus as \(t\to\infty\)
\[
 r_*=-2\gamma+O(e^{-\gamma t}),\qquad
 e^{\gamma t}q_*\to q_0>0,\qquad
 e^{\gamma t}p_*\to p_0>0,\qquad \Gamma_*=0. \tag{8}
\]
For the sign of \(p_0\), \(G\) is increasing and
\(P=G+c/G,\ c=(1-2m)m^2>0\) on (5), so \(U_x\) has a positive
limit. At \(t=0\) the incoming data depend analytically on \(\eta\),
and \(\Gamma(0)/\eta\) extends with nonzero value there. Indeed
the formula for \(W(0)\) at the axis in
[the ray theorem](ADS_RAYS.md#4-the-two-signs-on-a-ray)
has a simple zero in \(g\) and the homogeneous system in (7)
takes the regular mode to a nonzero vector.

### Uniform estimates for the departure

For small fixed \(v_*>0\), \(0\le t\le T,\ |\eta|e^{2\gamma T}\le v_*\),
the orbit satisfies
\[
 |r-r_*|\le C|\eta|e^{2\gamma t},\qquad
 |p-p_*|\le C|\eta|e^{\gamma t},\qquad
 |\Gamma|\le C|\eta|e^{\gamma t/2}. \tag{9}
\]
Here and below the constants may depend on the fixed ray and cut.
We give details since the expanding directions have different rates.

Set \(a=r-r_*,\ b_1=p-p_*\). On a sufficiently small state box
Taylor's formula gives
\[
\begin{aligned}
 |a'-2\gamma a|
 &\le C\big((e^{-\gamma t}+|a|)|a|+|b_1|+|\Gamma|+|\eta|\big),\\
 |b_1'+\gamma b_1|
 &\le C\big((e^{-\gamma t}+|a|+|b_1|+|\Gamma|)|b_1|
             +e^{-\gamma t}(|a|+|\Gamma|)+|\Gamma|^2
             +e^{-2\gamma t}|\eta|\big),\\
 |M-M_-|&\le C(e^{-\gamma t}+|a|+|b_1|+|\Gamma|+|\eta|).
\end{aligned} \tag{10}
\]
The same bounds hold for complex perturbations on a smaller box.
Bootstrap the three estimates with a large constant \(B\) and
then take \(B v_*\) small. The integral of the last line is
bounded independently of \(B,T\), so variation of constants after
removing the constant rotation proves the third estimate with a
fixed constant. With
\(A(t)=\sup_{0\le u\le t} e^{-2\gamma u}|a(u)|/|\eta|\),
integration of the second line gives
\[
 e^{-\gamma t}|b_1(t)|/|\eta|\le C(1+A(t)).
\]
Indeed the coefficient multiplying \(|b_1|\) has bounded integral,
and in the integral against \(e^{-\gamma(t-u)}\) the term
\(e^{-\gamma u}|a|\) is bounded by \(|\eta|e^{\gamma u}A(t)\).
The other terms satisfy the same bound with \(1+A(t)\).
The first line now gives
\[
 A(t)\le C+C\int_0^t (e^{-\gamma u}+|a(u)|) A(u)\,du .
\]
This proves (9) by Gronwall and closes the bootstrap. The case
\(\eta=0\) is immediate.

### The fast coefficient has strict sign

Dots denote derivatives in \(\eta\) at zero at fixed time.
By (9)–(10), \(e^{-2\gamma t}\dot r\) has a limit \(a_0\), since
its derivative is \(O(e^{-\gamma t})\). Differentiating (7) then
gives
\[
 e^{-\gamma t}\dot p\to a_0 p_0/(4\gamma),\qquad
 e^{-\gamma t}\dot U\to a_0 p_0/(4\gamma^2).
\]
Indeed in the equation \(\dot p'+\gamma\dot p\) the leading forcing
is \(p_*\dot r/2\), and the remaining terms are \(o(e^{\gamma t})\)
by (9) and quadratic vanishing of \(Z\). Also
\(\dot F,\dot U=O(e^{\gamma t})\), because the derivative of the
coordinate recovery in \(r\) vanishes at \(p=\Gamma=0\).

For the sign use the [pointwise variation identity](ADS_VARIATION.md#pointwise-first-variation).
Put \(h=-\log P/2,\ y=h_s,\ \bar U=U-\log K,\ \bar h=h+\log K/6\).
It yields
\[
 \frac{d}{dx}\left\{q\left[2\dot p+6y\dot{\bar h}
                 -(r-p/2)\dot{\bar U}\right]\right\}=2G\dot{\log K}.
 \tag{11}
\]
In fact the adjustment to the original flux is
\(q(y+r-p/2)\dot{\log K}\), and \((q(y+r-p/2))_x=2G-J(x)\).
The adjusted flux vanishes at the axis since
\(\bar U(0)=-\log(LJ),\ \bar h(0)=\log(J/L)/6\).
By (8), \(y_*=O(e^{-\gamma t})\), and the limiting left side
after integration gives
\[
                   q_0 a_0 p_0/\gamma=6\int_0^{\gamma^{-2}}G_*(x)\,dx>0 .
\]
Thus \(a_0>0\).

### Exit to the two sides

Fix \(0<\delta\le v_*\) small and parametrize each punctured
side by \(\eta=\sigma\delta e^{-2\gamma T}\) with \(\sigma=\pm1\).
At bounded times \(u=t-T\) near exit,
\(p,\Gamma\to0\) and \(r\) converges to the solution
\[
 r_\sigma'=2\gamma^2-r_\sigma^2/2,\qquad
 r_\sigma(u)+2\gamma\sim a_0\sigma\delta\,e^{2\gamma u}
                  \quad(u\to-\infty). \tag{12}
\]
To see this, take subsequential limits on compact \(u\le0\) from
(9). In the first line of (10), the derivative of
\(e^{-2\gamma t}a/\eta\) is bounded by
\(C(e^{-\gamma t}+|\eta|e^{2\gamma t})\).
At a fixed initial time the quotient converges to the linearized
one. Integrating from a large fixed time to \(T+u\), and then
letting that fixed time tend to infinity, bounds the error from
\(a_0\) in the limiting quotient by \(C\delta e^{2\gamma u}\).
This gives (12), which uniquely determines the limit. Ordinary
continuation gives convergence through any fixed transverse section
of this limiting orbit.

For the positive sign the orbit therefore reaches \(r=0\) in time
\(T+O(1)\) from the cut. At that crossing
\[
                     |\Gamma|=O(e^{-3\gamma T/2}).
\]
If a sequence of high-order profiles were matched there, the
distances to both axes would diverge. In the forward direction
this follows from convergence on fixed times to the orbit
\(r=2\gamma\tanh(\gamma u),\ p=\Gamma=0\) from the crossing. Thus
the two-sided amplitude bound of
[FIXED_K_TAIL.md, Section 5](FIXED_K_TAIL.md#5-the-two-sided-matching-equations)
applies. It gives \(|\Gamma|^2\gtrsim e^{-\gamma(K) T_L}\),
where \(T_L=T+O(1)\) is the time from the crossing back to the
fixed outer end section. The section occurs at bounded time from
the initial axis by convergence to (5) and transversality. Also
\((\gamma(K)-\gamma)T=o(1)\). This is a contradiction.

For the negative sign the limiting orbit instead reaches a fixed
large negative \(r=-N\) transversely. At this section the limiting
state \(p=\Gamma=0\) belongs to the constant-warp regular end
surface. We next show that the exact end condition is met once
at each sufficiently large order.

## 4. The terminal phase on the negative exit

Take \(N\) large enough in the preceding construction that the
uniform regular germ test applies. In the inward direction from the
right axis parametrize its data at fixed \(K\) near the homogeneous
values by \(U_{\rm ax},\ \lambda=G_{xx}(0)\), using unit slope
there. These are valid analytic coordinates. At fixed \(U_{\rm ax}\)
variation in \(h_{\rm ax}=-\log P_{\rm ax}/2\) has
\(\partial_h G_{\rm ax}=G_{\rm ax},\ \partial_h P_{\rm ax}=-2P_{\rm ax}\).
Differentiating the jet formula for \(\lambda\) at the constant
profile gives
\[
           \partial_h\lambda=2(P_{\rm ax}-m)
                          +2(1-m)(2P_{\rm ax}+m)>0.
\]
In inward coordinates \(p=(6G_{\rm ax}+L_{\rm ax}+J_{\rm ax}-4)/N
+O(N^{-3})\) at inward \(r=N\), with the same estimate for first
data derivatives. The derivative of the numerator along \(\lambda=0\)
in \(U_{\rm ax}\) is \(2\gamma^2\) at the reference point by the
energy potential derivatives there. Thus after reversal the end
surface at \(r=-N\) has coordinates \(p,\lambda\), and
\[
             \Gamma=\lambda V(p,\lambda,K),\qquad V\ne0
\]
analytically, since \(\lambda=0\) gives affine profiles and the
regular linear mode is nonzero at positive distance from the axis.
Consequently one can replace \(\lambda\) by the signed radius
\(z=\lambda |V|\). As in the
[divided phase test](TAIL_STABILIZATION.md#a-phase-test-valid-on-the-affine-locus),
choose a continuous clockwise angle lift \(\vartheta_e(p,z,K)\)
of \(\Gamma/z\), fixed by angle zero at the outer axis. Indeed
the first component of the divided mode is positive close to
that axis and the second component tends to zero relative to it.

At the left axis divide the mode by \(\eta\) and choose its
clockwise angle lift starting at zero. This sign is correct since
\(G_{xx}(0)/\eta>0\) near \(g_d\) by the first-axis formula on
this ray. At \(r=-N\), denote the lifted angle by \(\vartheta\)
and the vector by \(\Gamma_{\rm cut}\) before division. The
matching equations for order \(n\) are precisely
\[
 z=(-1)^{n+1}\operatorname{sgn}(\eta)|\Gamma_{\rm cut}|,\qquad
 \vartheta=\vartheta_e(p,z,K)+(n+1)\pi . \tag{13}
\]
This follows either from the divided phase test or by observing
that at each zero of the second component the angle derivative
is \(10G>0\). Near the left axis the angle is small positive by
the regular mode ratio, and at the right it approaches a multiple
of \(\pi\) from below.

Here is the transfer estimate needed for (13). There are a fixed
real matrix \(B_0\) of positive determinant and a fixed vector
\(v_0\ne0\) such that
\[
           \frac{e^{-\gamma T/2}}{\eta}\,\Gamma_{\rm cut}
                      =B_0 R_{\omega T}v_0+o(1). \tag{14}
\]
The error and its first \(T\) derivative tend to zero, and
\(R_\theta\) is clockwise rotation. Indeed
\(e^{M_-t}=e^{\gamma t/2}S R_{\omega t}S^{-1}\) for some
orientation-preserving \(S\) since \((M_-)_{21}<0\).
For \(0\le t\le T\), (9) gives
\[
              |M-M_-|\le C(e^{-\gamma t}
                                      +\delta e^{-2\gamma(T-t)}).
\]
On every fixed initial interval \(M\) converges to the matrix
on (5) and on every fixed interval from the exit it converges
to the matrix on (12). Split the transfer at \(A,T-A\). In the
middle, removal of the constant rotation and exponential bounds
the change of propagator from the identity by \(O(e^{-\gamma A})\).
At the initial end the propagator up to \(A\), multiplied on the
left by \(e^{-M_- A}\), converges as \(T\to\infty\) then
\(A\to\infty\) to an invertible matrix. This follows from
integrability of the conjugated perturbation and the same estimate
for the inverse. At the other end the propagator from \(T-A\) to
the section, multiplied on the right by \(e^{-M_- A}\), converges
in the same way using backward propagation from the section.
The finite time from \(T\) to the section converges by (12).
Combining gives (14) since the incoming divided vector tends
to a nonzero vector.

For the derivative assertion use a complex disk of fixed small
radius about each large real \(T\). On its real-time interval from
zero to the real center, the estimates (9) still apply with a
slightly larger \(v_*\), taking \(\delta\) smaller in advance.
The finite continuation to the transverse section extends
holomorphically with uniform bounds. For detail, the data at the
real center time are holomorphic and uniformly bounded as functions
of the complex displacement in \(T\) on a fixed disk by (9).
On a smaller disk Cauchy estimates make them uniformly close
to the real-center data. Ordinary analytic dependence and the
nonzero limiting crossing derivative now give the continuation
and the section time. Thus the normalized left side of (14)
is uniformly bounded on these disks by (9) and the finite
transfer, as are \(p,K\). Real convergence of the errors and
uniform second derivative bounds imply convergence through one
derivative by difference quotients. This also gives \(p=o_{C^1}(1)\)
and \(K-K_d=o_{C^1}(1)\). Since the leading vector in (14) is
bounded away from zero, the signed radius in (13) is
\(O_{C^1}(e^{-3\gamma T/2})\).

Apply the lift of \(B_0^{-1}\) on angles to (13). This lift
commutes with adding \(\pi\), since the linear map is orientation
preserving and antipodal. The equations reduce to
\[
                  \omega T+\psi+o_{C^1}(1)=(n+1)\pi \tag{15}
\]
with a constant \(\psi\). The multiple of \(2\pi\) in taking
the incoming lift is constant on the connected interval of
large \(T\) by (14) and continuity. The parity in \(z\) affects
only the small error. Equation (15) has exactly one solution with
large \(T\) for each sufficiently large \(n\), with nonzero
derivative and \(T=((n+1)\pi-\psi)/\omega+o(1)\).
The orbit up to the section has positive \(G,P,Q\) off the
initial axis by (9), (12) and finite continuation from (5).
Equality (13) gives the regular completion. Since \(\eta\ne0\),
the profiles are non-affine. This proves (3). At each such
intersection, the lifted equation is analytic locally in the
initial data with nonzero derivative in \(g\). The matched germ
is unique and nearby profiles of that order use the same test
by fixed-order compactness. This proves regularity of projection.

## 5. The critical ray

The bounds of [NEAR_EXTREMAL_LIMIT.md, Section 1](NEAR_EXTREMAL_LIMIT.md#1-uniform-estimates-before-choosing-the-scale)
give convergence at both axes to the critical homogeneous data
whenever \(K\to K_*\). Hence only the ray
\((L,J)=(4/3,2/3)\) can have this limit. On it
\[
      g=\tfrac13(K/K_*)^{1/3},\qquad P(0)=\tfrac43g .
\]

We first exclude \(n\gamma\to\infty\). In that case use
[the scaled endpoint variables](NEAR_EXTREMAL.md#1-the-remaining-regime)
relative to the upper root \(m=(1+\gamma^2)/3\). At the first end
\[
  \mu=\frac{\log(g^2P(0)/(2m^3(1-m)))}{\gamma^2}\to-5/2,
  \qquad
  \nu=\frac{\log(g/m)}{\gamma^{3/2}}\to0 ,
\]
since \(\log(K/K_*)=O(\gamma^4)\).
These values are neither on the required oval
\(C_0\nu^2=-\mu\sqrt{1+2\mu/15}\) nor its endpoint. Hence
\(n\gamma\) stays bounded and
\(\tau=b^{-2}\log(K_*/K)\) stays bounded as well.

For this section only, use the variables of
[BOUNDED_DEFICIT.md](BOUNDED_DEFICIT.md). In particular
\(m_b=(1-b)/3\) is the lower homogeneous reference, and now
\(F=b^{-1}\log(G/m_b),\ U=b^{-1}\log(G^2P/(2m_b^3(1-m_b)))\).
Use the phase variable on \([-1,1]\) and \(\mu_-=U(-1)\).
The ray conditions at a specified \(\tau\) are exactly
\[
              F(-1)=F_{\rm ax}(\tau,b)=1+O(b),\qquad
              \mu_-=U_{\rm ax}(\tau,b)=5/2+O(b), \tag{16}
\]
where the functions on the right are obtained by inserting
\(g=e^{-\tau b^2/3}/3,\ P(0)=4g/3\) into the defining logs.
The errors hold uniformly on bounded complex \(\tau\) sets.

Pass to a limiting \(\tau\). The compactness and limit equations
(16)–(19) of the bounded-deficit proof apply also if
\(\tau\to15/4\). They use boundedness of the scaled deficit and
the positive limiting \(Q/b\) in the interior with simple zeros,
which holds also at equality by the
[sharp asymptotic compactness](BRANCH_TOPOLOGY.md#the-sharp-asymptotic-constant).
In that proof write
\(\sqrt j\,F=h\sqrt{2l+1}\,P_l+W\) with \(j\) the phase Jacobian.
As \(j\) stays bounded and \(\|W\|_\infty=o(\sqrt l)\), the first
condition in (16) forces \(h\to0\). Thus the limiting \(B=Q/b\)
is cubic. By (25) of the same proof,
\[
 B=(1-x^2)D(1-\zeta x),\quad
 D=(T_\zeta/\pi)^2,\quad T_\zeta=\int_0^\pi
 (1+\zeta\cos v)^{-1/2}dv,\quad |\zeta|<1 .
\]
The limit \(\mu_-=5/2\) gives \(B_{xx}(-1)=0\) by (19) there,
so \(\zeta=-1/3\). Its level is
\((15/4)D^2(1+3\zeta^2)=5D_0^2>15/4\).
This proves the only possible limit in (4).

For existence and uniqueness take the
[additional sheet chart at this affine vertex](BOUNDED_DEFICIT.md#local-continuation-at-an-affine-vertex),
before solving the level equation. Its two coordinates are
\(e=(\mu_+-\mu_-)/15\) and \(z=h-h_{A,l}(e,\xi)\) with the
frequency parameter solved as \(\xi_l(e,z)\). Adjoin \(\tau\)
as an independent third variable. Use the following three
residuals:
\[
 \begin{aligned}
 &h+\frac{(-1)^l}{\sqrt{2l+1}}
        \left[W(-1)-\sqrt{j(-1)}F_{\rm ax}(\tau,b)\right],\\
 &\mu_- - U_{\rm ax}(\tau,b),\qquad \mathcal T_l-\tau .
 \end{aligned} \tag{17}
\]
These impose precisely (16) and the level test. At the limiting
center \((e_0,0,5D_0^2)\), \(e_0=-D_0/3\), the residuals tend
to zero. There are uniform bounds on the residuals and their
first two derivatives on a fixed smaller chart. Indeed the
uniform holomorphic estimates of the chart give bounded scaled
evaluation \(W(-1)/\sqrt l\), and by (15) of the bounded-deficit
proof this evaluation tends uniformly to zero. Also
\(h_{A,l}\to0\) there. Thus the first row converges to \(z\)
with first derivatives. At \(z=0\) the affine formulas and
Cauchy estimates give
\[
 \mu_-\to\tfrac52(1-D-3D\zeta),\qquad e\to D\zeta
\]
with derivatives in the affine parametrization. The derivative
of the first expression in \(\zeta\) is nonzero at \(-1/3\),
and that of \(D\zeta\) is positive. The second residual has
vanishing limiting \(\tau\) derivative. Finally the last row
has limiting \(\tau\) derivative \(-1\), since
\(\mathcal T_l\) depends on the target level through
\(k_{\rm tar}=O(b^2)\) and converges on the affine subchart to
(25) of that proof independently of bounded \(\tau\). These
convergences also follow directly on complex neighborhoods by
the quadratic expansion of the level equation.

The Jacobians at the center therefore have uniformly bounded
inverses. The uniform inverse argument gives exactly one zero
in a fixed neighborhood for every sufficiently large \(l\).
Every sequence on this ray with \(K\to K_*\) is eventually in
that neighborhood by the compactness and cubic calculation above.
The additional sheet gives the prescribed order, and (3) of
[the ray theorem](ADS_RAYS.md#4-the-two-signs-on-a-ray) excludes
affinity for \(g<1/3\) on this ray. For fixed \(l\), varying \(L,J\)
in (17) just varies the two initial logs analytically at the
specified \(K=K_*e^{-\tau b^2}\). The same invertibility proves
regularity of the ray projection.

## 6. Completeness of the list

The set of limits of \(g\) along orders tending to infinity is
compact by section 1. Each of its points is isolated within that
set. For a positive half-line this follows from the analytic
restriction in (6) and its finite multiplicity. At (2), the
punctured-neighborhood analysis in sections 3 and 4 excludes any
other limit nearby. At the critical value it follows from the
uniform local uniqueness in section 5. More explicitly, a failure
to capture all large-order points in a sufficiently small fixed
interval about any of these limits would give a sequence of
failures converging to that very limit, contradicting the
corresponding local analysis. Hence the compact set of limits
is finite. Choose disjoint small intervals about its points.
All large-order hits lie in them since otherwise a subsequence
would have a further limit outside.

The tests above give one and the same finite number of regular
hits in each interval for all sufficiently large \(n\).
By [the all-ray degree](ADS_RAYS.md#2-parity-without-a-regularity-assumption-on-the-shooting-map)
their total is odd and positive. This completes the proof.

## 7. A region with exactly one profile per high order

There is an open set of rays containing
\[
                (L,J)=(2(1-m),\,2(1-2m)),\qquad 1/3<m<1/2, \tag{18}
\]
on which the integer in the theorem is **one**. The conclusion
holds uniformly for large orders on compact subsets of this open
set. The integer is also one at the endpoint \((4/3,2/3)\).
All these profiles belong to the component containing the affine
resonances, by the degree theorem.

Indeed, on a positive limiting half-line with upper root \(m_0\),
bounded \(U\) and \(q\to\infty\) imply \(p/q\to0\). Since
\((p/q)_s=-Z/q\), the function \(U\) is nondecreasing. Thus
\[
  6g+L+J-4\ge0,\qquad LJ\ge4(1-m_0)(1-2m_0). \tag{19}
\]
The first inequality uses the inward derivative at the axis. The
second uses \(U-\log K=-\log(L(x)J(x))\) and the homogeneous
values at infinity. At the critical pair the first inequality
would give \(g\ge1/3\), impossible for \(K<K_*\). Thus the profile
of section 5 is the only high-order hit there.

At the pair (18) the first inequality gives \(g\ge m\), and the
second gives \(m_0\ge m\) by strict decrease of the product on the
right. Hence \(g^3L^2J\le m^3L^2J\) by strict decrease of the upper
angular branch. Thus \(g=m\), and \(U\) is constant by equality
in (19), giving the constant-warp half-line. Neither the double
end nor the critical limit occurs here since \(L<4/3\), whereas
(2) has \(L>4/3\).

The radial zero of \(\phi\) at this constant-warp half-line is
simple. To see it, differentiate in \(\log g\) at fixed ratios.
On the base half-line \(p=v=0\) so (7) gives
\((\dot p/q)_s=0\). The initial ratio is \(6m\) by the initial
flux derivative. Thus \(\dot p=6m q\) grows exponentially.
A tangent to the stable graph defining \(\Phi=0\) has bounded
\(p\)-variation on this half-line, by the analytic stable graph
estimates in [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
More directly, this graph in incoming \((r,\Gamma,K)\) gives
\(p=0\) identically at \(\Gamma=0\) on the constant-warp family,
and its first derivative in \(\Gamma\) is zero by the homogeneous
linear equation for \(\dot p\) and the bounded condition at
infinity. Hence the derivative of \(\phi\) is nonzero.

By the all-ray degree theorem profiles exist at each order on
(18), so the constant-warp limit does belong to the positive
extreme test. On a small fixed interval about \(g=m\), the
nonzero derivative and opposite endpoint signs give exactly
one solution for all nearby rays and all sufficiently large
orders by (6) and its \(C^1\) convergence in all three parameters.
A sequence of additional solutions with orders tending to infinity
and ratios tending to this pair would have to converge to that
very half-line by section 1 and (19). Thus the local conclusion
covers every solution, after decreasing the neighborhood and
increasing the order cutoff. Finite subcovers give the asserted
uniformity on compact subsets.
