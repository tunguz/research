# A bounded incoming interval for the numerical connectivity test

Consider the negative-Λ problem at \(0<K<32/729\) with the
smaller slope first. Use the hypotheses of the
[incoming cut estimate](CUT_TRANSVERSALITY.md), in particular
\[
 \gamma=\sqrt{3m-1},\quad M=10^{220}\gamma^{-10},\quad
 N=n\gamma\ge10^{18}+10^7\log M .
\]
At the smaller axis normalize \(Q_x=1\) in inward volume \(x\).
Use the three positive [axis jets](TRIJET.md)
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad
 D=G_{xx}(0)+2(1-g)(P-g),\qquad 2gPD=K.
\]
Here \(P\) on its own denotes the axis jet, and \(P_{\rm w}(x)\)
the metric function. Put \(U=\log(G^2P_{\rm w})\).

**Theorem.** At every non-affine profile where the matching equations
fail to give regular coordinates including \(K\), the following hold.
* At least two of \(g,P,D\) exceed \(\delta=2^{-41}\).
* \(U(1/32)>-100\) in the normalized volume coordinate. The left
  end \(a\) in proper distance of the interval in the incoming cut
  estimate equals **5**. Thus the cut is at the known distance
  \[
            s_c=5+(2\cdot10^{13}+2000\log M)/\gamma .              \tag{1}
  \]
* The alternative with \(|\lambda|\le M^{-60000}\) in the
  [incoming dichotomy](EFFECTIVE_INCOMING.md) is eliminated.

In particular the duration to be checked at fixed \(\gamma\) has
no loss from an arbitrarily long stay at \(G\) near one. The three
estimates concern actual finite profiles. Earlier vertex arguments
applied to limiting stable shots. The new proof combines their axis
calculations with a different exit test and the finite matching
estimate. Section 5 gives a bounded test using ordinary derivatives
in two jet coordinates even as \(K\downarrow0\).

The result does not give an unconditional numerical threshold.
The positive lower bound on the residual and its derivatives in §5
has yet to be evaluated.

## 1. Positive pressure through the cut

Suppose that regularity fails. Use the
[transfer variables](EFFECTIVE_TRANSFER.md#1-data-and-estimates)
\((Y,\xi,P_t)\), writing \(P_t\) here for the variable called
\(P\) there, the scaled derivative of \(U\). In this section the
subscript \(t\) labels the variable and primes mean derivatives
in scaled time \(t=\gamma(s-s_c)\). Write \(z=\gamma^2\),
\(V=(\log G)_s/z,\ R_t=2+Y\). From the incoming cut estimate
\[
 \|\xi(0)\|>e^{-10^{16}}M^{-100000},\qquad
 |Y|<10^{-25},\quad |P_t|,|V|<10^{-36}
 \quad (0\le t\le N/4).
\]
The bounds on the segment follow from its location in the
[scaled core](SCALED_CORE.md). We claim \(P_t(0)>0\).

Otherwise \(A=-P_t\) stays nonnegative and satisfies
\[
 A'\ge .95 A+Z,\qquad
 Z=3V^2-3\gamma P_t V+zP_t^2\ge3V^2/4 .
\]
Integrating to \(N/4\) bounds \(A\) on \([0,1]\) and
\(\int_0^1 Z\) by \(e^{-N/5}\), so \(\int_0^1 V^2<e^{-N/6}\).
Here \(|V'|,|V''|<M\) directly from
\[
 \gamma V'=H-\gamma R_t V/2,\quad H=(2G+L-2)/z,\quad
 H'=(2G-3L)V/\gamma+LP_t,\quad L=P_{\rm w}/G,
\]
and the transfer equation for \(Y'\). Indeed \(G<1,\ L<2,\ |R_t|<3\)
and \(|Y'|<1\) on this segment. Therefore
\(|V|<e^{-N/30}\) on \([0,1]\). A violation would keep at least
half that magnitude over a one-sided interval of length \(e^{-N/25}\)
inside \([0,1]\), contradicting the integral bound. A forward
difference at zero of step \(e^{-N/60}\) now gives
\(|V'(0)|<(2+M)e^{-N/60}\).
The [two shell identities for the mode](EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell)
give \(\|\xi(0)\|<M^2e^{-N/60}<e^{-N/80}\), impossible by the
lower bound. In this comparison \(\log M<N/10^7\).

By concavity in volume, \(U_x>0\) from the smaller axis to \(s_c\).
We also have \(G<1\) and \(G^3L\le m^3(2-2m)\le1/8\) by the
global bounds. In the physical time \(T=\sqrt2 s\) let
\[
 R=(\log\sqrt Q)',\quad p=U',\quad a_G=(\log G)',\quad
 H_L=p-3a_G,\quad J=K/(G^3L^2).
\]
Until the cut one has \(R>-1\) and \(R+a_G/2>-\sqrt{G/2}\).
Indeed the cut has both \(R>0\) and \(R+a_G/2>0\).
For \(R\le-1\) we have \(R'\le1-R^2\). At or below the second
barrier the [scalar comparison](JET_SEPARATION.md#1-a-scalar-barrier-with-no-inverse-volume)
makes \((R+a_G/2)/\sqrt G\) strictly decreasing. Neither forbidden
region could reach the cut.

## 2. Finite use of the ordinary positive-end cones

A verified [ordinary cone](MID_CONE.md#1-statement) in the tangent
of an incoming variation at any earlier cut contradicts failure of
regularity. We give details since simply knowing transversality at
infinite time would not establish this implication.

Write the finite terminal matching residual at \(s_c\) as
\(\Phi+\Delta=P_t-P_s(Y,\xi)+\Delta\) as in
[terminal elimination](CUT_TRANSVERSALITY.md#4-the-derivative-at-finite-length).
The estimate there gives \(|\Phi|<e^{-N/4}\) and
\(\|d\Delta\|<e^{-N/4}\), the latter on the full state space
at fixed \(K\), by the same polar derivative bound. Failure of
regularity implies \(d(\Phi+\Delta)=0\) on the incoming axis plane.
It vanishes on the flow direction too. Indeed moving the cut along
the same matched orbit changes the remaining time by the opposite
amount and still solves the locally unique terminal equations,
with the same local angular lift. Hence
\[
          |d\Phi(v)|\le e^{-N/4}\|v\|                              \tag{2}
\]
on the **sum** of this plane and the flow direction. This allows
an incoming variation at a moving volume cut or a change of time
in the propagation. Either differs from fixed-time propagation by
a multiple of the vector field at the evaluation point.

Use canonical variables \((R_c,p_c,U_c,E,Z_c)\) and time from
[MID_CONE](MID_CONE.md), with \(d=\gamma\). The proof of
[its invariant region](MID_CONE.md#2-the-invariant-region) needs
only \(p_c\ge0,\ U_c\le0\) up to the end of the segment. Both
hold through \(s_c\) by §1. The differential cone proof therefore
keeps the tangent in the same ordinary row through \(s_c\),
with nonvanishing pressure component. At \(s_c\) normalize to
\(\delta p_c=1\). Then
\[
 |\delta R_c|\le1.5,\qquad |\delta E|,|\delta Z_c|\le2,\qquad
 |\delta U_c|\le10.
\]
For the two angular bounds complete the square in the norm with
\(S\le.8,\ \Omega^2\ge2,\ R_c\le1.25\). For the last bound use
the differentiated constraint of [§3](MID_CONE.md#3-the-cone-calculation)
with \(F\ge.8\). At the cut the scaled core bounds imply
\(|p_c|,|E|,|Z_c|,|U_c|<10^{-20}\) and \(|D_E|<10^{-16}\)
for the canonical potential. The latter follows by the mean value
bound from its exponential formula with \(D_E(0,0)=0\).

For clarity put \(\alpha=3m/(4-2m),\ \beta=\alpha^2/6+1/8\),
\(\rho=1/2-\alpha/3,\ \chi=z(\alpha E-\beta U_c)\). The return
to the transfer variables is
\[
 \begin{aligned}
 f&=E+\rho U_c,\qquad P_t=e^\chi p_c,\qquad
 V=e^\chi(Z_c+\rho\gamma p_c),\\
 R_t&=2e^\chi(R_c-\alpha\gamma Z_c+\beta z p_c).
 \end{aligned}
\]
Thus \(|\delta\chi|<2,\ |\delta P_t|>.99\), and
\(|\delta f|,|\delta V|,|\delta P_t|,|\delta R_t|<100\).
In the shell formulas use
\(\delta H=(2G-3L)\delta f+L\delta U_c\).
Differentiating the formulas for the two mode components then
bounds them by \(10^4,10^5\), respectively. In particular
the transfer variation has norm below \(10^6\) by
\(\|S^{-1}\|\le2\).

On the complex data ball with radii \(2\cdot10^{-25}\) the
[stable transfer construction](EFFECTIVE_TRANSFER.md) gives
\(|P_s|\le2\cdot10^6(10^{-22})^2\) by the backward integral
of \(N_P\) and the bound \(j(t)\le10^{-22}e^{-t/2}\).
Cauchy on lines of radius \(10^{-25}\) gives
\(\|dP_s\|<10^{-11}\) at the actual cut. Consequently
\(|d\Phi(v)|>.98\), contradicting (2).

## 3. Excluding all three vertices

Suppose two jets are at most \(\delta\). The
[finite jet bound](TAIL_FACES.md#1-the-finite-domain) gives
\(g/2+3P/16+D/48\le1\). It only uses \(0<G<1\) through \(x=1/4\),
which follows for the finite profile since \(Q\ge x(1-x)\).
First use the scalar integration of [the vertex localization](JET_SEPARATION.md)
with the two smaller jets in \([0,\delta]\).
The new [solver](finite_vertices.py) covers the entire initial
ranges \(P\le6,\ D\le48,\ g\le1\), without assuming the stronger
bounds for stable shots. Its scalar calculation uses center and
radius \(2^{-41}\) for each small jet, thus enclosing
\([0,2^{-40}]\), which contains the required interval. All scalar exclusions follow from §1.
Specifically \(B=G^2P_{\rm w}\) must be positive, at most \(1/8\)
and increasing. The remaining tests are the two barriers in §1,
the jet bound and \(K\le32/729\). The series cut is \(x=1/8\)
and the 128 advances of length .1875 are in proper time. All
tests occur before \(s_c\).

| Larger jet | Intervals excluded in units of \(1/1024\) |
|---|---|
| \(P\) | \([0,2598]\), \([2606,6144]\) |
| \(D\) | \([0,1578]\), \([1586,49152]\) |
| \(g\) | \([0,1023]\) |

Use the earlier [entry boxes](VERTEX_FLOW.md#1-initial-conditions-and-bounded-variation)
when the remaining jet is \(P\) or \(D\). The sum \(r\) of the
small jets is at most \(2^{-40}<2^{-24}\). For a fixed-\(K\)
variation, prescribe logarithmic derivatives \(-1\) on the large
jet and \(1/2\) on both small ones. The ratio \(g/r\) has zero
variation and \(\Delta\log r=1/2\), within every earlier input
interval including the weighted logarithmic bounds. For large
\(g\) use [the common entrance](G_END.md#1-the-shared-incoming-calculation)
at \(r=P+D\le2^{-40}\) with logarithmic derivatives
\((-1,2,-1)\) on \((g,P,D)\). These tests use only the necessary
conditions in §1. The axis cuts are at most \(x=1/2\), with
proper distance at most \(\pi/2\). The physical advances total
at most \(215/8\), also well before \(s_c\).

Each surviving test therefore enters the [vertex block and cone](VERTEX_FLOW.md#3-passage-and-the-cone).
This covers arbitrary duration. The entire block has \(G>.93\),
whereas the scaled core has \(G<.51\), so exit occurs before the
left end of that core. This leaves more than 100 proper units to
\(s_c\) by the cut placement in [§1 of the cut proof](CUT_TRANSVERSALITY.md#1-location-of-the-cut).
Indeed entry precedes \(s_c\) and cannot lie in the core.
The block and cone inequalities need no infinite-time assumption.

The [modified exit calculation](finite_vertices.py) tests the same
two faces and tangent as [the vertex proof](VERTEX_FLOW.md#4-the-exits-and-verification).
It drops the canonical radial exclusion, the lower bound on the
remaining volume deficit, and **all** tapered cone tests. It
retains the state bounds in §1, the equivalent volume comparison
\(LJ\ge(2-2m)(2-4m)\), and the [pointwise pressure bound](MIDDLE_FLOW.md#3-excluding-states-that-cannot-be-stable)
from convexity at fixed \(L\). These hold at finite time. Here
\(511/1024\le m<1/2\) by \(K=G^3L^2J\le2^{-29}\) in the block.
The exit propagation takes at most \(180/8\) physical units.
The negative face is completely excluded by state tests. Every
surviving upper-face box satisfies an ordinary cone of §2.

This contradiction proves that two small jets are impossible.
In the exceptional small-\(\lambda\) case of the incoming proof,
\(\mu=\gamma^6\lambda>0,\ g>.9,\ P\le1003\mu\) and
\(D=\mu+2(1-g)(P-g)<\mu\). This would give two small jets,
so it too is excluded.

## 4. Lower volume at a fixed distance from the smaller axis

Put \(x_0=1/32,\ Y=G_{xx},\ W=G_{xxx}/G,\ b=G P_{\rm w}\).
On \(0\le x\le x_0\), \(|Y(0)|\le60\) and
\[
 W=-10Q^{-3}\int_0^x Q^2Y,\qquad
 \|W\|_\infty\le4\|Y\|_\infty\le4(60+x_0\|W\|_\infty).
\]
The integral estimate uses monotonicity of \(Q/(x(1-x))\)
as in the finite jet bound. Thus \(|W|<280\).

Use the [adjoint](AXIS_ADJOINT.md#1-the-adjoint-equation)
\(b'''=-Wb\) together with \(G'''=WG\).
Normalize \(G,b\) respectively by the positive constants
\[
       g+x_0P+x_0^2D,\qquad gP+x_0gD+x_0^2PD .
\]
The quadratic polynomials at the axis, before division, are
\[
 \begin{aligned}
 G_2(x)&=g[1-2(1-g)x+(1-g)x^2]+Px[1-(1-g)x]+Dx^2/2,\\
 b_2(x)&=gP[1+2(2g-1)x+(P+(1-g)(1-4g))x^2]
                  +2gDx[1-(1-g)x]+PDx^2/2 .
 \end{aligned}
\]
After division both are bounded by \(2+2x_0+9x_0^2\) on the
interval and at least \(1/2\) at \(x_0\). The integral remainder
operator has norm at most \(280x_0^3/6\), giving normalized
suprema below 3 and endpoint values above .49. At least two jets
exceed \(\delta\), so
\[
 e^{U(x_0)}=G(x_0)b(x_0)>.49^2 x_0^3\delta^3>e^{-100}.
\]
The proper distance to \(x_0\) is below 1. By §1 this proves
\(a=5\), hence (1).

## 5. A bounded test in ordinary jet coordinates

Assume now \(\gamma\ge\exp(-10^{16})\) and
\(n\ge10^{5\cdot10^{29}}\), the order used on the
[complementary strip](BOUNDED_CAP.md#7-a-uniform-order-bound-on-a-larger-strip).
Then \(\log M<2\cdot10^{17}\), \(s_c<\exp(2\cdot10^{16})\).
For any of the three choices of two jets \(i,j\) in
\([\delta,48]\), set the third equal to \(K/(2ij)\). This
parameterization stays regular at \(K=0\). Keep the original jet
bounds of §3. From volume \(x_0\) propagate for **fixed elapsed
proper time** \(\tau\in[s_c-1,s_c]\), and write \(\Xi\) for the
final state in the transfer coordinates. At any remaining failure
of regularity there is such a choice, with \(\Xi\) at the cut, and
\[
 |\Phi(\Xi)|+|\partial_i(\Phi\circ\Xi)|+
               |\partial_j(\Phi\circ\Xi)|< e^{-N/5}.              \tag{3}
\]
Here the partial derivatives hold \(K,\tau\) fixed. The free time
interval avoids differentiating the time needed to reach \(x_0\).

Here are details of an explicit derivative bound. First take a jet
variation of maximum norm at most one, before solving for the third
jet. On \([0,x_0]\) write \(A=\|\Delta G\|_\infty\),
\(B=\|\Delta Y\|_\infty\). Differentiating the regular scalar
equations of §4 gives
\[
 \begin{aligned}
 A&\le1+3x_0+x_0^2 B/2,\qquad
 \|\Delta Q/Q\|_\infty\le4x_0 A,\\
 \|\Delta W\|_\infty&\le4B+175A,\qquad
 B\le17+x_0(4B+455A).
 \end{aligned}
\]
Indeed \(|Y|\le70\), and the two factors of \(Q\) in the
integrand and three in the denominator cost
\(4\cdot70\cdot5\cdot4x_0 A\). For the last inequality
\(|\Delta Y(0)|\le17\). Thus \(A<2,\ B<50\) and
\(\|\Delta W\|_\infty<1000\). These derivatives exist by the
regular axis series and ordinary dependence at positive \(x\).

The adjoint has \(|b|\le25\) from §4 and
\(\|\Delta b\|_\infty<2000\) by the integral equation.
Indeed \(|\Delta b_2|,|\Delta b_2'|\le1000\) from the displayed
polynomial, and the convolution adds at most
\(x_0^3(280\|\Delta b\|_\infty+25000)/6\) to the first bound.
The derivative convolution has \(x_0^2/2\) in place of
\(x_0^3/6\), so \(|\Delta b'|<2000\) as well.
At \(x_0\), \(G^{-1},b^{-1}<e^{100}\) from the individual
lower bounds in §4. Convert to the six physical variables with
\[
 C=\sqrt{Q/2},\quad R=Q_x/(4C),\quad a_G=CG_x/G,\quad
 L=b/G^2,\quad p=C(G_x/G+b'/b),\quad J=KG/b^2 .
\]
All first variations have magnitude below \(e^{400}\) by
substitution, using \(Q\ge x_0(1-x_0)\). When solving for the
third jet the derivative of that jet is at most \(48/\delta\).
The resulting variations are below \(e^{500}\).

From \(x_0\) to the cut the physical Riccati bound gives
\(-1<R<3\), since \(Q_x(x_0)\le1+4x_0\). The
[completed square](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
therefore gives \(L+J<80,\ |p|<30,\ |a_G|<30\).
The [six-variable polynomial field](VERTEX_FLOW.md#2-entry-in-six-physical-variables)
has maximum absolute row sum of its Jacobian below 3000
on these ranges. The time is \(\sqrt2\tau\), so the variation
is bounded by \(\exp(500+10^4s_c)\). At the cut the transfer
conversion has derivative norm at most \(M\), directly from
\[
 R_t=2\sqrt2 R/\gamma,\quad P_t=\sqrt2 p/\gamma^3,\quad
 V=\sqrt2 a_G/\gamma^2
\]
and the two shell mode formulas. Apply (2), which allows
the time shift, and use \(500+10^4s_c+\log M+\log 3<N/20\).
This proves (3).

Thus it would suffice to find any explicit lower bound \(e^{-B_*}\)
on the left of (3) over the surviving bounded data, including the
core restrictions and lower mode bound. Then the larger of
\(10^{5\cdot10^{29}}\) and \(\lceil5 B_* e^{10^{16}}\rceil\)
would suffice for regularity on this band. Neither positivity nor
a numerical value of this lower bound follows just from boundedness.
In particular an entire axis jet can still tend to zero.

## 6. Reproduction and scope

Use Python with assertions, SymPy and Clang C++20 with the
[original strict arithmetic assumptions](VERTEX_FLOW.md#4-the-exits-and-verification).

~~~sh
python3 -B verify_vertex_flow.py
python3 -B finite_vertices.py
python3 -B finite_vertices.py --replay --jobs 5
~~~

The first command checks the common vertex algebra. The second
checks [source digests, margins and coverage](finite_vertices.py),
including the earlier entry records. The final command rebuilds
all five solvers and compares all [logged results](finite_vertices_replay.txt).
The ordinary cone replay also prints the unused tapered tests.
The flow rows give the solver name and arguments followed by
nodes, cone passes, exclusions, trial steps and depth. Scalar rows
instead give nodes, axis attempts, steps, exclusions, skipped
boxes and depth.

| Calculation | Rows | Trial steps |
|---|---:|---:|
| Scalar localization | 5 | 741,672 |
| Entries with larger \(D\) or \(P\) | 256 | 21,380,418 |
| Entries with larger \(g\) | 16 | 4,574,562 |
| Finite exits | 17 | 1,590,171 |
| Total | 294 | 28,286,823 |

Both the finite-profile argument and the interval arithmetic
remain outside Lean.
