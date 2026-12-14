# A quantitative incoming match and a necessary axis jet for detachment

Work with the hypotheses of [strip attachment](STRIP_ATTACHMENT.md).
In particular the interval has length one, the axes are ordered,
\(\Lambda=-1,\ c=1\), and
\[
 K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,\quad
 \chi=3m-1=\gamma^2,\quad M=10^{220}\chi^{-5},\quad N=n\gamma,
 \qquad N\ge\max(10^{15},50000\log M).
\]
Orient the smaller inward slope first and write it as \(a_L\).
Denote by \(W_L=G'''(0)/G(0)\) the value in the **original**
unit interval after this orientation. Define the signed jet
\[
                    \lambda=-\frac{3a_L^3 W_L}{10\chi^3}.
\]

**Claim.** A detached profile must satisfy
\[
   |\lambda|>M^{-60000}
   \quad\text{or}\quad
   1-G(0)\le 2\chi^3|\lambda|,\qquad
   K\le 10^6\chi^6\lambda^2,\qquad \lambda>0                  \tag{1}
\]
where the last three conditions belong together. In particular
\[
             |W_L|>e^{3.1N}
             \qquad\text{uniformly down to } K=0 \text{ from above}.
\]
In the second case with \(|\lambda|\le M^{-60000}\), the smallness
of the jet itself forces a further gain in the slope ratio. These
tests exclude detachment by producing paths at fixed \(K\) to Kerr.
The projection to \(K\) is regular at every profile covered by
these attachment tests.

The result covers part of the extreme slope range left by the strip
theorem. It does not cover arbitrary incoming jets. In particular it
does not give an order cutoff for connectivity.

## 1. Incoming coordinates near the homogeneous cap

Use the inward unit-slope volume coordinate \(x\) at the left. Thus
if \(v\) was the original coordinate, \(x=v/a_L\) and the new
\(Q\) is the old one divided by \(a_L^2\). Adopt the notation of
[the outgoing match](EFFECTIVE_ENDS.md#1-regular-axis-and-volume-coordinate)
with \(X=\chi x,\ L=\chi Q,\ G=m+\chi F,\ D=F'',\ G_{xxx}/G=\chi^3 B\).
Primes on volume functions are \(X\)-derivatives. Then
\[
 L''=2+6F,\quad D'=GB/\chi,\quad (L^3 B)'=-10L^2D,\qquad
 L(0)=0,\quad L'(0)=1,\quad D(0)=\lambda.                       \tag{2}
\]
In particular \(G_{xx}(0)=\chi^3\lambda\). Write \(b=F(0),\ d=F'(0)\),
\(g=m+\chi b,\ p_0=2g(1-g)+\chi^2d\). The axis equation is
\[
 J=\frac{2gp_0[\chi^3\lambda+2(1-g)(p_0-g)]-K}{\chi^2}=0.
\]
At \(b=d=\lambda=0\) the reference is
\(F=0,\ L_h=X(1+X)\). Here \(J_b=-8(\chi-2)(1+\chi)^2(4\chi-5)/81
<-.4,\ J_d=-J_b/2\).
The polynomial has coefficient sum in absolute value \(2326/9\)
including \(\chi\), with degree at most six in the shooting data.
For complex \(|d|,|\lambda|\le M^{-2}\), the iteration
\(b\mapsto b-J/J_b(0)\) therefore gives a unique analytic root
\(|b|\le10^5 M^{-2}\). Its constant correction is below
\(1000M^{-2}\) and its derivative is below .01 even on
\(|b|\le M^{-1}\), so there is no other root in that larger disk.

Use the cut \(X_i=10^{16}\). Up to \(X_0=\chi/1000\), apply the
[axis integral argument](EFFECTIVE_ENDS.md#2-a-polynomial-loss-for-both-propagation-directions)
to (2). As there, \(\|B\|\le6\|D\|\), \(\|D-\lambda\|\le .006\|D\|\)
in supremum norms. The assumptions \(.9X\le|L|\le1.1X,\ |G|\le1\)
improve by integration. On \([X_0,X_i]\) assume
\[
        |F|,|F'|,|L-L_h|,|L'-L_h'|\le M^{-1}.
\]
Take \(E=|D|^2+A|B|^2,\ A=m L_h/(10\chi)\). Then
\[
    \left|E'+5(L_h'/L_h)A|B|^2\right|\le10^{-20}E.
\]
Indeed the two perturbation coefficients are bounded by
\[
 \sqrt{10m/(\chi L_h)}
 \left(|G-m|/m+|L-L_h|/|L|\right),\qquad
 6|L'/L-L_h'/L_h|.
\]
Use \(L_h\ge\chi/1000,\ L_h'/L_h\le2000/\chi\).
Thus
\[
 e^{-1}(L_h(X_0)/L_h(X_i))^5 E(X_0)\le E(X)\le e E(X_0).
\]
The fifth power loss is less than \(M\), since the ratio before
raising to the fifth power is at most \(2\cdot10^{35}/\chi\) in
the adverse direction. Also \(10^{-6}<A<M^{1/4}\). Consequently
\(|D|,|B|\le10^6|\lambda|\), and direct integration strictly
improves the four assumed bounds, continuing the solution to the cut.
For real data \(G,L>0\) off the axis and the metric coefficient
\[
 p=2G(1-G)+\chi^2(L'F'+L D-\chi L(F')^2/G)
\]
is positive, also clear directly from these bounds.

Use the [transfer coordinates](EFFECTIVE_TRANSFER.md) with
\(R_c=2\). The **inward** cut data are
\[
 R=L'/\sqrt L,\quad Y=R-2,\qquad P_i=\sqrt L(2F'/G+p'/(\chi p)),\qquad
 \xi=S^{-1}(\chi L D/G,\gamma L^{3/2}B),\quad v_i=\xi/\lambda .
\]
The divided vector extends holomorphically. At the center
\[
 |Y|=1/[L_h(R+2)]<10^{-32},\quad P_i=0,\quad
 (P_i)_d=\sqrt{L_h}\left(2/m+1/(1-m)\right)>1,\quad
                         |v_i|>M^{-3}.                            \tag{3}
\]
For the derivative, vary the affine solution at \(\lambda=0\)
and use \(L_h''=2\). For the vector, divide the energy by
\(|\lambda|^2\), use \(|D(X_0)/\lambda|>.98\), the energy lower
bound and \(\|S\|\le5\). Both multipliers of \(D,B\) at the cut
exceed \(M^{-1}\).

On the full complex bidisk the moduli of \(Y,P_i,v_i\) are less
than \(M\), by substitution in these formulas using
\(|G|,|p|>.3\), (2) and \(\|S^{-1}\|\le2\).
First and second derivatives on the half bidisk are bounded by
\(M^6\) by Cauchy. Restrict to real
\[
                 |d|\le M^{-40},\qquad |\lambda|\le M^{-50}.
                                                                    \tag{4}
\]
Write \(z=\lambda|v_i|,\ v_i/|v_i|=e_\theta\), with the clockwise lift
of the divided vector from angle zero at the left axis. Then
\[
 |Y|<10^{-25},\quad |P_i|<M^{-33},\quad |z|\le M|\lambda|,\qquad
 |\theta|<1200/\gamma .
\]
First derivatives of \(Y,z,\theta\) are below \(M^{12}\) since
\(|v_i|>M^{-3}/2\). To bound the lift, at the center the scaled
length to the cut is \(2\operatorname{arsinh}(10^8)<40\).
Use proper zero spacing \(3/4\), as in
[the terminal lift bound](EFFECTIVE_STRIP.md#2-counting-the-lifts),
then continuity and the derivative estimate.
The logarithmic variables at the cut agree with the local inverse
of the transfer proof. Indeed all are within its uniqueness box
at \(h=10^{-8}\) by the displayed bounds on the volume solution
and \(V=\gamma\sqrt L F'/G\).

## 2. A regular arc ending at Kerr

Use the terminal graph and length equation of
[the outgoing proof, §5](EFFECTIVE_ENDS.md#5-solving-the-terminal-equations)
with the data in (4). Set \(k=\omega/\gamma,\ \omega=\sqrt{25-35m}/2\),
\(A_n=\pi N/\omega\), and \(H_*=1000\log M\). The terminal integer
is \(j=n+1\). Indeed the angle of the divided vector starts at zero
from above, crosses multiples of \(\pi\) only positively at its
interior mode zeros and ends at \(j\pi\) from below. The angle
convention is unchanged on the two caps by the upper triangular
basis change with positive diagonal. In detail, near an axis
the ratio \(\Gamma_2/\Gamma_1\) is negative in the inward frame
by \(W=-10G_{xx}/3\) at unit slope. It is positive in the outward
frame since the third derivative changes sign, giving the stated
approach from below at the terminal axis.

Solve (10) of that proof and let \(\Psi\) denote its phase residual
before subtracting \(j\pi\). For \(T\ge H_*\), (11) there and the
[phase comparison](EFFECTIVE_TRANSFER.md#1-data-and-estimates)
give
\[
  |\Psi-\theta-kT+\theta_*|<7,\qquad \Psi_T>1,
\]
where the reference terminal lift satisfies \(|\theta_*|<1200/\gamma\).
Thus \(\Psi=j\pi\) has exactly one solution, with \(|T-A_n|<3000\).

For clarity, the differentiated bounds (9)–(12) of the outgoing
proof also apply to variations of \(Y\). Before solving for \(T\),
\[
 |\partial_{Y,z,\theta}\Psi|\le M^3,\quad
 |\partial_{Y,z,\theta} D_T|\le M^2 e^{-T},\quad
 |\partial_T D_T|<10^{-27} e^{-T}.
\]
Here the first two bounds mean each partial separately, and
\(D_T=P_s(0)-P(0)\) is the signed finite-length correction.
In (9) one uses the same Cauchy disk of radius \(10^{-25}\) in
\(Y\) for the comparison error and the normalized propagator.
For the initial angle, differentiate the initial unit vector in
the propagator and the initial data, whose derivatives have norm
at most one. For (12) the holomorphic bound
\(10^{-24}e^{-T}\) at fixed terminal \(P\) holds on the full
incoming ball before substitution. These give the stated bounds
by exactly the same implicit differentiation as for \(z\), using
\(|X_T|\ge e^{-T/2}/40\) for the phase.
It follows that \(|T_d|,|T_\lambda|\le M^{16}\) and, after solving,
the corresponding derivatives of \(D_T\) are bounded by
\(M^{20} e^{-T}\).

At \(\xi=0\), the stable value \(P_s(Y,\xi)\) vanishes identically
in \(Y\), as does its linear term in \(\xi\). Indeed the bounded
solution of \(P'=RP/2-Z\) with zero mode has \(P=0\), and its
linearized equation there has zero forcing since \(Z\) is quadratic
in \(P,V\). Thus by the holomorphic half-line contraction and
Cauchy on the larger ball,
\[
 |P_s|, |\partial_Y P_s|\le M|\xi|^2,\qquad
 \|\partial_\xi P_s\|\le M|\xi|.
\]
The remaining matching equation is
\[
                     P_i-P_s(Y,\xi)+D_T=0.
\]
Its \(d\)-derivative exceeds \(1/2\) throughout (4), by (3),
the second derivative bound, \(|\xi|\le M^{-49}\), and
\(T>H_*\). At \(d=0\) the residual has modulus below \(M^{-42}\),
using \(0<D_T<10^{-28}e^{-T}\). There is a unique smooth graph
\(d(\lambda)\) on (4). The inverse on the energy shell, matching
of scales at the cuts and the regular germs give actual solutions,
as in [the two-sided construction](EFFECTIVE_STRIP.md#3-construction-for-the-central-lifts).
For \(\lambda\ne0\) the mode is nonzero, and at zero it is a
regular divided mode at the affine mark. Varying \(\lambda\) to
zero therefore gives attachment. At inner points of this graph
\(K,\lambda\) are local coordinates, since the maps vary smoothly
in \(K\) and extraction of the jet gives the inverse. The strict
local matching bounds persist for nearby profiles. The ratio here
satisfies \(|\log(a_R/a_L)-A_n|<4000\), by the transfer estimate on
\(\log q\) and the two cut factors \(\sqrt{L_i}\) and
\(\sqrt{L_{\rm out}}\), within a factor two of \(10^{16}\) and
\(10^{-30}\), respectively.

An actual profile is on this graph if
\[
       |b|\le M^{-1},\qquad |d|\le M^{-3000},\qquad
                         |\lambda|\le M^{-5000}.                  \tag{5}
\]
Indeed \(b\) is the unique axis root, and at the incoming cut
\(j_0=\max(|P|,\|\xi\|)\le M^{-2993}\). For \(|Y|<10^{-25}\) and
\(j_0\le10^{-40}\), [the transfer equations](EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels)
give the upper differential inequality \(j_0'\le2j_0\) by
skewness of the rotation, and
\((|Y|)'\le-|Y|+500j_0\). Hence through time \(H_*+1\) both
bounds improve, since \(e^{2(H_*+1)}<M^{2001}\).
The inverse coordinates persist and bounded \(R\) prevents an
axis at finite time here. The actual long profile criterion of
[§4 of the outgoing proof](EFFECTIVE_ENDS.md#4-why-actual-long-profiles-reach-this-graph)
now forces the regular outgoing match and hence the graph.

## 3. Propagation from an arbitrary smaller axis

By [strip attachment](STRIP_ATTACHMENT.md), it remains to treat
\(\log(a_R/a_L)>1.44N\). Since \(a_L+a_R=\int_0^1(2-6G)<2\),
the scaled volume interval has length
\[
                         \chi/a_L>M^{60000}.
\]
Assume \(|\lambda|\le M^{-60000}\). Here no other smallness of the
axis parameters is imposed. Put
\[
 X_h=M^{3100},\qquad \ell=M^{-6000},\qquad
 \delta=M^{-21000},\qquad \epsilon=M^{-14000},\qquad
 \alpha=(3g-1)/\chi.
\]
We claim that until \(X_h\), or the first time \(L=\ell\) after
\(X_0\) if earlier, one has
\[
 \begin{split}
 |D|&\le\delta,\qquad
 |G-g-\chi dX|\le\chi\delta X^2,\quad |G'-\chi d|\le\chi\delta X,\\
 |L-L_p|&\le\delta X^4,\qquad |L'-L_p'|\le\delta X^3,\qquad
            L_p=X(1+\alpha X+dX^2).
 \end{split}                                                       \tag{6}
\]
In fact \(0<G<1\) gives \(|L''|\le4/\chi\), so up to \(X_0\)
we have \(.9X\le L\le1.1X\) and the initial layer bound
\(|D|\le2|\lambda|\). Assume the first bound in (6) by continuation.
The other bounds follow by integration. To improve the first take
\[
       E=D^2+\frac{(G+\epsilon)L}{10\chi}B^2.
\]
In this real calculation, for a nonzero mode,
\[
 (\log E)'\le\frac{(G')_+}{G+\epsilon}
            +5\frac{(-L')_+}{L}
            +\sqrt{\frac{10\epsilon}{\chi L}} .
\]
This follows from (2), bounding the uncancelled cross term
\(-2\epsilon DB/\chi\). The zero mode gives (6) directly.

Integrate from \(X_0\) to any current point. The first integral
is at most \(14001\log M\). For \(d\ge0\) integrate the signed
derivative of \(\log(G+\epsilon)\) and add at most
\(\chi\delta X_h^2/\epsilon<1\) for the negative variation.
For \(d<0\) the positive variation itself has this latter bound.
Similarly \(L_p'=1+2\alpha X+3dX^2\) is negative on at most one
interval of \(X>0\). On that interval integrate \(-L'/L\), and
on the entire domain allow an error \(\delta X_h^4/\ell<1\)
for the wrong sign. As
\(\ell\le L\le X+2X^2/\chi\le M^{6201}\), this gives
\(\int(-L')_+/L\le12202\log M\). The square root term integrates
to less than one. Thus \(E/E(X_0)\le M^{76000}\), while
\(E(X_0)\le400\lambda^2\). This strictly improves \(|D|\le\delta\)
and proves (6).

### No drop to the floor

If \(L>\ell\) up to \(X_h\), (6) and \(0<G<1\) give
\(|d|\le2/(\chi X_h)<M^{-3098}\). Evaluating \(L>0\) at
\(X=M^{1400}\) shows that \(\alpha>-2M^{-1400}\). Set
\[
        f(v)=8((1+v)/3)^3((2-v)/3)^2(1-2(1+v)/3).
\]
Then \(K=f(\chi)\), and the axis equation gives
\(|K-f(3g-1)|<M^{-3096}\) by the small bounds on \(d,\lambda\).
For \(0\le v\le .6\),
\[
        -f'(v)=8v(2-v)(1+v)^2(5-4v)/243\ge .1v .
\]
A negative \(3g-1\) is impossible, since then \(|3g-1|<2M^{-1400}\)
would give \(|f(3g-1)-f(0)|<100M^{-2800}\) whereas
\(f(0)-K\ge .05\chi^2\). For \(0\le3g-1\le .6\), integration
gives \(|3g-1-\chi|\le20 M^{-3096}/\chi\), hence (5) applies.

If \(3g-1>.6\) but \(g\le .9\), the factor
\(p_0-g=g(1-2g)+\chi^2 d\) is less than \(-.03\), contradicting
the positivity of the bracket in the axis equation.
For \(g>.9\) it is below \(-.7\), so
\(0<1-g<\chi^3\lambda\). The initial layer bound and
\(G(X_0)<1\) give
\[
 \chi^2 d\le1000(1-g)+\chi^3|\lambda|/1000,\qquad
 p_0\le1003\chi^3\lambda .
\]
Thus \(K\le2006\chi^6\lambda^2\), giving the exception in (1).

### A drop to the floor

Suppose instead that \(L=\ell\) first at \(X=u\in[X_0,X_h]\).
Then
\[
                 -\sqrt{8\ell/\chi}\le L'(u)\le0 .
\]
Indeed the upper quadratic continuation from \(L''\le4/\chi\)
must remain positive at distance \(\sqrt{\ell\chi/2}\) ahead.
By (6), \(|1+\alpha u+du^2|<M^{-5998}\) and
\(|1+2\alpha u+3du^2|<M^{-2998}\). Consequently
\[
   |\alpha u+2|,\quad |du^2-1|<M^{-2997}.
\]
With \(v=\chi/u\) this gives
\(|3g-1+2v|, |\chi^2d-v^2|<M^{-2996}\), using
\(u\ge\chi/1000\) and \(v\le1000\) (or first using
\(g>0\) to get \(v<.6\)).
In the axis formula the substitution
\(g=(1-2v)/3,\ \chi^2d=v^2,\ \lambda=0\) gives exactly \(f(v)\).
Since \(v<.6\), the polynomial formula therefore yields
\(|f(v)-K|<M^{-2994}\). The preceding derivative bound implies
\(|v-\chi|\le20 M^{-2994}/\chi\) and then
\[
        |u-1|,\quad |\alpha+2|,\quad |d-1|< M^{-2990}.
\]
This is the affine double end to high accuracy. In particular
on \(0\le X\le1-M^{-1250}\), (6) gives
\[
 |F-(X-1)|,\ |F'-1|,\ |L-X(1-X)^2|,\ |L'-(1-X)(1-3X)|
                          < M^{-2988}.                            \tag{7}
\]

## 4. The double end forces a long side on the left

Consider the segment
\[
          1-10^{-100}\le X\le 1-M^{-1250}.
\]
Here \(t=\gamma s\) satisfies \(dt=dX/\sqrt L\). By (7),
\(\sqrt L/(1-X)\) is within \(10^{-90}\) of one and
\(R=L'/\sqrt L\) within \(10^{-90}\) of \(-2\).
Its scaled length exceeds \(1200\log M\). The left edge is at
scaled time less than 300 from the axis. For this last bound use
\(L\ge .99 X(1-X)^2\) from the axis, by (6) and the bounds
on \(\alpha,d\), and integrate. Throughout the segment,
\[
              0\le h=U_0-\log(G^2p)<10^{-76}\chi .               \tag{8}
\]
For the upper bound use \(|G-m|\le2\chi(1-X)\),
\(|L'|\le3(1-X)\), \(|F'|\le2\), (6) and the formula for \(p\).
The lower bound is the [tangent inequality](EFFECTIVE_BAND.md).

Let \(J\) be the [scaled core interval](SCALED_CORE.md). Let \(b_J\)
be its right endpoint, at scaled time at least \(N/2\). By
concavity of \(U\) in volume, (8) holds between the start of
our segment and \(b_J\), even if the two intervals are disjoint.
The radial estimates of §§1–2 of the scaled core proof apply on
this whole intervening interval after shaving 5 scaled units at each
end. Indeed \(|r|\le3\) by distance from the axes and radial
comparison, and the proof from \(h\le.01\) to (2)–(3) there uses
only this bound, concavity, the field equations and positivity.
Thus \(|R|<10\), and by (3) there and its energy estimate,
\[
   |p_{\rm log}|\le20\cdot10^{-76}\gamma^3,\qquad
   |\log(G/m)|, |(\log G)_s| <10^{-36}\chi ,
\]
where \(p_{\rm log}=U_s\).
At the left trimmed point \(R<0\). We now force a positive region
of large length at the other end.

Use \(q=\sqrt Q\) in the original volume normalization. At the
left trimmed point \(q/a_L=\sqrt L/\gamma<1/\gamma\).
At \(b_J\), the [slope comparison (4)](EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides)
from the right gives \(\log(q/a_R)>-6\cdot10^{13}\).
The right trim of 5 costs at most 8 in log since it is inside
\(J\) where \(|R|<3\). Hence across the trimmed interval
\[
   \int R/2\,dt >1.44N-6\cdot10^{13}-8+\log\gamma>N.
\]
There must be a zero, necessarily unique and upward since
\(R'=2-R^2/2+6(G-m)/\chi\). It has more than \(N/5\) scaled
units on its right. The initial negative segment must therefore
finish before the right trimmed point and gives at least
\(1200\log M-5\) units on the left. At this crossing the same
Riccati comparison as in the scaled core gives the required
\(10^{-30}\) approximation by \(2\tanh(t-t_*)\).
Both sides have length above \(H_*+300\), so the
[two-sided match](EFFECTIVE_ENDS.md#6-two-terminal-matches-from-a-crossing)
proves regularity.

For attachment, keep the two terminal integers of this solution
and vary \(\Delta\) of [the lift construction](EFFECTIVE_STRIP.md#3-construction-for-the-central-lifts)
linearly to zero. At the given match (7) there gives
\(\min T_i^0>H_*+200\), since the actual cut times are at most
one unit shorter than the two preceding lengths by the cut
normalization of §4 of the outgoing proof. The minimum of the comparison lengths
can only increase as \(|\Delta|\) decreases. The proof of §3 there
applies on this entire path. Its length hypotheses use only
\(\min T_i^0>H_*+100\) to bracket the angle matches and obtain
the unique positive radial solution. The order and sign remain
unchanged. At \(\Delta=0\) the log ratio has modulus below 20 by
the cut and phase comparison of §4 there, hence attachment follows
from the strip theorem.

## 5. Cancellation of the small jet near \(G=1\)

This proves (1). In its first case use
\[
 |W_L|=10\chi^3|\lambda|/(3a_L^3)
       > (10/24)\chi^3 M^{-60000} e^{4.32N}>e^{3.1N},
\]
since \(-\log\chi<.2\log M\). Consider the remaining case
\(0<\lambda\le M^{-60000}\) with \(g>.9\) as in §3. Write
\(\mu=\chi^3\lambda\). Then
\[
     1-g<\mu,\qquad |G_x(0)|\le1003\mu,\qquad G_{xx}(0)=\mu .
\]
Use the unscaled inward coordinate \(x\) with unit slope. We claim
the profile extends with \(G>.9\) and \(Q\ge x+x^2\) up to
\[
                         x_e=.01/\sqrt\mu .
\]
Indeed bootstrap \(G>.9\) and \(|G_{xx}|\le 2\mu\).
The former implies \(Q''=6G-2>3\), guaranteeing the bound on
\(Q\) and excluding a terminal axis. The latter gives
\(\int_0^{x_e}|G_x|\le1003\mu x_e+\mu x_e^2<.001\), also
on any shorter interval, so \(G>.99\). For
\(E=G_{xx}^2+GQ(G_{xxx}/G)^2/10\) the exact identity in (2),
now without scaling, gives
\[
  E_x=(G_x/G-5Q_x/Q)(E-G_{xx}^2)\le |G_x|E/G.
\]
Thus \(E<2\mu^2\) from its initial value \(\mu^2\), closing
the bootstrap.

At this point \(q/a_L\ge x_e\) in the original normalization.
It is before \(J\), since \(G>.9\) so far, and at proper distance
greater than one from the axis since \(Q\le x+2x^2\).
The [lower slope comparison (4)](EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides)
applies from **any** such starting point before \(J\) with loss
at most \(6\cdot10^{13}\) in \(\log q\). Indeed the proof counts
at most 1300 in loss before the passage interval \(I\), by
\(r\ge-3\) on the trimmed pieces and \(r>0\) on the remainder.
The first \(1.22\cdot10^{13}+1\) units inside \(I\) cost at most
1.5 per unit. On any subinterval of the rest up to \(J\), the
corrected lower radial bound costs at most
\(3(1.23\cdot10^{13})+1\), including both endpoint corrections.
Consequently at the left edge of \(J\),
\[
            \log(q/a_L)>\log x_e-6\cdot10^{13}.
\]

If both lengths on \(J\) at a crossing exceed \(H_*+300\), the
last paragraph of §4 gives attachment. Otherwise let \(h_0\)
be the shorter length, zero if there is no crossing. The longer
outward direction must be to the right. Indeed §1 of the slope
proof gives in the direction of that longer segment a log slope
ratio above \(A_n-1.6\cdot10^{14}-3h_0-2+\log\gamma>1.44N\)
also for \(h_0\le H_*+300\). Thus it points to the larger axis.
Repeating that estimate with the improved left edge bound gives
\[
             \log(a_R/a_L)>1.44N+\log x_e .
\]
Here the loss along the short segment is at most \(2h_0\), and
the long transfer contributes at least \(A_n-10^{14}-h_0-2\)
before the right cut correction. Since \(a_R<2\), we obtain
\[
     |W_L|> (10/24)\mu x_e^3 e^{4.32N}
           = (10/24)10^{-6}\mu^{-1/2}e^{4.32N}>e^{3.1N}.
\]
This gives the same exclusion throughout the angular range of
the hypotheses.

Run [effective_incoming.py](effective_incoming.py) with SymPy
and assertions enabled. The [recorded checks](effective_incoming_replay.txt)
test the algebra and selected scalar margins. The continuation,
phase matching and attachment deductions are written arguments,
outside Lean.
