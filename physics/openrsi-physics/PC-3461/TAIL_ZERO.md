# High-order AdS surfaces down to zero angular constant

Put \(K_*=32/729\). Use ordered axes, affine normalization of the
volume interval, and include the order-\(n\) affine resonances.
As in [the band result](TAIL_BANDS.md), the order of a non-affine
profile is the number of interior zeros of \(G'''/G\). Write
\(m_\pm(K)\) for the two extra-circle counts in
[the fixed-level theorem](TAIL_STABILIZATION.md).

**Theorem.** There is a finite set \(E\subset(0,K_*)\) and there are
constants \(N,c,C>0\) with the following properties.

1. The integers \(m_\pm(K)\) are bounded on the entire open range
   and are constant on each interval of its complement of \(E\).
   In particular each stabilizes as \(K\downarrow0\).
2. For \(n\ge N\) the **entire** order-\(n\) space at \(K>0\) is
   a smooth surface. It has a completion by a compact surface with
   boundary over \(K=0\). Its topological type, including reflection,
   the marked affine locus and the two signs off that locus, stabilizes
   within each parity. In particular its component count and Betti
   numbers are bounded independently of the order.
3. The unique global maximum \(M_n\) of \(K\) on this surface is
   nondegenerate. All other critical values satisfy
   \[
       0<\operatorname{dist}(K,E\cup\{0\})\le C e^{-cn}. \tag{1}
   \]
   Thus for the full sequence of orders there are only **finitely
   many possible accumulation levels** of fiber changes, including
   the endpoints \(0,K_*\). For \(0<K<K_n\), outside the indicated
   neighborhoods and also at the levels in \(E\), the fiber consists
   of \(1+2(m_+(K)+m_-(K))\) circles with the signs and reflection
   of the fixed-level theorem. Here \(K_n\) is the homogeneous
   resonance level. At \(K\ge K_n\) use
   [the near-extremal list](NEAR_EXTREMAL.md).

The homeomorphisms in part 2 need not respect interior values of
\(K\). These results do not give the number of critical levels in
a shrinking interval in (1), the numerical values of \(m_\pm\) in
general, or connectedness. The boundary added in part 2 is a
parameter-space completion. No regular horizon is assigned to its
points. In particular, distinct rescaled end data can distinguish
points with the same unscaled limit.

Only the end \(K\downarrow0\) is new here. Use the constructions of
[FIXED_K_TAIL.md](FIXED_K_TAIL.md), [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md),
[TAIL_BANDS.md](TAIL_BANDS.md), [ADS_COMPONENTS.md](ADS_COMPONENTS.md)
and [ADS_PASSAGE.md](ADS_PASSAGE.md). The last two treat fixed
order. We will use their **local** results on jets and passage
through \(G\simeq1\), and prove the required compactness and
coverage with the order tending to infinity. In particular we
cannot use a bound on the variation of \(G\) from a fixed nodal
count. The [algebra checks](verify_tail_zero.py) cover the limiting
equilibria and flux, the three jet faces and the scale derivatives.

## 1. Complete limiting trajectories

In inward orientation at an axis, or in an oriented interior segment,
use
\[
 \begin{gathered}
 q=\sqrt Q,\quad x_s=q,\quad R=Q_x,\quad r=R/q,\quad
 F=\log G,\quad B=\log P,\quad L=P/G,\quad J=K/(G^3L^2),\\
 f=F_s,\quad b=B_s,\quad p=2f+b,\quad
 a=qf,\qquad d=q(f+b),\qquad U=2F+B=3F+\log L .
 \end{gathered}
\]
Where a logarithm ceases to exist in a limit, retain the velocities
as state variables. The compact part of the state is
\((G,L,J,r,f,b)\), with polynomial equations
\[
 \begin{aligned}
 G_s&=fG,& L_s&=(b-f)L,& J_s&=-(f+2b)J,\\
 r_s&=6G-2-r^2/2,&
 f_s&=2G-2+L-rf/2,& b_s&=2G-L+J-rb/2 .
 \end{aligned} \tag{2}
\]
The remaining scale satisfies \(q_s=rq/2\). We have
\[
 \begin{aligned}
 rp&=Z+6G+L+J-4,\qquad Z=p^2-3pf+3f^2,\\
 (p/q)_s&=-Z/q,\quad a_x=2G-2+L,\quad d_x=4G-2+J,\quad
 X:=R-\tfrac32d,\qquad X_x=1-\tfrac32J .
 \end{aligned} \tag{3}
\]
In particular \(U\), when defined, is monotone on each side of
at most one maximum.

For a sequence of regular profiles with \(K\to0,\ n\to\infty\),
total \(s\)-length tends to infinity by the
[uniform zero separation](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound).
The bound \(0<G<1\) follows from the log equation at a maximum,
also at an axis. The scalar inequality \(r_s\le4-r^2/2\) bounds
\(r\) on segments a fixed positive \(s\)-distance from both ends
by forward and backward comparison. Then (3) bounds all of
\(f,b,L,J\). Hence translates with both distances tending to
infinity have subsequential limits on the entire real line, by
(2). The mode used in counting zeros, including the regular mode
on an affine resonance, has the equation
\[
     Y_{ss}+\left(\tfrac{35}2G-\tfrac52-\tfrac{35}{16}r^2\right)Y=0
     \qquad (Y=q^{7/2} W).                                      \tag{4}
\]

Consider any full-line solution of (2)–(3) with bounded state,
\(0\le G\le1,\ L,J\ge0,\ G^3L^2J=0\). Use the four equilibria
\[
 \begin{array}{c|rrrrrr}
       &G&L&J&r&f&b\\ \hline
 E_\pm &1/2&1&0&\pm\sqrt2&0&0\\
 A_\pm &1&0&0&\pm2\sqrt2&0&\pm\sqrt2
 \end{array}
\]
where \(A_\pm\) label the states with vanishing \(L\).
The only possibilities besides the equilibria are
\[
   E_-\longrightarrow E_+,\qquad
   A_+\longrightarrow E_+,\qquad
   E_-\longrightarrow A_- .                                  \tag{5}
\]
The first connection is exactly \(G=1/2,\ L=1,\ f=b=0\) with
\(r=\sqrt2\tanh((s-s_0)/\sqrt2)\). The last two are reversals
of each other.

In fact \(G\) is bounded below by a positive constant. Otherwise a
translated limit has \(G\equiv0\), impossible by \(r_s=-2-r^2/2\).
The same argument gives a uniform lower bound in any collection
with a common state bound. If \(L=0\) anywhere it vanishes identically.
Then \(a_x=2G-2\le0\). If \(a>0\) somewhere, \(G\) increases on
the entire earlier half-line and its limit there is strictly less
than 1. Any translate to that end has constant \(G>0\), which
requires \(f=0,\ G=1\). The same contradiction applies for
\(a<0\) using the later half-line. Thus \(G=1,\ f=0\). Now
\(rp=p^2+2+J\) forces \(|r|\ge2\sqrt2\). Boundedness in both
directions in (2) gives precisely \(A_\pm\).

Otherwise \(L>0,\ J=0\). The two limits of \(U\) exist, finite or
\(-\infty\), since \(U\) is bounded above and eventually monotone
at either end. At a finite limit every further translate has
constant \(U\), whence \(Z=0,\ G=1/2,\ L=1\). There \(r\) tends
to one of \(\pm\sqrt2\) by the scalar equation as in
[the long-interval proof, §1](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
At an infinite limit \(L\to0\), so the translates give \(A_\pm\),
necessarily \(A_+\) at the left or \(A_-\) at the right by the
sign of \(p\). If either end has type \(A\), the other cannot
have \(q\to0\). Indeed \(q\to0\) at the \(A\) end, and
\(X=O(q)\) with \(X_x=1\) throughout. This gives the last two
alternatives in (5). With both \(U\) limits finite, the
[full-line argument](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
applies with \(m=1/2,\ \gamma=1/\sqrt2,\ \omega=\sqrt{15/8}\).
For clarity, if \(r\) tends to \(-\sqrt2\) at the left, then
\(p/q\) starts from zero and the equal limits of \(U\) force
constancy. If it tends to \(\sqrt2\), then \(q\) decays exponentially
there. For the actual \(W=G'''/G\) in (4), \(Y,Y_s=O(q^{1/2})\)
since \(q^3W\) and its \(s\)-derivative are bounded expressions
from (2). The potential tends to \(\omega^2>0\), precluding
exponential decay of a nonzero solution by the oscillator energy.
Thus \(W=0\), and \(QW_x+3Q_x W+10G_{xx}=0\) gives affine \(G\).
Its equal limits make it constant. The log identities giving (4)
and this last first-order identity remain valid at \(J=0,L>0\),
as in [the exterior construction](ADS_COMPONENTS.md#10-finite-possibilities-at-the-degenerate-end).

### Finitely many connections from \(A_+\) to \(E_+\)

For these solutions \(J=0\), and we may choose \(x=X\), ranging
from zero to infinity. At the left \(X/q=r-3(f+b)/2\to1/\sqrt2\),
so they have precisely the incoming behavior of
[(26)–(28) of the component proof](ADS_COMPONENTS.md#two-analytic-amplitudes).
In particular in \(\log x\) time they have the analytic two-amplitude
germs there with coefficients \(A<0,\ B_1>0\) for exponents
\(\nu=(\sqrt5-1)/2,\ 1\), respectively. The sign of \(A\)
also follows directly from \(G\le1\) and the positive \(G\)
coefficient of the \(B_1\) term. Set \(A=-1\) by scaling.

We give the compactness detail needed for isolation. In any such
connection \(|r|\le2\sqrt2\) by the scalar bound on the whole
line, so (3) gives common bounds. Normalize instead by time
translation at the first exit from a small ball about \(A_+\)
whose closure contains no other equilibrium. A subsequential
full-line limit at such exits is a nonconstant connection by (5),
and its limit at \(-\infty\) must be \(A_+\). Convergence to
\(A_+\) before the exit is uniform, since translating to any
counterexample arbitrarily far back would give an entire orbit
in the closed ball distinct from \(A_+\). The same conclusion
at the positive end, after passage to this subsequence, follows
because the limit tends to \(E_+\) and no nonconstant connection
starts there. Explicitly, departure from successively smaller
distances to \(E_+\) to the boundary of a fixed small ball
would give, at first exit, a nonconstant full-line limit with
its entire past in that ball.

Set \(x=1\) at the exit by scaling. On the left, \(x_s/x=q/X\)
is close to \(\sqrt2\) in the ball. Thus we have the required
uniform convergence in the \(\log x\) coordinates of the germ
construction, and its amplitude continuity applies. It follows
that \(B_1(-A)^{-1/\nu}\) ranges in a compact subset of
\((0,\infty)\). This scale-independent parameter specifies an
entire connection by the germs. Near every such parameter,
propagate the germs a fixed finite distance to an incoming cut
close to \(E_+\) and impose its analytic forward stable graph,
as in [the stable graph construction](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
The construction uses \(F,U,r,p,\Gamma\) there, with
\(\Gamma=(q^2G_{xx}/G,q^3W)\), and is regular at \(K=0\) since
\(G,L>0,\ D_U=2\gamma^2>0\) in the equilibrium coordinates of
the tail proof. This graph is necessary locally by the no-exit
argument at \(E_+\) and sufficient by forward convergence.
Positivity and \(G<1\) persist on the compact intervening piece
and at the two ends. The strict inequality at a finite point
follows from the maximum test since \(L>0\).
Hence the compact parameter set is locally an analytic zero set
in the positive line. An accumulation point would give interior
by the identity theorem. That interior would also be relatively
closed by the same theorem, contradicting compactness. There
are therefore only finitely many such connections up to translation
in \(s\), with no simplicity assumption.


## 2. Limiting caps and decomposition of long profiles

Normalize to unit slope at a chosen axis \(x=0\), separately at
each axis when discussing the two caps. Use jet coordinates
\[
 g=G(0),\quad P_0=G_x(0)+2g(1-g),\quad
 D_0=G_{xx}(0)+2(1-g)(P_0-g),\qquad K=2gP_0D_0 .            \tag{6}
\]
All three factors are positive before taking the limit.
The name \(P_0\) denotes this jet even at \(g=0\), where it need
not equal the limiting interior value of \(P\).

The three jets remain bounded. Indeed on \(0\le x\le1/2\)
we have \(x-x^2\le Q\le x+2x^2\). The actual \(W\) satisfies
\((Q^4W_x)_x=(6-28G)Q^3W\), whose solution with axis value
one stays uniformly close to one on a sufficiently short
fixed segment, by integration twice. At the far end of that
segment \(W\) is bounded by (2)–(3), since \(q^3G'''/G\)
uses only bounded state variables there. Hence \(W(0)\)
is bounded and \(3W(0)=-10G_{xx}(0)\). Also \(G_x(0)\) is
bounded by integrating \(G'''=GW\) and using \(0<G<1\).
The analytic [axis construction](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
now gives smooth convergence of the scalar germs in a subsequence.
For each finite positive time in \(s\), \(q\) stays bounded above
and away from zero locally by its evolution after a short germ.
The polynomial equations give a limiting cap on \(0<s<\infty\).
It has \(G>0\) there, since \(G\equiv0\) would force finite-time
blowup of \(r\). All translates far out on this cap have the
bounds and classification of §1.

If \(L>0\) on the cap, then \(J=0\). At \(s\to\infty\) its
\(U\) has a finite limit or tends to \(-\infty\), giving
\(E_\pm\) or \(A_-\), respectively, by the same argument as
in §1. At the axis the simple-end argument of
[the component analysis, §2](ADS_COMPONENTS.md#when-l0-j0)
applies locally. To recall the details, \(\int L\,dx\) is
bounded near the axis by (3), \(a=O(|R|+q)\), and the energy
bound. The order \(\alpha\) of \(G\) is 0, 1 or 2 by
\(G'''=GW\). Formula
\[
          P=2G(1-G)+(QG_x)_x-QG_x^2/G
\]
extends analytically. The order \(\alpha'\) of \(P\) is at least
\(\alpha\) by integrability of \(L\), and (3) gives
\(\alpha^2+\alpha\alpha'+(\alpha')^2=2\alpha+\alpha'\).
Thus the possible orders are \((0,0),(0,1),(1,1)\).
In each case exactly one factor in (6) vanishes. For \((0,1)\),
\(P_x(0)=2D_0\), and for \((1,1)\),
\(D_0=2P_0 L(0)>0\) as in
[the simple-end dichotomy](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors).
We call these **face** data.

A cap tending to \(E_-\) must be affine by the decaying \(q\)
argument for (4) at the far end. It is the unique double end
\[
          Q=x(1-x/2)^2,\qquad G=x/4,\qquad
          (g,P_0,D_0)=(0,1/4,1/2).                           \tag{7}
\]
Indeed \(Q\) is cubic with a double zero where
\(Q_{xx}=1\). Write \(\mathcal D\) for this cap.

If \(L=0\) on the cap, \(a\) is nonincreasing so \(G\) has
a limit at infinity. It is 1 by translation and §1. The limit
state is \(A_+\) or \(A_-\). The latter would give a double
zero at a finite \(x\), impossible by the constant
\[
 C=R^2-2R x_*-2x_*^2-\tfrac32 Q(6G-4),\qquad
 a=(R-4x_*)/3,\qquad x_*=x+(1-3\alpha)/4 ,
\]
which is positive at the axis and zero at such an end. These
identities are [the \(L=0\) identities](ADS_COMPONENTS.md#when-l0).
Consequently the cap tends to \(A_+\) and its \((G,Q)\) is
one of the [three unit-slope half-lines](ADS_COMPONENTS.md#9-uniqueness-on-the-half-line).
Exactly one of the three factors in (6) is positive, respectively
\(g,P_0,D_0\) at initial orders \(\alpha=0,1,2\). This follows
from the cap equations as in
[the end rescaling](ADS_COMPONENTS.md#7-the-end-rescaling-and-a-second-finiteness-theorem).
Call these **vertex** data. The other log velocities need not be
determined by the two scalar functions at such a limit.

### How many transitions can occur?

Call times deep if their distances to both axes tend to infinity
along the sequence. The list (5) has sources \(A_+,E_-\) and
sinks \(E_+,A_-\), with no intermediate vertex. If at some deep
times the state tends to a sink, all later deep times tend to
the same sink. Otherwise first exit from a small fixed ball about
it would give a nonconstant full-line limit with its whole past
in the ball. This is impossible by (5). The analogous assertion
holds backwards at a source.

If a deep translate is nonconstant, its far past and far future
approach a source and sink. Thus outside bounded lengths about
the axes and about this translate, the trajectory lies as close
as desired to its indicated source on the earlier segment and
sink on the later segment. For instance, for any sequence of
deep points with time difference tending to \(+\infty\) from
the chosen translate, select between them a diagonal sequence
tending to the sink and apply the preceding assertion. This
also identifies the long-time limits of the two inward caps
by a diagonal choice, with time reversal at the right.
If no deep nonconstant translate occurs, pass to a subsequence
with a given equilibrium limit at the middle time. Every deep
sequence then approaches this same equilibrium, since a change
would supply a deep point outside fixed disjoint balls about
the equilibria.

A single long part at \(A_+\) or \(A_-\) is impossible. The
potential in (4) is \(-5/2\) there, giving at most one zero on
the long part by integration by parts, and the bounded pieces
have bounded counts by separation. These observations give exactly
the following alternatives, allowing reversal.

* **Two long sides.** The deep transition is \(E_-\to E_+\).
  Both inward caps tend to \(\mathcal D\).
* **One long side, face case.** The deep limit is \(E_+\).
  The incoming left cap tends to \(E_+\), and the right cap
  is \(\mathcal D\) in the limit.
* **One long side, vertex case.** There is an \(A_+\to E_+\)
  connection between a long \(A_+\) part and a long \(E_+\)
  part. The left cap has vertex data, and the right cap is
  again \(\mathcal D\) in the limit.

In this description the terms “one long side” and “two long
sides” refer only to the regions near \(E_\pm\), where the
oscillation count grows. In the first case the central crossing
\(r=0\) is unique deep in the interval by the explicit connection
and (2). The negative potential on the long \(A_+\) part also
shows that only a bounded number of zeros can be contributed
before the incoming \(E_+\) segment in the vertex case.


## 3. Matching away from the vertices

We specify the uniformity at \(K=0\) of the angle and length
matching. Keep the notation
\[
 \begin{gathered}
 K=8m^3(1-m)^2(1-2m),\quad m>1/3,\qquad
 \gamma=\sqrt{3m-1},\quad \omega=\tfrac12\sqrt{25-35m},\\
 a_n=(n+1)\pi\gamma/\omega,\qquad e_n=e^{-a_n},\qquad
 \mathfrak r=\log(k_R/k_L)
 \end{gathered}
\]
of the [band proof](TAIL_BANDS.md). The upper root is analytic
through \(K=0,\ m=1/2\), and the rates are bounded away from zero.
Use the two nonvanishing jet factors on each face as coordinates
at fixed \(K\), solving (6) for the third. The compact pieces
here admit analytic extensions to small complex neighborhoods
in these variables, without requiring the exterior data at
\(K=0\) to be regular positive data at the axis.

### Regular end surface near the double end

The [end surface argument](FIXED_K_TAIL.md#the-end-surface)
holds through (7). In detail, use the finite outer segment
of that affine cap from the axis to the cut \(p=-p_0<0\)
in **outward** orientation, with \(p_0\) fixed sufficiently
small. The small-\(p\) affine asymptotic used to get this
transverse cut in the tail proof has coefficient
\((2-m)/(m(1-m))>0\) also at \(m=1/2\).
The left or right jet germ is analytic in \((P_0,D_0,K)\).
The proper time to a fixed small \(x>0\) is analytic in the
jets by \(Q/x>0\). From that point to the cut the equations
in positive \(G,L\) are nonsingular. To check immersion at
fixed \(K\), a variation giving zero section data in
\((r,\Gamma)\) can have only the effect of coordinate
translation and scaling on the scalar data
\((Q,R,G,G_x,G_{xx},W)\). Indeed at \(p=-p_0\) the energy
coordinates \((r,p,\Gamma)\) are regular by
[the equilibrium determinant](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile),
and \(q\) and the section position give the omitted scale and
translation. The scalar data at the cut determine their
variation up to the axis by interior uniqueness and continuity
of the jets there. The fixed axis position and slope eliminate
both coordinate variations. This proves immersion, as in
[the passage proof](ADS_PASSAGE.md#the-section-approached-from-the-opposite-end).

The signed radial variable \(\lambda=G_{xx}(0)=D_0-2(1-g)(P_0-g)\)
in inward unit-slope coordinates cuts out the affine curve
transversely at (7), since \(\partial_{D_0}\lambda=1\) at \(K=0\).
The axis mode divided by \(\lambda\) extends by the linear mode
equation and \(W(0)/\lambda=-10/3\). Its angle lift is fixed
through the axis germ even at a vanishing \(G(0)\). Indeed
\(G_{xx}/\lambda\to1\) and
\[
      \frac{q^3W}{q^2G_{xx}/G}=\frac{qGW}{G_{xx}}
\]
has the required sign at small positive inward distance and
tends uniformly to zero. Thus the end surface, including its
signed radius, phase and positive scale factor, has precisely
the nonvanishing derivatives and analytic extensions used in
the tail proof. At nearby \(K>0\) the three jet factors are
strictly positive. Positivity through the cap follows as in
[the passage proof, §5](ADS_PASSAGE.md#coverage-of-the-local-description).
In brief, \(Q\) remains positive by the jet construction, and
from an interior positive piece a first zero of \(P\) with
\(G>0\) contradicts \(K>0\). At a first zero of \(G\) the
reconstruction formula for \(P\) in §2 gives \(P<0\) nearby,
since \(G\) has order one or two by \(G'''=GW\).

### Uniform range of the two-sided calculation

All other inputs of
[the two-sided proof, §§2–5](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing)
are now regular through \(m=1/2\). In particular \(G,L>0\)
on the central reference segment, the determinant for
\((r,p,\Gamma)\) is
\((6-8m)(6-8m+2\gamma^2)>0\), and the rotating frequency
is positive. The central integral used in the amplitude
equation is positive on every nonzero initial direction by
the same velocity argument. The signed end transfer has
nonzero derivative by the preceding paragraph. Thus every
sequence in the first case of §2 uses exactly those charts,
with both times diverging and with
\(a_n-|\mathfrak r|\to+\infty\). Conversely, along any sequence
with \(a_n-|\mathfrak r|\to+\infty\), the two-sided construction
gives one profile of each sign, with an invertible matching
derivative, for all sufficiently late indices. The bounded
derivative of the first-axis data in \(\mathfrak r\) on those
charts, proved in
[the cut argument](TAIL_BANDS.md#2-a-fixed-analytic-cut),
applies now to the jets. It only uses inversion of the limiting
matching derivative and the finite end maps.

### Analytic one-sided test on a face

Near every limiting incoming face cap tending to \(E_+\), take
a sufficiently late fixed finite \(s\)-cut. In the positive
interior variables the cut data are analytic functions of
the two face coordinates \(A\) and \(K\), by the same initial
propagation as above. Write \(\Phi=p_i-P_s(r_i,\Gamma_i)\)
for the signed difference at this cut from the forward stable
graph, positive for excess velocity. The [one-sided test](TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme)
on a neighborhood of these data is
\[
           \Phi(K,A)+e_n c_n(K,A)=0,\qquad
           \mathfrak r=a_n+\mathcal R_n(K,A).                  \tag{8}
\]
Here and below the second equality is for matched points.
There are analytic limits \(c_\infty>0,\mathcal R\), with
\(c_n\to c_\infty,\ \mathcal R_n\to\mathcal R\) in \(C^1\)
on a smaller compact neighborhood, including \(K\) derivatives.
These statements follow from the
[uniform phase-time construction](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
since the initial and end maps and all rates satisfy its
hypotheses, with angular lift from the divided mode as above.
To spell out the analytic input, on the long segment use time
multiplied by \(\omega(K)\), so the rotation has frequency one.
The contraction bounds use only \(\Re(\gamma/\omega)\) bounded
below and a bounded additive change in the phase length
\((n+1)\pi\). The bounded holomorphic extensions on uniform
neighborhoods used there therefore hold also here. They give
bounded derivatives of every fixed order on smaller neighborhoods.
Every match for nearby positive \(K\) gives an actual profile
by positivity on the finite ends and the positive log chart
in between. Conversely every sequence in the second case of
§2 uses (8) eventually by smallness on the long part and
uniqueness of the boundary problem. In particular
\(\mathfrak r-a_n=O(1)\) there.

The only affine incoming face cap tending to \(E_+\) has
\(G=1/2,\ L=1,\ Q=x+x^2/2\) at \(K=0\). Here
\((g,P_0,D_0)=(1/2,1/2,0)\). The affine curve at \(K=0\)
is \(P_0=g\) locally and \(\lambda=0\) is transverse in
the axis plane. Its \(G_x(0)=g(2g-1)\) has nonzero derivative
in \(g\). Thus the derivative of \(\Phi\) along this curve
is nonzero. Indeed the variation has a nonzero linearly
growing term in \(G\) at infinity, while a stable variation
decays in the state coordinates. The reference \(G\) is
constant, so using a varying \(s\) coordinate makes no change
in this calculation. This proves the affine intersection
test through zero.


## 4. A one-sided test at each vertex and connection

In the third case of §2 fix one of the three incoming vertices
and one of the finitely many limiting \(A_+\to E_+\) connections.
Use [the passage coordinates](ADS_PASSAGE.md#intrinsic-section-and-flow)
near \(A_+\), now going from the vertex to this connection.
The section \(L=s_0\) for a small fixed \(s_0>0\) on the
connection has analytic coordinates \((z,j,h,K)\) of
[the normal form](ADS_PASSAGE.md#2-analytic-coordinates-near-5).
Here \(j,h\) refer only to those section coordinates.
At \(j=h=K=0\) we are on the unstable plane of \(A_+\).
Write \(z_0\ne0\) for the chosen connection there. Different
connections give different \(z_0\) for a common sufficiently
small \(s_0\), by uniqueness. The orientation of this section
is towards increasing \(L\).

### The incoming graph

The [local passage estimate](ADS_PASSAGE.md#4-the-passage-estimate)
gives a graph \(h=H(z,j,K)\) with
\[
 \begin{gathered}
 t_*^2=a(z)j^2+b_0 K,\qquad
 H=c_h(z)t_*^\beta(1+o(1)),\qquad a(z),b_0>0,\quad c_h(z)\ne0,\\
 \beta=\begin{cases}
        (1+\sqrt5)/2&\alpha=1,2,\\
        \sqrt5&\alpha=0 .
       \end{cases}                                             \tag{9}
 \end{gathered}
\]
Here \(a(z)=1/c_j(z)^2\) and \(b_0\) is the inverse square
of the positive constant called \(\omega\) in
[(3)–(4) of the passage proof](ADS_PASSAGE.md#the-regular-shooting-variables),
which differs from the rotation frequency used in (8).
All asymptotics are local in \(z\), uniform up to the two
faces \(K=0,\ j\ne0\). In addition to
[(19) of that proof](ADS_PASSAGE.md#5-reduction-to-an-irrational-power)
we need the \(K\) derivative. The resulting estimates are
\[
 \begin{aligned}
 H_z&=O(t_*^\beta),\\
 H_j&=\beta c_h(z)a(z)j\,t_*^{\beta-2}+o(t_*^{\beta-1}),\\
 H_K&=\tfrac12\beta c_h(z)b_0\,t_*^{\beta-2}
                                   +o(t_*^{\beta-2}).           \tag{10}
 \end{aligned}
\]
Indeed the incoming variables satisfy
\[
 j=\epsilon(c_j(z)\rho+o(1)),\quad
 K=\epsilon^2(1-\rho^2)/b_0,\quad
 h=\epsilon^\beta(c_h(z)+o(1)),\qquad -1\le\rho\le1
\]
with error control after
\(\partial_z,\partial_\rho,\epsilon\partial_\epsilon\).
The Jacobian in \((\epsilon,\rho)\) of \((j,K)\) is
\(-2c_j(z)\epsilon^2(1+o(1))/b_0\). Hence also
\(t_*^2\partial_K\), along with
\(t_*\partial_j,\partial_z\), is a bounded combination of
the controlled derivatives, which proves (10). At fixed
\(z,K>0\) the coordinate \(j\) is strictly increasing in
\(\rho\), since \(K_\epsilon>0\) in the interior and the
Jacobian has this sign. On \(K=0\) the two signs of \(j\)
come from \(\rho=\pm1\), each monotone in \(\epsilon\).
These formulas show that the graph covers an entire small
neighborhood in \((j,K)\in\mathbb R\times[0,\infty)\),
apart from \(j=K=0\), where we extend by \(H=0\).
More explicitly one may first take \(0<\epsilon<\epsilon_0\).
At fixed small positive \(K\), the limiting values of \(j\)
at \(\epsilon=\epsilon_0\) on the two sides are bounded
away from zero with opposite signs. In coordinates
\((z,j,\sqrt K)\) the extension is \(C^1\) by (10), and is
analytic in \(z,j,K\) off \(j=K=0\).

We justify applying the passage estimate here. Its incoming
analysis uses only the three half-lines, the local jet construction,
and a nonzero outgoing \(z\) near a given unstable orbit. The
connection has exactly this orbit on its incoming end by §1.
In the third case of §2 the initial vertex jets converge. Hence
the analytic incoming section \(L/\epsilon=M\) of
[the incoming-data construction](ADS_PASSAGE.md#3-the-incoming-data)
persists for a fixed sufficiently large \(M\). On each bounded
unit-slope \(x\) interval beyond that crossing, subsequences in
\(\rho\) give the corresponding limiting stable orbits near
\(A_+\) by that construction. On the outgoing side the section
\(L=s_0\) persists by transverse convergence on the connection.
Between these sections the state stays in the required small
neighborhood with \(L\) increasing. Otherwise a sequence of
violations has either bounded time from the axis, bounded time
back from the outgoing section, or both distances diverging.
The first case is the incoming convergence, the second is
convergence to the connection, and the third is uniform
closeness to \(A_+\) from §2. Choose \(M,s_0\) with strict
margins. Near \(A_+\), \(X/q\to1/\sqrt2\) and
\((\log L)_s\to\sqrt2\), so the normalized coordinates and
the monotone time used in the passage estimate apply. Thus
the uniqueness of that local passage gives coverage of every
such sequence. Conversely the positive graph data with \(K>0\)
give actual incoming pieces, by
[the reconstruction and positivity argument](ADS_PASSAGE.md#coverage-of-the-local-description).
The same section construction is analytic at \(\rho=\pm1\)
when \(\epsilon>0\). There the jets on the corresponding
faces give the limiting scalar pieces, with \(L>0\) in the
interior by the positive section and multiplicative evolution.

The chart in \((z,j,K)\) is equivalent to actual first-axis
jet coordinates wherever \(t_*>0\), locally through the two
faces. Indeed the two small jet factors recover
\(\epsilon,\rho\), and the section data recover \(z,j\).
Conversely the passage reconstructs the jets analytically
there. The incoming and outgoing sections on the chosen
passage are fixed by the local crossing construction and
monotonicity between them. In particular the same jets cannot
give two different nearby outgoing values \(z\). This also
keeps the charts at different connections disjoint for small
\(t_*\), using common local sections.

### The outgoing analytic equation

In the full section \((z,j,h,K)\), propagate over a fixed
finite segment of the reference connection to a cut sufficiently
near \(E_+\). This gives an analytic stable test
\(\Phi(z,j,h,K)\) as in (8), with
\[
      d_{z,j,h}\Phi(z_0,0,0,0)\ne0,\qquad
      z_0\text{ isolated in }\{\Phi(z,0,0,0)=0\}.              \tag{11}
\]
For the derivative, the section is transverse to the vector field
at fixed \(K\), and the tangent space of the stable hypersurface
contains that vector field by invariance. The differential of
its defining graph function therefore cannot annihilate the
propagated section. Isolation is the finiteness in §1. Indeed
a nearby unstable orbit lying on this stable graph is another
connection with the strict sign at its incoming end and the
required positive interior.

Here \(\Gamma\) never vanishes on the reference connection.
Otherwise \(G\) would be affine in \(x\) by the linear
\(\Gamma\) system, impossible for the two different finite
limits on \(0<x<\infty\). Thus (8) on this section gives the
exact local matching condition
\[
 \boxed{\quad
       \Phi(z,j,H(z,j,K),K)+e_n c_n(z,j,H(z,j,K),K)=0
       \quad}                                                   \tag{12}
\]
with \(c_n\) positive analytic units on the **full section**
having the same uniform convergence and derivative bounds as
in (8). To check the order convention, take a local angle
of \(\Gamma\) near the outgoing section point. On the incoming
graph the initial mode cannot vanish since the vector at this
section is nonzero. The sign of its initial jet \(\lambda\)
is constant. The lift for the mode divided by \(\lambda\)
differs from the local angle by a fixed integer multiple of
\(\pi\). Indeed the difference is continuous on the connected
incoming parameter box in \(z,\epsilon,\rho\) with
\(\epsilon>0,\ |\rho|<1\). Use this integer in the analytic
angle on the full section. No estimate of a derivative of
the time taken to reach the section is required. The rest
of the phase and length proof is exactly (8), since this
angle and the section-to-cut segment are regular. All roots
with \(K>0\) give profiles, and the third case of §2 guarantees
the converse locally.

The scale in (12) requires separate attention only for the
log slope ratio. With the first slope one, let \(q_{\rm sec}\)
be \(q\) at \(L=s_0\). The same scale calculation as in (8)
gives
\[
              \mathfrak r=a_n+\log q_{\rm sec}+O(1).           \tag{13}
\]
On every sequence tending to \(j=K=0\) in this chart,
\(q_{\rm sec}\to\infty\). Indeed \(q\) at the incoming crossing
is bounded below, the passage has unbounded \(s\)-length
since \(L\) grows from \(M\epsilon\) to \(s_0\) with bounded
log derivative, and \(r\) is bounded below by a positive
constant throughout it. In particular the vertex case can
never intrude into the two-sided range at large order.


## 5. The vertex test with a small varying level

This step separates regularity of the **whole surface** from that
of its fixed-\(K\) curves. In (12) we also allow convex interpolation
between two large orders, say \(n_1,n_2\), of the same parity.
Use weights \(\xi_i\ge0,\ \xi_1+\xi_2=1\), independent of the
section variables, and put
\[
     \sigma=\sum_i \xi_i e_{n_i},\qquad
     B_*=\sum_i \xi_i e_{n_i} c_{n_i}.
\]
A single order is allowed. Take both orders to infinity, uniformly
in the weights. On the full section \(B_*\asymp\sigma\), and
its derivatives in \(z,j,h\) are \(O(\sigma)\). For any
\(0<\theta<1\) we have \(\partial_K B_*=o(\sigma^\theta)\),
since
\[
     \frac{\xi_i(n_i+1)e_{n_i}}{\sigma^\theta}
           \le (n_i+1)e_{n_i}^{1-\theta}\longrightarrow0 .
\]

Consider a sequence of zeros of \(\Phi+B_*\) restricted to (9)
with \((z,j,K)\to(z_0,0,0)\), \(K\ge0\). We claim the following.

* The total differential is nonzero for \(K>0\).
* On the face \(K=0\), the differential in \(z,j\) is nonzero.
  At \(j=K=0\) even its \(z\) derivative is nonzero.
* For \(K>0\), the \(z,j\) differential is nonzero if
  \(\sigma=o(t_*^\beta)\).

All three statements mean nonvanishing eventually along the
specified sequences. If \(\Phi_z\) or \(\Phi_j\) is nonzero
at the limiting point, use (10) directly for the first, second
away from \(j=0\), and third claims. At \(j=K=0\), (11) implies
that the analytic function \(\Phi(z,0,0,0)\) has an isolated
root. Its logarithmic derivative diverges in absolute value
there and the \(z\) logarithmic derivative of \(B_*\) is bounded.
This proves the assertion there in every case.

Otherwise (11) gives \(\Phi_h\ne0\). Put \(v=z-z_0\). By
implicit solution for \(h\) the restricted equation becomes
\[
     N(v,j,K)+\eta(v,j,K)=H(z,j,K),                              \tag{14}
\]
with \(N\) analytic, \(N(v,0,0)\) having an isolated zero at zero,
and
\[
 |\eta|\asymp \sigma,\qquad
 |\eta_v|+|\eta_j|=O(\sigma),\qquad \eta_K=o(\sigma^\theta)
                                      \quad(0<\theta<1).
\]
Indeed \(N\) solves the unperturbed equation, and subtraction
of the implicit equations and their derivatives gives these
bounds using the nonvanishing \(h\) derivative. For the last
claim of the list, a zero with both tangential derivatives
zero and \(\sigma=o(t_*^\beta)\) would give precisely the
forbidden sequence in
[the irrational-power test (20)](ADS_PASSAGE.md#an-analytic-critical-point-test)
by (9)–(10). Here and below freeze \(a=a(z_0),\ b=b_0\)
and write \(d^2=aj^2+bK\), so \(d/t_*\to1\). This replacement
does not change any of the ratios in that test.

We now prove the first two claims with \(d>0\). Assume the
corresponding derivatives of (14) vanish, using all three
variables for \(K>0\) and only \(v,j\) when \(K=0\).
Take a subsequence in one of the following cases.

**Dominant level.** If \(d^\beta=o(\sigma)\), then
\[
       |N|\asymp\sigma,\qquad
       \frac{v N_v}{N},\ \frac{jN_j}{N},\ \frac{K N_K}{N}
                         \longrightarrow0 .
\]
For the last ratio use \(K=O(d^2)\) and take \(\theta\)
sufficiently close to 1. On the face the numerator is zero.
These limits are impossible for an analytic \(N\) vanishing
at zero. Indeed select an arc tending to the origin on the
graph of the ratios with these same limits. Taking the logarithmic
derivative along the arc and multiplying by its parameter gives
on the left the positive order of \(N\), and on the right a
sum of zeros.

**Comparable or smaller level.** Suppose
\(\sigma=O(d^\beta)\). For \(K>0\), (9)–(10) and the derivative
assumptions give
\[
 \begin{gathered}
 |N|=O(d^\beta),\qquad
 N_K=(\beta b c_h(z_0)/2+o(1))d^{\beta-2},\qquad
 vN_v=o(d^\beta),\\
 jN_j=\beta c_h(z_0) a j^2d^{\beta-2}+o(d^\beta).
 \end{gathered}
\]
The estimate on \(\eta_K\) used here follows by choosing
\(\beta\theta>\beta-2\). The case \(\beta<2\) is already
impossible by boundedness of \(N_K\). For \(\beta>2\), pass
once to a subsequence to fix the finite limits
\[
 \lambda=\lim aj^2/d^2,\qquad
 C_0=\lim N/(d^2 N_K).
\]
We have
\[
 \frac{vN_v}{d^2N_K}\to0,\quad
 \frac{jN_j}{d^2N_K}\to2\lambda/b,\quad
 \frac{K}{d^2}\to(1-\lambda)/b .                              \tag{15}
\]
For **any** rationals \(0<d_-<\beta-2<d_+\), select an arc
with these same limits, including \(C_0,\lambda\), and
\(d^{d_+}\le |N_K|\le d^{d_-}\).
Use a parameter \(t\) tending to zero. Write \(\operatorname{ord}\)
for order in \(t\). By the chain rule and (15),
\[
          \lim\frac{t\,dN/dt}{d^2 N_K}
                          =\frac{2}{b}\operatorname{ord}d>0.   \tag{16}
\]
In fact the \(j\) term contributes
\(2\lambda\operatorname{ord}d/b\), since if \(\lambda>0\)
the order of \(j\) equals that of \(d\). The \(K\) term
contributes \(2(1-\lambda)\operatorname{ord}d/b\) since if
\(\lambda<1\) its order is twice that of \(d\). The \(v\)
term contributes zero. An identically zero coordinate always
contributes zero.

It follows that \(N\) is not identically zero on the arc,
\(C_0\ne0\), and
\[
 \frac{\operatorname{ord}N_K}{\operatorname{ord}d}
       =\frac{2}{b C_0}-2 .
\]
Indeed \(C_0\operatorname{ord}N\) equals (16), and
\(\operatorname{ord}N=2\operatorname{ord}d+\operatorname{ord}N_K\).
The displayed ratio is rational, and the **same number** for
every choice of \(d_\pm\), since \(C_0\) was fixed before
selecting any arcs. It lies in every \([d_-,d_+]\), forcing
it to equal \(\beta-2\), a contradiction.

On the face \(K=0,\ j\ne0\), one has instead
\[
 |N|=O(d^\beta),\qquad vN_v=o(d^\beta),\qquad
                jN_j=(\beta c_h(z_0)+o(1))d^\beta.
\]
Fix a subsequential limit \(C_1\) of \(N/(jN_j)\). Select
arcs with this limit and \(vN_v/(jN_j)\to0\), bounding
\(|jN_j|\) between powers of \(d=\sqrt a|j|\) with exponents
arbitrarily close to \(\beta\) on either side. Now
\(C_1\operatorname{ord}N=\operatorname{ord}d>0\).
Thus \(\operatorname{ord}(jN_j)/\operatorname{ord}d=1/C_1\)
is a fixed rational, again impossible.

For clarity on arc selection, one can use exactly the
polynomial reduction and semialgebraic curve selection in
[the passage proof](ADS_PASSAGE.md#an-analytic-critical-point-test).
If the multiplicity of \(N(v,0,0)\) is \(p_0\), then
\[
          |v|^{p_0}=O(|N|+d)
\]
on the original sequence. In the comparable or smaller case
\(|v|=O(d^{1/p_0})\), so replacing \(N\) by a sufficiently high
Taylor polynomial changes its values and all first derivatives
by \(o(d^\beta)\) there. In the dominant case
\(|v|^{p_0}=O(\sigma+\sigma^{1/\beta})\), so the corresponding
error can be made \(o(\sigma)\). One makes the replacement
**before** selecting arcs and uses that same polynomial and
its derivatives throughout the arc argument. The limits and
rational power bounds used for the selection are unchanged.
This needs only the power-series form of semialgebraic curve
selection on a graph of finitely many ratios.

In particular for a **single** order any loss of fixed-level
regularity in the vertex limit satisfies
\[
                         K\le C e^{-cn} .                      \tag{17}
\]
Otherwise choose \(c>0\) smaller than the minimum of
\(2\pi\gamma/(\beta\omega)\) on a small compact band starting
at zero, for both values of \(\beta\). Along a countersequence
with \(K\ge e^{-cn}\) one has
\(e_n=o(K^{\beta/2})=o(t_*^\beta)\), contrary to the third
claim above.


## 6. The uniform cut and the end chart domain

Choose \(K_2\) in the range of the
[near-extremal theorem](NEAR_EXTREMAL.md), strictly less than
\(K_*\). Work on \(0<K\le K_2\), extending the construction to
a slightly larger upper endpoint \(K_3<K_*\) to allow open
neighborhoods at \(K_2\). Combining §§2–4 with the positive
band results gives \(H_0\) such that, uniformly on
\(0<K\le K_3\) at all large orders,
\[
       |\mathfrak r|\le a_n-H_0+2
\]
has exactly one profile of each non-affine sign, regularly
parametrized by \(K,\mathfrak r\). There is no affine point
there, and the first-axis jets have bounded derivatives in
\(\mathfrak r\) at fixed \(K\).
Indeed if no uniform constants existed, take orders tending
to infinity and margins \(a_n-|\mathfrak r|\to\infty\).
For a positive limiting \(K\) use the band proof. At zero
the one-sided cases cannot occur by (8), (13), and the
two-sided existence, uniqueness and derivative bounds apply
by §3. The two-sided charts contain no affine solution,
since a strict interior minimum of \(Q\) between two simple
zeros is impossible for the cubic affine profile.

Fix such an \(H_0\), increasing it if necessary, and consider
the positive extreme \(\mathfrak r\ge a_n-H_0\).
Use the set \(\mathcal C\) of limits for this extreme along
\(n\to\infty,\ 0<K\le K_3\), recording the initial jets and
the following extra data at a vertex. For each pair consisting
of a vertex and a connection retain the corresponding chart
of §4 with the point \((z_0,0,0)\) added, in coordinates
\((z,j,K)\). The labels keep these points distinct. Near
the added points use the topology of the section coordinates,
including \(K=0\). Away from them the chart changes to the
jet coordinates are analytic up to the faces by §4. One can
take disjoint small chart neighborhoods of the finitely many
added points. At fixed \(t_*>0\) the jet factors cannot limit
to their vertex values inside such a closed chart, by the
comparison \(\epsilon\sim t_*\) and the two small jet factors
in [(4) of the passage proof](ADS_PASSAGE.md#the-regular-shooting-variables).
Thus gluing these neighborhoods to the jet charts off the
vertices by their actual jet maps gives Hausdorff local
coordinates, with \(K\ge0\) and a boundary at zero.

The limit set is compact in these coordinates. In fact any
sequence of the specified profiles admits a convergent
subsequence, by the band compactness for a positive limiting
\(K\) and §§2–4 at zero. In the vertex case the outgoing
coordinates tend to the corresponding \((z_0,0,0)\).
All such sequences eventually use the indicated charts
near each vertex, by the coverage in §4 and finiteness of
the connections. Compactness of the set of limits follows
by a diagonal sequence, using also that an approach to a
vertex in jets has, on a subsequence, this chart convergence.
The case of two long sides is excluded in the extreme since
its margin tends to infinity. All other limit points at
\(K=0\) are incoming face caps tending to \(E_+\). In
particular (7) is not a missing point of the domain for this
extreme. Every limit point is a zero of the corresponding
stable test.

We give details of how to keep the charts and cuts fixed
when comparing orders. On a small neighborhood of each added
point where \(t_*<2\delta\), (13) ensures
\(\mathfrak r-a_n>-H_0+3\) at all positive matches after
choosing \(\delta>0\) small enough. Indeed the scale divergence
is uniform there by the same passage estimates. Remove the
smaller neighborhoods \(t_*<\delta\) from \(\mathcal C\).
For the remaining compact set we may use one common sufficiently
late finite \(s\)-cut from the initial axis and the single
analytic construction (8), as in
[the band proof, §1](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
Every point there has a limiting cap tending to \(E_+\).
For a point on a vertex chart with \(t_*>0\), this means
the actual axis-to-section orbit followed by the stable
solution. A uniform cut follows by compactness. In detail,
at a sufficiently late cut of each such cap the stable
graph construction applies. Nearby limiting caps also stay
in that graph neighborhood to the future. Otherwise, along
a sequence of departures from smaller distances to \(E_+\)
the first fixed-size exit gives a nonconstant full-line
limit starting at \(E_+\), excluded by (5) at zero or
[the full-line classification](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile)
at positive \(K\). Here one can equally take an approximating
sequence of actual long matches, since convergence on each
fixed finite segment holds. The graph gives uniform forward
decay on these neighborhoods. A finite cover now suffices.
Take the common cut later than the section-based cuts in
the overlap \(\delta\le t_*\le2\delta\), shrinking around
the compact limit set as needed.

On this overlap, the two unperturbed stable tests differ by
a positive analytic factor by the scalar evolution of the
stable difference
[(2) of the stabilization proof](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
The exact residuals at each sufficiently large \(n\) also
have the same sign and zero set. To see this locally, work
first with free energy data at the earlier cut and the
incoming angle lift there, which is regular since
\(\Gamma\ne0\) on the overlap near the connection. Transport
to the later cut over the bounded intervening time, fixed
for each set of axis parameters. Use the transported lift.
Each exact residual is a defining equation in these free
data for the terminal match with its specified angle. The
two zero sets agree by uniqueness of continuation and of
the long passage. In fact the solutions based at the earlier
cut stay small to the later one by the passage estimates.
For the reverse implication restrict the neighborhood so
the bounded intervening piece stays small by continuous
dependence. The lift and the integer at the end are identical
under this transport. Both defining derivatives in the
earlier \(p\)-direction are positive on a smaller neighborhood
for large \(n\), by \(C^1\) convergence to the two stable
tests, whose derivatives there at the limiting zero are
positive. In these free data the root exists near the stable
graph by the implicit function theorem. This proves sign
agreement, and restriction to the actual axis graph proves
the assertion on the overlap. The same argument holds up
to \(K=0\) by continuity.

Thus we may blend the two residuals on the overlap by a
fixed smooth partition with nonnegative weights depending
only on the chart position. Near \(t_*=0\) use only (12),
and away from the vertex neighborhoods use only (8).
The blended equation is equivalent to the exact one for
positive data. On each compact regular overlap, division
by a fixed positive smooth factor writes the blended
equation as the regular analytic stable test plus
\(e_n\) times a positive unit with uniformly bounded
first derivatives. The latter unit need only be smooth
there. The \(C^1\) bound follows by the uniform analytic
estimates and the fixed factor and weights.

### Cutting the two rectangles off the extreme

On the regular part take the fixed analytic cut
\[
                      \mathcal R=w,\qquad w=-H_0+1/2
\]
with \(\mathcal R\) from (8), retaining the side
\(\mathcal R\ge w\). The small vertex neighborhoods are
entirely retained. This prescription is consistent on
a neighborhood of the compact limit set. Indeed on its
overlap the limiting offsets are at least \(-H_0+3\)
by (13) applied to approximating profiles. In particular
all effects of blending are away from the cut.
For large \(n\) we have, uniformly in \(K>0\) in the
band, exactly one such intersection on each sign of
the regular interior graphs. On the strip
\(-H_0\le\mathfrak r-a_n\le-H_0+1\) we have (8), so
\[
       d\mathcal R/d\mathfrak r=1+o(1)
\]
by bounded derivatives of the jet coordinates and
\(C^1\) convergence. This proves uniqueness and
transversality exactly as in
[the fixed analytic cut](TAIL_BANDS.md#2-a-fixed-analytic-cut).
All exact points retained have \(\mathfrak r>a_n-H_0\),
and all with \(\mathfrak r\ge a_n-H_0+1\) are retained.
Every sequence in the specified extreme is eventually
in the chosen matching neighborhood by the preceding
compactness argument. Conversely the local equations
produce only actual profiles there for \(K>0\).

For the rest of the proof choose a relatively compact
open neighborhood \(\mathcal O\) of the limit set in these
charts, with closure in a slightly larger such neighborhood
where the constructions hold. Work with \(0\le K\le K_2\)
inside it. At any limiting zero of the unperturbed test
on the retained side approached by **negative** test
values, we are strictly inside \(\mathcal O\). Indeed at
the zero itself the exact residual has positive sign.
Approximate it by a positive-\(K\) point of that sign
if necessary, and use nearby negative test values with
positive \(K\) by continuity, where the exact residual
is negative for large \(n\). Interpolation in a local
chart staying at positive \(K\) gives a nearby exact
root for arbitrarily large orders. The roots can be
taken in \(\mathfrak r\ge a_n-H_0\) by the strict margin
at the cut or the vertex bound. Therefore the limiting
zero belongs to \(\mathcal C\). At a limiting zero of this
kind on the cut, \(\nabla_A\mathcal R\ne0\), by taking
the same approximating roots and using the bounded
axis derivatives and \(d\mathcal R/d\mathfrak r\to1\)
there. This gives analytic boundary charts at the cut
through \(K=0\), transverse to \(K=\mathrm{constant}\).


## 7. Interpolating the full surfaces

On the retained part of \(\overline{\mathcal O}\) interpolate
linearly between the two exact (possibly blended) residuals
of orders \(n_1,n_2\), using weights \(1-t,t\), \(0\le t\le1\).
We compare large orders of the same parity. Every zero of
this interpolation stays in a compact subset of \(\mathcal O\)
for sufficiently large orders, by the last paragraph of §6.
At the small vertex charts its equation is exactly that of §5.
At a vertex limit, §5 proves that the total derivative in the
three chart variables is nonzero at positive \(K\), and that
the tangential derivative at \(K=0\) is nonzero, even in
\(z\) alone on \(j=K=0\).

On every other compact chart piece, after a fixed smooth
positive rescaling on the overlaps, use the Łojasiewicz
gradient argument of
[the band proof, §3](TAIL_BANDS.md#3-total-smoothness-and-topology).
There the unperturbed test is analytic through \(K=0\)
in the jet coordinates, with \(K\) itself as one coordinate.
The perturbation is comparable to \(\sigma\), with all
derivatives of first order \(o(\sigma^\theta)\) for every
\(\theta<1\) sufficiently close to one. These are the
estimates of §5 also after the blending. Apply the analytic
gradient estimate to the unperturbed function in the full
chart and on every analytic boundary face including their
intersections. The faces are \(K=0,\ K=K_2,\ \mathcal R=w\)
where present. Their regularity near relevant limiting
points follows from §6. Thus the corresponding restricted
derivative cannot vanish at the interpolated zeros, since
\(|\Phi|\asymp\sigma\) there while its gradient has norm at
least \(c_0|\Phi|^\theta\) for some \(\theta<1\). As in the
band proof one only needs estimates on a finite cover of
the limiting zeros. These arguments prove regularity for the
whole interpolation by considering any purported failing
sequence and taking a limit.

The affine points may be marked throughout this interpolation.
There are none near a vertex limit since the section vector
\(\Gamma\) is nonzero. The affine intersections are regular
by the affine test in §3 at zero and by
[the affine intersection test at positive levels](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber).
They stay away from the cut. Otherwise the transverse affine
test at the limiting point, including at \(K=0\), would
produce nearby exact affine points at positive \(K\) and
large \(n\) in the interior range of §6. This is impossible.
The signs off the affine locus are given by
\(-\operatorname{sgn}\lambda\) in the left-axis charts.

For precision at the added boundary, take ordinary \(K\)
coordinates except very near a vertex, where one can use
\(\sqrt K\). The latter change is needed for \(C^1\)
regularity at \(j=K=0\). Equivalently, use \(\sqrt K\)
everywhere at the lower boundary since the required
derivative **along** that boundary has already been
proved nonzero. Consequently the truncated interpolated
sets are compact surfaces with corners. They give a
face-preserving homeomorphism between the two exact
surfaces. Away from \(j=K=0\) this follows by lifting unit
speed in \(t\) to a smooth vector field tangent to the
marked faces and the affine set, then integrating on the
compact family as in the band proof. Near \(j=K=0\)
keep \(j,K\) fixed and solve in \(z\), possible by the
nonzero \(z\) derivative in §5. In a neighborhood of
those points use this lift alone, combining by a
partition of unity with the other lifts only on the
smooth region. The local flow on this neighborhood is
the continuous implicit solution with \(j,K\) fixed,
with inverse of the same type. Thus there is no
differentiability requirement on second derivatives
at \(j=K=0\). Compactness gives continuation across the
whole parameter interval. This also shows every boundary
point at \(K=0\) is approached by points with positive
\(K\). At any fixed large order those positive points
are identified with the actual profiles by the jet
inverse and the local reconstructions.

Each side face \(\mathcal R=w\) consists of the two
intervals parametrized by \(K\), one per sign. The
intersection and transversality for positive \(K\) were
proved in §6. At \(K=0\) the same description follows
by compactness and boundary transversality, which gives
a local graph over \(K\) at every boundary point.
Attach the reflected copy and the two intervening
rectangles as in
[the band gluing](TAIL_BANDS.md#3-total-smoothness-and-topology).
The rectangles at positive \(K\) have the sign and the
linearly rescaled ratio as coordinates, with the reflected
sign multiplied by \((-1)^{n+1}\). Complete them by the
same rectangles over \(K=0\), identifying their ends by
the limiting side endpoints just proved. This supplies
a compact surface with boundary, whose interior away
from \(K=K_2\) is the original positive family on
\(0<K<K_2\). The homeomorphisms extend over the rectangles
equivariantly. Indeed the maps on the attaching intervals
are increasing homeomorphisms in \(K\), and one may
interpolate linearly between them over the rectangle
coordinate, using the reflected maps on the reflected
sides.

Finally cap the surface at \(K_2\) by the disk of the
[near-extremal theorem](NEAR_EXTREMAL.md) for each of the
two orders. Here \(K_2<K_n\) for all sufficiently large
orders. One may preserve the marked affine locus as well
as the reflection. On the regular collar up to a strictly
concave top chart, use a lift of unit speed in \(K\)
tangent to the two affine intersections, averaging with
its reflection. This is possible since the affine locus
is transverse to these levels by the
[resonance comparison](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Take the boundary of the inner disk at a regular level
just below \(K_n\) in the top chart. In that chart the
strictly convex disk contains the homogeneous seed in
its interior, reflection acts linearly, and the affine
locus is a line through the seed. These are the signed
axis and amplitude coordinates of
[the uniform window](PHASE_COORDINATES.md). Radial
extension from the seed therefore respects reflection,
the marked chord and the sign sectors. This proves the
claimed topological stability. Smoothness at all positive
\(K\) follows from the matching derivatives proved above
and the regular rectangles and top chart. The maximum
assertion is the one in the near-extremal theorem.

## 8. Global exceptional levels

The regular interior rectangles have no critical levels.
Consider a critical point in the positive extreme, using
reflection for the other extreme. Along a sequence with
a vertex limit it satisfies (17). On the remaining
compact pieces we can argue as in
[the band proof, §4](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band).
Here are the uniformity details. Choose small fixed
vertex neighborhoods so that for sufficiently large
orders **all** critical points in them have
\(K\le C e^{-cn}\). This follows by contradiction from
§5 with neighborhoods shrinking to the finitely many
added points. The remaining limiting set is compact
and has a finite cover in regular analytic coordinates
\((K,A)\) including the lower faces. On any overlap with
\(t_*>0\), (12) is an analytic test in such coordinates,
using (9) off \(j=K=0\). We may take the original local
analytic equations for the actual matches.

In these charts a critical point satisfies
\[
             0<-\Phi,\qquad |\nabla_A\Phi|\le B_0|\Phi|         \tag{18}
\]
with a uniform finite \(B_0\), by the first derivative
bounds on the units in (8) or (12). Use finitely many
closed boxes with the tests analytic on neighborhoods
of the boxes. On their intersections with \(0\le K\le K_2\)
the closure of (18) is globally subanalytic. Its subset
with \(\Phi=0\) projects to finitely many \(K\)'s, by
the same argument as in the band proof. Indeed on each
fixed slice, including zero, (18) stays a positive
distance in \(|\Phi|\) from zero by the analytic gradient
estimate on that slice. An interval in the indicated
projection would force a single slice to meet (18) at
arbitrarily small \(|\Phi|\), since the dense definable
projections with \(|\Phi|<1/i\) omit only finitely many
points of the interval for each \(i\). The compact
definable Łojasiewicz estimate on the closure of (18)
bounds a positive power of the distance to the finite
set by a constant times \(|\Phi|\). If the projected
set is empty, \(|\Phi|\) is bounded away from zero on
this closure when nonempty. At the actual zeros we
have \(|\Phi|=O(e_n)\), uniformly exponentially small.

Thus all critical values below the upper disk lie in
the neighborhoods in (1), taking \(E\) to be the finite
list of positive exceptional levels. At the levels
of \(E\) themselves there are no critical points for
sufficiently large orders, by the fixed-slice estimate
and (17), or by the positive band argument. This proves
(1). For fixed orders smaller than the threshold, the
[fixed-order finiteness theorem](ADS_PASSAGE.md)
excludes any infinite sequence of fiber changes.

On every compact subinterval of \((0,K_2]\setminus E\)
there are consequently no high-order critical levels
for sufficiently large \(n\). Lifting unit speed in \(K\)
on the compact truncated positive extreme, keeping
the side and affine markings, identifies the sign
counts of the extra circles throughout the interval.
By [fixed-level stabilization](TAIL_STABILIZATION.md)
these are \(m_\pm\) at either chosen endpoint for
all sufficiently large orders. Thus \(m_\pm\) are
constant on the complementary intervals, including
the first interval above zero. Since \(E\) is finite
and the counts at its points are finite, they are
bounded on the whole range. The near-extremal disk
already gives zero extra counts above \(K_2\).
Finally take one sample level in each complementary
interval and use the product argument from that
sample up to the ends of the interval remaining after
the neighborhoods in (1) are removed. The fixed-level
list at the samples and at \(E\), and the disk theorem
on top, give the stated uniform list. This completes
the proof.


## 9. Consequence for prescribed slope ratios

There exist \(c_1>0\) and \(N_1\) such that for \(n\ge N_1\)
the following holds throughout \(|r_0|\le c_1 n\). The
order-\(n\) family at \(\mathfrak r=r_0\) over **all**
\(K>0\) is one smooth open arc. Both ends tend to \(K=0\).
There is exactly one critical point of \(K\) on it, a
nondegenerate maximum, and exactly one transverse affine
intersection. Thus each level strictly below the maximum
has exactly two points, the maximum has one and higher
levels have none, with the affine point included. Removing
that point leaves two pieces distinguished by sign.

Indeed choose \(K_2\) in §6 sufficiently high for the
[upper-disk slice theorem](EXTREMAL_SLOPES.md#6-varying-k-at-a-prescribed-ratio).
Take \(c_1\) strictly smaller than the positive minimum of
\(\pi\gamma/\omega\) on \(0\le K\le K_2\).
Then §6 gives the two regular graphs over **all**
\(0<K\le K_2\), strictly inside the ratio range at
\(K_2\), for all sufficiently large orders. These graphs
extend the upper-disk arc, and the two resonant points at
\(K_2\) lie outside the given ratio range. The resonance
tilt gives ratio \(\log((1-t)/(1+t))\) with nonzero
derivative throughout. This gives the unique intersection
as in the [fixed-ratio argument](EXTREMAL_SLOPES.md#arc-classification-and-threshold).
In particular the [bounded-ratio thresholds](RATIO_THRESHOLDS.md)
need no lower angular cutoff at high orders. For any
prescribed sequence \(|r_0|=o(n)\) the signed counts
throughout the lower region are exactly one per sign,
and on the upper disk the signed list is that of
[the affine sign proof](AFFINE_SIGN.md).
