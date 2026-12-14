# One shooting function for the whole negative-Λ classification

Use \(\Lambda=-1,c=1\) and mark the first axis. The scale at
this axis is fixed by \(Q_x=1\) in the inward volume coordinate.
For general negative \(\Lambda\), use [the normalization](NEGATIVE.md).
This gives a single test in the three initial numbers \(g,p,K\)
from [the original matching problem](MATCHING.md). In particular,
the end section and all the constants in its construction are
independent of the angular constant, the order and the two slopes.

**Theorem.** There is one open shooting domain \(\mathcal D\) and one
single-valued real analytic function \(I\) on it with these properties.

* The complete ordered profiles are exactly the points in
  \(\mathcal D\) satisfying
  \[
    d_0\sin(\pi I)=0,\qquad d_0=\frac{K}{2gp}-2(1-g)(p-g).
  \]
  The affine locus is precisely \(d_0=0\).
* The completed order-\(n\) space, including just the order-\(n\)
  affine resonances, is exactly \(I=n+1\). The non-affine sign at
  the first axis is \(-\operatorname{sgn}(d_0)\).
* The opposite triple is recovered by the same test. Together with
  [the isometry theorem](GLOBAL_VERIFICATION.md), this gives an
  implicit classification including lens spaces. An ordered triple
  with label \((m,q)\) is identified with its opposite with label
  \((m,q^{-1}\bmod m)\). For local geometry omit the label.
* For an order-\(n\) answer the total time in \(ds=dx/\sqrt Q\) is
  strictly less than
  \[
        32(n+1)+166+11\log(560/K).                              \tag{1}
  \]
  Section 5 gives the associated compact search for an entire
  positive angular band.

The domain need not be connected. The test uses real equality and a
finite crossing when it exists. Without an order bound an unsuccessful
shot can run forever. The theorem supplies no decision procedure for
equality from floating-point approximations, and makes no assumption
about attachment to Kerr.

## 1. Bounds on the two input jets

Use the [scalar jet equations](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
\[
 Q_{xx}=C=6G-2,\qquad G_{xxx}=GW,\qquad QW_x+3Q_xW=-10G_{xx}.
\]
At either end use its own unit inward slope and set
\[
 g=G(0),\quad p=P(0),\quad D_0=K/(2gp),\quad
 a_0=p-2g(1-g),\qquad d_0=D_0-2(1-g)(p-g).
\]
Then \(a_0=G_x(0), d_0=G_{xx}(0), W(0)=-10d_0/3\).

Every complete solution satisfies \(0<G<1\), \(P>0\) and
\(0<K<32/729\) by [the logarithmic equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds).
It also satisfies the [short axis estimate](TAIL_FACES.md#1-the-finite-domain)
\[
                 g/2+3p/16+D_0/48\le1.                         \tag{2}
\]
That estimate applies to a finite solution. In fact \(Q\ge x(1-x)\)
puts the other end at distance at least 1. The proof on the first
quarter uses just \(0<G<1\) and the scalar jet equations. In its
notation \(G(1/4)=g+a_0/4+c_0d_0\), \(1/48\le c_0\le1/32\).
This gives (2) directly. In particular \(|a_0|<6,\ |d_0|<50\).

Use the **open** input tests
\[
 0<K<32/729,\quad 0<g<1,\quad p>0,\quad |a_0|<6,\quad |d_0|<50.   \tag{3}
\]
The stronger closed inequality (2) is available for bounding a search.

## 2. One regular equation at both axes

Write \(R=Q_x,\ t=Q/R^2,\ H=1-2Ct,\ a=RG_x,\ d=R^2G_{xx}\).
The scaled ratio \(h=RW/G_{xx}\) is computed using the continued
linear mode when the solution is affine. The end equations read
\[
 \begin{aligned}
 HG_t&=a,& Ha_t&=Ca+d,& Hd_t&=(2C+Gh)d,\\
 H(t h_t+3h)&=-10-t(5Ch+Gh^2),& h(0)&=-10/3 .
 \end{aligned}                                                  \tag{4}
\]
Indeed \(t_x=H/R\) and \(e=R^3W\) satisfies
\(tH e_t=-3e-10d+3Cte\). Substituting \(e=dh\)
gives (4). Conversely this substitution solves the original equations
even at \(d=0\). For the continued mode, use an auxiliary \(d\)
solving the same linear equation with initial value 1. The actual
\(d\) equals \(d_0\) times the auxiliary one.

Put \(\delta=1/1024\). Specify \((G,a,d)\) either at \(t=0\)
or at \(t=\delta\) by any triple satisfying
\[
             |G|<5/4,\qquad |a|<7,\qquad |d|<64 .                \tag{5}
\]
There is a unique regular solution in the following closed ball.
For complex \(|t|\le\delta\) take sup bounds \((2,10,80,4)\)
respectively on \((G,a,d,h)\) and use the maximum norm divided
by these four weights. Integrate the first three equations from
the prescribed end. In the fourth equation set
\[
 h^+(t)=\int_0^1 z^2
 \left[\frac{-10-tz(5Ch+Gh^2)}{1-2Ctz}\right]_{tz}\,dz .
\]
Here all unknowns in the bracket are evaluated at \(tz\).
For the inverse with data at \(\delta\), integrate first along the
real segment \(0\le t\le\delta\). This is important because the
distance from \(\delta\) to the opposite side of the complex disk
is twice the radius.

In detail, \(|C|\le14,\ |1/H|\le B=1/(1-28\delta)\).
The numerator bounds in the four integrations are
\[
 M=(10,220,2880,10+312\delta).
\]
Their Lipschitz constants in the weighted norm are bounded by
\[
 L=(10,340,6080,616\delta).
\]
For the fourth one use \(5(12\cdot4+14\cdot4)+2\cdot4^2+
2\cdot2\cdot4\cdot4=616\). With
\(\lambda=(\delta,\delta,\delta,1/3)\) the changes in the first
three entries and the size of the last entry are bounded by
\(\lambda_i B M_i\), less than \((1/80,.23,3,4)\).
For each row
\[
 \lambda_i (B L_i+24\delta B^2 M_i)
                     <(2,10,80,4)_i/8 .
\]
Thus the map is a contraction with factor below \(1/8\).
The same integral gives \(|h+10/3|<.2\). The forward proof works
on the complex disk. Both constructions are holomorphic in the
prescribed data by iteration on the real time segment, which is
all that is needed for analytic dependence of the inverse. Local
analyticity at zero for the inverse solution follows also from the
regular forward germ on a smaller disk with its recovered data.
Uniqueness among smooth germs follows by the same real integral
and continuity on a short interval, or by the cited jet proof.

Reconstruct \(R_t=RC/H,\ R(0)=1,\ x_t=R/H,\ Q=tR^2\) in the
local inward coordinate. On either real segment \(R>0\),
\(x(\delta)<1/512\), and the elapsed \(s\)-time
\(\int_0^\delta dt/(\sqrt t H)<1\). In the forward case (3)
implies that the measured triple at \(\delta\) lies strictly
inside (5). Therefore the backward construction inverts the
forward one for all admissible jets.

For positive data in (3), \(G>0\) throughout this short segment.
Indeed \(G_{xx}/d_0\), with the auxiliary interpretation at zero,
has logarithmic \(t\)-derivative \(Gh/H\), hence lies in \((1/2,2)\).
Consequently \(G=g+a_0x+c_x d_0\) with \(0\le c_x\le x^2\).
It is at least \(g(1-2x)+px(1-2x)>0\).
Also the regular mode has no zeros here, since \(h<0\).

## 3. The shooting function

Start with (3) and apply the forward construction. Between sections
use \(q=\sqrt Q,\ r=R/q,\ A=qG_x,\ u=q^2G_{xx},\ v=-q^3W\).
The autonomous polynomial system, with primes denoting \(s\)
derivatives, is
\[
 \begin{aligned}
 r'&=6G-2-r^2/2,&G'&=A,& A'&=rA/2+u,\\
 u'&=ru-Gv,&v'&=10u-3rv/2 .
 \end{aligned}                                                  \tag{6}
\]
At the initial section \(r=32\) use
\(A=a/r,\ u=d/r^2,\ v=-hu/r\).
Continue until \(r=-32\), requiring \(0<G<1\) on the closed
middle segment. If this crossing does not occur, the input is
outside the domain. Both sections are transverse, since
\(r'<0\) whenever \(|r|\ge3\), and no earlier crossing of the
terminal section can have been missed.

At \(r=-32\) use \((G,rA,r^2 u)\) as data in (5). These three
quantities are unchanged by inward reversal and slope normalization.
Run (4) backwards, denoting its terminal-section ratio by \(h_R\).
At \(t=0\) read \(g_R,a_R,d_R\), put
\(p_R=a_R+2g_R(1-g_R),\ D_R=d_R+2(1-g_R)(p_R-g_R)\),
and require \(0<g_R<1,\ p_R>0,\ D_R>0,\ |a_R|<6,\ |d_R|<50\).
These strict tests, the crossing and (3),(5) define \(\mathcal D\).
They make no residual or order assumption. All complete solutions
pass them by §§1–2. Conversely this domain is open by continuous
dependence on each finite segment and transversality at its end.

Evolve one additional real variable on (6). If \(h_L\) denotes
the left ratio at its section, use
\[
 \begin{aligned}
 \theta_L&=\arctan(-h_L/32),\\
 \theta'&=10\cos^2\theta-\tfrac52 r\sin\theta\cos\theta+
                                             G\sin^2\theta,\\
 I(g,p,K)&=(\theta_{\rm end}-\arctan(h_R/32))/\pi .
 \end{aligned}                                                 \tag{7}
\]
Both arctangents are principal. The lift uses the normalized pair
\((u,v)\) divided by \(d_0\), extended through \(d_0=0\) by
the auxiliary pair in §2 and the linear last two equations of
(6). Its initial first component is strictly positive. It cannot
vanish as a vector anywhere by uniqueness. Formula (7) is its
angle equation, without a branch choice at later times. Everything
in (7) is real analytic on \(\mathcal D\), by (4), regular
ODE dependence and the implicit function theorem at the crossing.

At the right cut the actual pair must have \(v=h_R u/32\).
The missing equation is precisely \(d_0\sin(\pi I)=0\), including
the zero pair. When it holds, choose the scale of the inward
right end to agree with \(q\) from \(q'=rq/2\) at the cut. The
scaled jets then match in all five coordinates and the inward
direction reverses. Ordinary uniqueness and \(x_s=q\) give the
two smooth axes. In particular there is no independent condition
on the right value of \(K\). With
\(P=G(QG_x/G)_x+2G(1-G)\), the polynomial expression
\[
 K=G\{P(QP_x)_x-Q P_x^2\}-2G^2P^2+P^3
\]
is constant by (6) and the scalar equations. Its left value is
\(2gpD_0\). It is nonpositive at any zero of \(P\), so \(P\)
remains strictly positive. Together with the short-segment
positivity already established this gives the full admissibility
test. The opposite triple is \((g_R,p_R,K)\).

For the continued mode, \(I\) is an integer exactly when this
mode is regular also at the right. In that case the angle starts
in \((0,\pi/2)\) and ends in
\(((I-1/2)\pi,I\pi)\). At each integer multiple of \(\pi\)
the angle has derivative 10. Hence it never crosses that value
twice or downwards. It follows that \(I\ge1\), and the zeros of
the mode correspond exactly to the multiples \(1,\ldots,I-1\).
This proves the claimed order formula. The sign follows from the
initial mode value in §1. The two sets \(d_0=0\) and \(I=n+1\)
are kept separate when counting the affine family.

## 4. An explicit time bound

For a complete order-\(n\) profile let \(S\) be its total \(s\)-length.
If \(S\le4\) there is nothing to show. Otherwise take the core
\([2,S-2]\) and write \(F=\log G,\ U=\log(G^2P),\
 f=F',\ p_*=U',\ L=P/G,\ J=K/(GP^2)\).
The velocity \(p_*\) is distinct from the initial value \(p\). From [the flux equations](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros),
\[
 \begin{gathered}
 D=6G+L+J-4,\quad p_*'=D-rp_*/2,\qquad
 (p_*-2r)^2/4+3(f-p_*/2)^2+6G+L+J=r^2+4.
 \end{gathered}
\]
Comparison of \(r'\le4-r^2/2\) from both poles gives
\(|r|\le3\) on this core. Thus \(|p_*|<14,\ L+J\le13\).
Since \(e^U=G^3L=K/(LJ)\),
\[
 K/43< e^U\le13,\qquad \operatorname{osc} U<\log(560/K).
\]
Also \(U\) is unimodal by concavity in \(x\), allowing either
monotone case.

For the regular mode take \(Y=q^{1/2}v\) with the auxiliary
normalization in the affine case. Its equation is
\[
 Y''+VY=0,\quad
 V=\tfrac{35}2G-\tfrac52-\tfrac{35}{16}r^2
   =\tfrac{35}8 r'+\tfrac5{12}+\tfrac{35}{24}(L+J-D).
\]
Use a continuous lift \(\phi\) of the angle of
\((Y',\sqrt{15}Y)\). Since \(V\le15\), the function
\(F_*=\sqrt{15}\phi\) satisfies
\[
 F_*'=15\cos^2\phi+V\sin^2\phi\ge V.
\]
At each zero of \(Y\) it crosses a multiple of \(\sqrt{15}\pi\)
upwards. Therefore its net increase on the core is at most
\((n+1)\sqrt{15}\pi<13(n+1)\). This argument uses no
monotonicity between zeros.

The modified phase
\(\mathcal E=F_*-35r/8+35p_*/24\) satisfies
\[
      \mathcal E'\ge5/12-35rp_*/48.
\]
On the increasing part of \(U\) add \(35U/16\) to \(\mathcal E\),
and on the decreasing part subtract it. Each resulting derivative
is at least \(5/12\). Adding the two increment inequalities gives
\[
 \tfrac5{12}(S-4)
 \le 13(n+1)+\tfrac{35}8\cdot6+\tfrac{35}{24}\cdot28
                           +\tfrac{35}8\log(560/K).
\]
This proves (1). In particular at a specified order a shot still
running at time (1) after leaving the initial section cannot be a
solution of that order.

## 5. A compact exact search on a positive band

Here is an alternative closed formulation useful for exclusion
calculations. Fix \(0<\kappa<32/729\) and an order \(n\).
Allow the jet triples \((g,p,D_0)\) at both ends to range over
the nonnegative closed simplex (2) with \(g\le1\) and
\(\kappa\le 2gpD_0\le32/729\), with equal products at the two
ends. Use forward germs at both ends. Retain the middle time
\(T\) between zero and the bound (1) with \(K=\kappa\). Require
the solution of (6)–(7) on \([0,T]\) to join the two prescribed
sections (reversing signs of \(r,A,v\) on the right), with
\(I=n+1\). Impose the closed bounds
\[
 |r|\le32,\quad \kappa/1028\le G\le1,\quad
 |A|\le85,\quad |u|\le11000,\quad |v|\le2200000.                \tag{8}
\]
These auxiliary variables give a compact representation. The
original three inputs still determine all the other data uniquely.

To check necessity, throughout the middle region the completed
square of §4 bounds \(L+J\le1028,\ |p_*|\le130,\ |f|\le85\)
and \(|(\log P)'|=|p_*-2f|<38\). Use \(K=G^3L^2J\)
for the lower bound on \(G\). Write \(H_1=2G-2+L\). Then
\[
 A=Gf,\quad u=G B_1,\quad B_1=f^2-rf+H_1,\quad
 -v=(f-r)B_1+(2f-r)f'-r'f+2Gf+L((\log P)'-f).
\]
Use \(f'=H_1-rf/2,\ |H_1|\le1030\) to get (8).
The bound on \(v\) here concerns the actual jet, zero on the affine
locus. Formula (7) already uses a divided mode, so no nonvanishing
lower bound for \(u^2+v^2\) is required.

Conversely the two germs and (8) give positive \(G\), since the
short-segment argument also holds at \(g=1\). The conserved
positive product implies \(P>0\). Thus the regular two-axis
equations hold. The maximum and mean tests force the strict
inequalities \(G<1,\ K<32/729\) automatically, and (7) gives
the required order. This proves both directions even with the
closed tests at the boundaries.

For compactness rescale middle time to \([0,1]\). The polynomial
vector field multiplied by \(T\) is bounded on the indicated
box. The derivative of the lifted angle is bounded there as well,
and its initial value lies in a fixed bounded interval. Uniform
limits of convergent subsequences satisfy the same integral
equations and endpoint conditions. This proves compactness
directly. For computable \(\kappa\) it also gives a converging outer approximation by
finite boxes. For example use Euler steps in rescaled time
with a local error box of radius \(LM/(2j^2)\) for \(j\) steps,
where \(L,M\) bound the state Lipschitz constant and speed there.
Use outward enclosures of the two contracted germs and all end
tests, refining the input and state mesh to \(o(1/j)\). True
solutions survive every test. Conversely a sequence of surviving
chains with \(j\to\infty\) has a subsequence converging to a
solution by the same compactness argument, since the accumulated
mesh and local errors vanish. For this assertion each step tests
the entire state tuple with the **same** input and time boxes,
and end and section tests have errors tending to zero. It follows
that a compact rational parameter box disjoint from the completed
order locus can eventually be excluded. This is a one-sided result.
A surviving finite chain alone does not prove existence or count
components. No practical complexity bound is claimed.

## 6. Verification and scope

[The algebra and margin verifier](uniform_shot.py) checks the
regular ratio, polynomial flow, conserved quantity, mode equation,
contraction bounds and time constants. Run `python3 -B uniform_shot.py`.
See the [replay](uniform_shot_replay.txt).
[UniformShot.lean](lean/UniformShot.lean) verifies the ratio
identity, collinearity and crossing deductions, the phase
comparison and the core length argument under explicit hypotheses.
[Five further Lean modules](LEAN_PROJECTION.md#13-endpoint-integral-equations)
verify the regular and divided contractions, forward holomorphy,
the real-segment inverse and the divided Taylor bound. Joint
dependence on the input data, identification of the lifted angles
and reconstruction from the Einstein equations are written
arguments here. The earlier [Lean matching theorem](lean/MatchResult.lean)
remains independent of this strengthening.

See [certified brackets](SHOT_EXAMPLES.md) for applications of the
single cut and [fixed axis values](FIXED_AXIS.md) for the finiteness
and multiplicity theorems when only the angular constant varies.
