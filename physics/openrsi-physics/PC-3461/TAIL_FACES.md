# Transversality on the three zero-constant faces

We prove the following statements by estimates and a finite
interval computation. The statements further restrict the
[high-order theorem down to zero](TAIL_ZERO.md). Its analytic
proof is independent of the computation here.

**Theorem.** At \(K=0\), use a unit inward slope and the jets
\[
 g=G(0),\qquad P_0=G_x(0)+2g(1-g),\qquad
 D_0=G_{xx}(0)+2(1-g)(P_0-g).
\]
On each open face of the positive octant, fix the ratio of
the two positive jets. There is a unique cap tending to \(E_+\),
and the radial direction is transverse to the analytic stable
test. The one exception is the ray
\(g=0,\ D_0=2P_0\), where no such cap exists. Including the
three vertex passages, the resulting locus is an open arc.

Consequently there are \(K_1>0\) and \(N\) such that for
\(0<K\le K_1,\ n\ge N\) the entire order-\(n\) space with
ordered axes and the two affine resonances included is
**one regular circle** at fixed \(K\). It varies smoothly in \(K\),
with no critical values in the strip. The integers
\(m_\pm(K)\) of [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md)
both vanish there. Zero is therefore excluded as an accumulation
level of the additional critical values at high order.

The thresholds are existential. The numerical work is confined
to a compact radial and angular domain on the limiting faces.
Sections 1–5 prove the radial assertion. Section 6 deduces the
topology. Section 7 records the arithmetic assumptions and replay.

## 1. The finite domain

Use the unit-slope cap construction of
[TAIL_ZERO, §§1–3](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles),
with \(Q(0)=0,\ Q_x(0)=1\). On these faces \(J=0\) at positive
inward distance. Set
\[
 x_s=q=\sqrt Q,\quad t=\sqrt2s,\quad R=(\log q)_t,\quad
 L=P/G,\quad H=(\log L)_t,\quad p=(\log(G^3L))_t.
\]
Here \(R\) differs from the volume derivative of \(Q\).
Both \(G,L\) are positive in the interior. With primes denoting
\(t\)-derivatives, the polynomial system is
\[
 \begin{aligned}
 Z&=(p^2+pH+H^2)/3,& 6G&=4-L+4Rp-2Z,\\
 R'&=\tfrac12-L/4-R^2+Rp-Z/2,&p'&=Rp-Z,\\
 L'&=LH,& H'&=1-L-RH .                                    \tag{1}
 \end{aligned}
\]
Thus \(G'=G(p-H)/3,\ R'=(3G-1)/2-R^2\). Use the equilibria
\[
 (R,p,L,H)(E_\pm)=(\pm1/2,0,1,0),\qquad
 (R,p,L,H)(A_+)=(1,1,0,1).
\]
The energy relation eliminates \(G\) regularly near \(E_+\).
The stable graph in the cited proof is exactly the local forward
stable manifold for (1). In particular a tangent to the stable
test must give a decaying variation in (1). The time origin
used after a finite cut may vary smoothly with the parameters,
since its derivative adds a multiple of the decaying vector
field along the stable trajectory. Constant rescaling of \(q\)
does not affect these variables.

Hereafter we need only enclose caps converging to \(E_+\). They
satisfy
\[
        G\le1,\qquad 8G^3L\le1,\qquad p\ge0,\qquad R>-1/\sqrt2.
                                                               \tag{2}
\]
Indeed the maximum test for \(G\) applies since \(G\to1/2\),
and a value \(g>1\) would have \(G_x(0)>0\). The function
\(p/q\) is nonincreasing with limit zero, giving both middle
inequalities. Equality \(p=0\) at finite positive time requires
the constant \(G=1/2,\ L=1\) solution by \(Z=0\) and uniqueness.
For negative \(R\) use \(R'\le1/2-R^2\).
In particular \(x\) increases without bound at the positive end.

We use the following explicit bound, also useful with \(K>0\),
\[
               g/2+3P_0/16+D_0/48\le1.                      \tag{3}
\]
For the scalar mode put \(Y=G_{xx},\ W=G_{xxx}/G\).
The analytic jets and equations give
\[
    Y_x=GW,\quad QW_x+3Q_xW=-10Y,\qquad Q_{xx}=6G-2.          \tag{4}
\]
Scale the linear pair \(Y,W\) temporarily to \(Y(0)=1\),
with \(W(0)=-10/3\). If \(Y(0)\) was zero both vanish.
For \(0<x\le1/4\) the ratio \(Q/[x(1-x)]\) is nondecreasing
by the integral formula for \(Q-x(1-x)\) and \(G\ge0\).
As long as \(W\le0\), \(Y\le1\), so
\[
 -W(x)=10 Q^{-3}\int_0^x Q^2Y
    \le \frac{10(1/3-x/2+x^2/5)}{(1-x)^3}
    \le 10/3+10x,\qquad Y(x)\ge1-10x/3-5x^2.
\]
Also \(xQ_x-Q\le2x^2\le Q\). Hence \(Q^2/x^4\) is
nonincreasing and the \(Q^2\)-weighted mean of the coordinate
on \([0,x]\) is at most \(5x/6\), by comparison with the
weight \(x^4\). Thus the weighted mean of \(Y\) is at least
\(1-(10/3+5/4)5/24>0\), keeping \(W<0\) throughout.
Integrating the bounds on this normalized \(Y\) twice gives
\[
 G(1/4)=g+\tfrac14(P_0-2g(1-g))
             +c_0(D_0-2(1-g)(P_0-g)),\qquad
                       1/48\le c_0\le1/32 .
\]
This proves (3).

Use the three pairs \((g,P_0),(g,D_0),(P_0,D_0)\), with the
missing jet zero. Each pair is \((r,r\theta)\) or
\((r\theta,r)\) with \(0<\theta\le1\). The only direction
to be propagated is \(\partial_r\) at fixed \(\theta\).
The program covers each sector from \(r=0\) to 1, 8 or 128
according as the larger jet is \(g,P_0,D_0\). These are
sufficient by (2)–(3). The exceptional ray is
\(\theta=1/2\) in the last sector. There \(G=P_0x\) by
(4), precluding an \(E_+\) cap. Its unique \(E_-\) cap
is the [double end](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
\(\mathcal D\), at \(P_0=1/4\).


## 2. Tests at the positive equilibrium and at a vertex

The first test, `excluded`, simply detects a strict violation
of (2). The other three tests prove transversality **if** the
cap converges to \(E_+\). In particular they need no lower
bound on the distance of a nonconverging trajectory from
the stable manifold.

### Positive equilibrium

Use coordinates \(p=k^2 h,\ H=kb,\ L=1+ka\), with a dyadic
\(0<k\le1\) chosen for conditioning. Write
\[
 z=(k^2 h^2+khb+b^2)/3,\qquad d=4Rh-2z .
\]
A convenient extra exclusion for \(L>0\) is
\(3d>2a^2/\min(1,L)^3\). Indeed \(k^2 d\le3L^{-1/3}+L-4\)
by (2) and Taylor's formula gives the opposite inequality
to this exclusion. Put
\[
 u=R-\tfrac12,\quad w=u-k^2h/3+k(a-2b)/12,\quad
 X=a+b/4,\quad S^2=X^2+15b^2/16,\quad
 D=\max(|h|,|w|,S).
\]
The rates of the linear part on \(h,w,S\) are
\(1/2,-1,-1/4\), respectively. In the corresponding norms
the quadratic parts have bilinear bounds \(2.7,6,2.5\)
times the product of the two \(D\)'s. For instance
\(|a|,|b|\le1.04 D,\ |u|\le1.60D\), and the bounds follow
by multiplying these component estimates in
\[
 \begin{aligned}
 R'&=\tfrac14-R^2+k^2(Rh-z/2)-ka/4,&h'&=Rh-z,\\
 a'&=b+kab,& b'&=-a-Rb .
 \end{aligned}
\]
The [algebra checks](verify_face_identities.py) include the
coefficient bounds and the following vertex computation.

Inside \(D\le0.051\) the stable faces \(|w|=0.051\)
and \(S=0.051\) are strictly inward. Neither \(|h|=0.051\)
face can occur on a cap satisfying (2). For positive \(h\)
use the extra exclusion, \(L\ge0.94,\ R\ge0.5-1.60D\)
and \(z\le(1+1.04+1.04^2)D^2/3\). Hence a stable cap in
the smaller block \(D\le0.05\) stays in this block of
radius \(0.051\). The cone
\[
             |\delta h|>\max(|\delta w|,S(\delta a,\delta b))
\]
is invariant with \(|\delta h|\) growing at rate at least
\(0.5-2\cdot2.7\cdot0.051>0.22\). The competing boundary
rates are at most \(-1+12\cdot0.051\) and
\(-1/4+5\cdot0.051\). The test `eplus` verifies this
cone and the smaller block, which rules out a stable tangent.

### Vertex

At \(A_+\) use coordinates
\[
 \begin{pmatrix}R\\p\\L\\H\end{pmatrix}
   =\begin{pmatrix}1\\1\\0\\1\end{pmatrix}+M
       \begin{pmatrix}u\\v\\w\\l\end{pmatrix},\qquad
 M=\begin{pmatrix}
 c&\nu&0&1/4\\
 3/2&2\nu-1&1&7/8\\
 0&0&0&1\\
 -c/(1+\nu)&1&1&-5/8
 \end{pmatrix},\qquad
 \nu=(\sqrt5-1)/2,\quad c=3/[2(2+\nu)].
\]
The diagonal rates are \(\nu,-1-\nu,-1,1\).
Use the block
\[
 |u|\le1/32,\qquad |v|,|w|\le1/256,\qquad 0<l\le1/2048 .
\]
In this block, \(H>0.98,\ |G-1-u|<1/100\). The nonlinear
parts of the \(v,w\) equations have absolute value below
\(1/1000\). Thus these faces point inwards and \(u=1/32\)
is impossible on a stable cap by (2). Since \(l'=lH\),
there must be finite exit through \(u=-1/32\) or \(l=1/2048\).

Test `ablock` checks this block and the cone, up to a common
sign,
\[
 \delta u>0,\qquad |\delta v|,|\delta w|\le\delta u/16,
                   \qquad|\delta\log l|\le2\delta u .
\]
In the cone, the variations of the first three quadratic
terms are bounded by \(\delta u/32\) and
\(|\delta H|\le\delta u/2\). Thus \(\delta u\) grows at
rate at least \(\nu-1/32\), and the cone is invariant by
the boundary inequalities, using \((\delta\log l)'=\delta H\).

Before any use of this test, `edges` certifies both exit
sections without using this block test. All of \(u=-1/32\)
is excluded by finite propagation using (2). At \(l=1/2048\)
it propagates the entire cone with \(\delta u=1\), using
eight subintervals for \(u\), and obtains either exclusion
or the positive equilibrium test. Here the variational field
is propagated to the exit **at the time of the reference
orbit**, so one does not differentiate an exit time.

## 3. Test at the double end

The remaining test, `doubleTest`, uses the
[incoming criterion](FACE_DOUBLE.md). In the notation of
that criterion let
\[
   \ell=\log L,\quad \alpha=(\ell,H),\qquad
     (Y,P,A,B)=\delta(R,p,\ell,H).
\]
It suffices to verify
\[
 \begin{aligned}
 &R\le-0.4,\qquad 10^{-7}\le p\le10^{-6},\qquad
                  |\alpha|\le10^{-6},\\
 &Y\ne0,\qquad |P|\le10p|Y|,\qquad
                    |(A,B)|\le4|\alpha|\,|Y|.                \tag{5}
 \end{aligned}
\]
For example the implementation uses the thresholds
\(1.0001\cdot10^{-7},9.999\cdot10^{-7}\) on \(p\) and
\(9.999\cdot10^{-7}\) on \(k|(a,b)|\).
In this range either direction of conversion from \(ka\)
to \(\ell\), or \(k\delta a\) to \(A\), costs at most
\(1.00001\). Thus a direct test with factor \(3.99\) in
\((a,b)\) is sufficient for the angular inequality.

To include boxes containing the exceptional ray we also use
a relative estimate. On any candidate cap off that ray
\(\alpha\ne0\), since the initial oscillator would otherwise
vanish identically and \(p>0\) would preclude decay to \(E_+\).
The constant \(p=0\) case is on the first face and never
uses this test. For \(|R|<2\) put
\[
 E(v,w)=v^2+w^2+Rvw,\qquad
 \Pi=\sqrt{E(A,B)/E(\ell,H)} .
\]
Then
\[
       \Pi'\le
 \frac{(|R'|+8|L-1|)\Pi+2|Y|}{2-|R|} .                     \tag{6}
\]
In fact the energy derivative is
\(-RE+R'vw+(2w+Rv)f\), with \(f=1-L+\ell\)
or \(f=(1-L)A-YH\), respectively. Use
\(|1-L+\ell|\le|\ell||L-1|\),
\(|2w+Rv|\le2\sqrt E\), and
\(E\ge(2-|R|)(v^2+w^2)/2\). The upper derivative estimate
also holds at zero. At the test point \(|R|\le0.54\), so
\(\Pi\le2.99|Y|\) suffices for (5).

The program carries these bounds optionally. A negative
`rel` means no relative bound. On the double-end chart
it carries an upper bound on \(\Pi\) and on the vertex
chart one on \(|\delta\log L|\). For a time step of size
\(\tau\), if \(\Pi'\le\beta\Pi+C\) by uniform step bounds
with \(\beta\tau<1\), its supremum is bounded by
\((\Pi_{\rm in}+\tau C)/(1-\beta\tau)\). For a vertex
use \((\delta\log L)'=\delta H\). Relative bounds scale
with the tangent, including when the tangent is normalized.


## 4. Reaching the first cut from the axis

Here are the series and error checks used in `initial`.
Choose a positive dyadic volume cut \(x_*\) and expand in
\(z=x/x_*\), evaluating at \(z=1\). Use the four series
\[
     g(z)=G/r,\quad Q_1(z)=Q/x,\quad Y(z)=G_{xx}/r,\quad
                            W(z)=G_{xxx}/(rG).
\]
Write their coefficients \(g_j,q_j,Y_j,W_j\), respectively.
Put \(g_0=g(0),\,P=P_0/r,\,D=D_0/r\), given directly by
\(0,1,\theta\). The initial terms are
\[
 q_0=1,\quad q_1=x_*(3rg_0-1),\quad
 g_1=x_*(P-2g_0(1-rg_0)),\quad Y_0=D-2(1-rg_0)(P-g_0).
\]
From (4),
\[
 \begin{aligned}
 Y_n&=(x_*r/n)\sum_{j<n}g_j W_{n-1-j} &&(n>0),\\
 g_{n+2}&=x_*^2Y_n/((n+1)(n+2)),&
 q_{n+2}&=6x_*r g_{n+1}/((n+2)(n+3)),\\
 W_n&=(-10Y_n-\sum_{j=1}^n(n+3+2j)q_jW_{n-j})/(n+3).
 \end{aligned}
\]
In particular these scalar functions after scaling extend
regularly even to \(r=0\) on the certified cuts.

Compute through degrees \(N,N,N+2,N+3\) for \(Y,W,g,Q_1\).
For a whole box carry the derivatives \(r,\theta,r\theta\)
where the last denotes the mixed partial. Use the submultiplicative norm
\[
 |v|+\eta(|v_r|+|v_\theta|)+\eta^2|v_{r\theta}|,\qquad
                          \eta=1/32.
\]
For a center evaluation only absolute values are needed.
Let \(\bar G,\bar W,\bar Q\) be sums of the computed norms,
with \(q_0\) omitted and \(\|q_j\|\) weighted by
\(1+2j/(N+4)\). Let \(R_1\) sum the known products
\(\|g_i\|\|W_j\|\) with \(i+j\ge N\), and \(R_2\) the
known \(\|q_i\|\|W_j\|\) with \(i+j\ge N+1\) and the
same weight on \(q_i\). A sufficient certificate for the
remaining sums \(y,w,g_*,q_*\), with **unweighted** \(q\)
tail, is
\[
 \begin{aligned}
 y&\ge\frac{x_*\|r\|}{N+1}
            (R_1+\bar G w+g_*(\bar W+w)),\\
 g_*&\ge\frac{x_*^2y}{(N+2)(N+3)},\qquad
 q_*\ge\frac{6x_*\|r\|g_*}{(N+4)(N+5)},\\
 w&\ge R_2+\frac{10y}{N+4}+\bar Q w+3q_*(\bar W+w).
 \end{aligned}
\]
This follows by induction on every finite partial sum in
the order of the recurrence, since in the last equation
the factor on a \(q_j\) is always below 3. The bounds for
the tails of \(zg_z,Q_x\) are \((N+3)g_*,(N+5)q_*\)
from the same denominators. This proves convergence and
the evaluations including derivatives. The equations hold
first on the open disk and at the cut by the bounds and
interior continuation on any candidate cap.

For the conversion write \(X=x+c\), with \(c=1,-1/2,-2\)
on the three faces in order. Indeed
\(Q(\log GP)_x=2(Q_x-X)/3\) by
[the flux law](TAIL_ZERO.md#1-complete-limiting-trajectories)
and the respective vanishing orders of \((G,P)\) at the axis,
\((0,0),(0,1),(1,1)\). At the cut use
\[
 V=\sqrt{Q/2}\,g_x/g,\quad R=Q_x/(2\sqrt{2Q}),\qquad
 p=V+2(Q_x-X)/(3\sqrt{2Q}),\quad H=p-3V,
\]
and recover \(L\) by (1). These explicit formulas with
denominators checked at the cut define the functions used
for Taylor estimates also at parameter values where no cap
exists.

### Removable relative estimates

For the vertex direction \(\theta=0\), the converted \(L\)
vanishes identically in \(r\). One way to check this identity
uses the formal equations
\[
    A=QG_x/G,\quad A_x=2G-2,\quad Q_{xx}=6G-2,\qquad
    G=x^\alpha g_*(x),\quad A(0)=\alpha ,
\]
where \(\alpha=0,1,2\) for the sole nonzero factor \(g,P_0,D_0\),
respectively. Choose \(g_*(0)=r/\alpha!\) for \(r>0\).
These formal series are determined successively from
\(x(g_*)_x/g_*=A/(Q/x)-\alpha\), with the required initial
jets. For instance \(G_{xx}(0)=2g(1-g),-2P_0,D_0\)
in the three cases. Direct differentiation gives (4) and,
with \(d=2(Q_x-X)/3\),
\[
          (Q_x(A+d)-A^2+Ad-d^2-Q(6G-4))_x=0 .
\]
The expression is zero at the axis for the listed \(c,\alpha\)
in each sector. Also \(G_{xxx}/G\) has at worst a pole of
order two, excluded by (4) since the only possible pole
order there is three. Thus the formal series agree with
the convergent scalar recurrence. Clearing denominators
extends the energy identity to the cut, where it gives
\(L=0\) in the conversion. This argument does not require
the special vertex series to be a positive cap. At \(r=0\)
use continuity. At the double-end reference
\(\theta=1/2\) in the last sector, the explicit affine
solution gives \(L=1,H=0\) at the cut.

On boxes near either reference \(\theta_c\) run the derivative
bounds also over an interval enlarged to contain the reference.
For each constant reference component \(v\), use
\(v_r=(\theta-\theta_c)v_{r\theta}(r,\tilde\theta)\)
and likewise the first-derivative estimate for
\(v-v(r,\theta_c)\). At a vertex we can initialize
\(|\delta\log L|\) for \(\delta=\partial_r\) by
\(\sup |L_{r\theta}|/\inf L_\theta\) when the denominator
is positive. Away from the vertex one can use
\(|L_r/L|\) directly. For the double-end test an upper
bound on \(|(A,B)|/|\theta-\theta_c|\) uses
\(L_{r\theta}/L,H_{r\theta}\) with independent intervals.
A lower bound on \(|\alpha|/|\theta-\theta_c|\) is given
by either derivative \(L_\theta/L,H_\theta\) of fixed
strict sign and bounded away from zero. Conversion from
the Euclidean ratio to \(\Pi\) costs a factor at most
\(\sqrt7<2.7\) for \(|R|\le1.5\).

## 5. Propagation and subdivision

A box represents both a state and a direction. In a chosen
invertible numerical basis \(b_j\) it has state
\(c+\sum b_j\xi_j\), \(|\xi_j|\le r_j\), and normalized
tangent \(\sum b_j\zeta_j\), \(\zeta_0=1,\ |\zeta_j|\le s_j\)
for \(j>0\). Set \(s_0=1\). Initially use the center and
the two columns of partial derivatives from §4, enclosing
state errors by the center error and the derivative errors
times the parameter radii. The first column is the radial
tangent with its derivative error. Two further columns
start with zero radii.

A step uses a Taylor series through degree \(N=13\) in time
scaled to \([0,1]\). The equations are those of §2 with
\(R\) in place of \(u\), except that on the vertex chart
\(k=1\) and \(a=L\). Thus in general, if \(L=C+ka\)
with \(C=0\) or 1, use
\[
 R'=1/2-C/4-R^2+k^2(Rh-z/2)-ka/4,\quad
 a'=(C+ka)b,\quad b'=1-C-a-Rb.
\]
Each scalar coefficient is enclosed together with its
directional derivative as
\[
 T=x+\sum v_j\xi_j+e,\qquad \delta T=\sum v_j\zeta_j+f,\quad
                |e|\le r,\quad |f|\le d.
\]
Put \(\Delta=r+\sum|v_j|r_j,\ D=d+\sum|v_j|s_j\).
In a product of two such coefficients use the constant
and linear terms and add to their error radii
\[
 \begin{aligned}
 &|x_1|r_2+|x_2|r_1+\Delta_1\Delta_2,\\
 &|x_1|d_2+|x_2|d_1+\Delta_1D_2+D_1\Delta_2 ,
 \end{aligned}
\]
respectively. This is the computation in `T, Acc, advance`.

For absolute estimates on each coefficient use the pair
\((|x|+\Delta,D)\). In the linear and bilinear parts of
the right hand side take absolute coefficients, using
the product rule for the second component. Call the resulting
positive maps \(L_0,B_0\). The linear bound may always
include the \(C=1\) term. Let \(A\) sum all the known
absolute estimates and \(T_0\) sum the linear term of
degree \(N\) and all known bilinear terms of degree at
least \(N\). For step length \(\tau\), accept a tail
bound \(e\) only if componentwise
\[
 e\ge \frac{\tau}{N+1}
    (T_0+L_0 e+B_0(A,e)+B_0(e,A)+B_0(e,e)).
\]
Again every finite partial tail obeys this bound by induction.
This proves convergence, with the endpoint value obtained
by continuity in the integral equations. The sums with
tails bound the entire step for the relative estimates in §3.

At the step end a change of scale \(k\) is allowed. To change
basis, the selected numerical matrix is inverted by interval
elimination, checking every pivot. Apply that inverse to the
propagated columns and error box to get radii in the new
basis. The first component of every propagated tangent must
have positive lower bound. Divide the remaining tangent
radii and any relative bound by that lower bound, thereby
allowing renormalization of each actual vector. The numerical
choice of frame only affects efficiency.

One may split a state box in half along a basis vector.
Roundoff in translating the two centers is enclosed using
the interval inverse of the basis. Both halves retain the
tangent bounds. A shortcut `drop` with dummy tangent uses
**only** state exclusion. If any continuation is inconclusive,
the program can instead bisect the initial parameter box
and start again. All boxes must ultimately be certified.
Neither exceeding a budget nor failure of any convergence
or invertibility check counts as success.


## 6. Uniqueness and topology

The [certificate](verify_tail_faces.cpp) verifies the
hypotheses of the preceding tests on the entire domain
of §1. Thus \(\partial_r\Phi\ne0\) at every convergent
cap, with \(\Phi\) the stable test of
[TAIL_ZERO, §3](TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
This also applies where the two sectors in a face meet.

Projection of these caps to the positive ratio of the
two jet factors is proper over compact subintervals avoiding
the exceptional ray. To see this, take a subsequence with
convergent jets by (2)–(3). The compactness proof in
[TAIL_ZERO, §§1–2](TAIL_ZERO.md#1-complete-limiting-trajectories)
applies to the inward half-lines. The upper and lower Riccati
bounds after a short axis piece are uniform, the energy
relation bounds all the other variables there, and the
scalar germs converge. Zero limiting jets are impossible,
since then \(G\equiv0\) on the interior by (4) and
\(R'=-1/2-R^2\) precludes a complete forward solution.
With two positive limiting jets \(L>0\) on the interior.
Indeed the leading value or coefficient of \(L\) is
\(P_0/g,2D_0/g,D_0/(2P_0)\) in the three cases.
By (2), \(G^3L\) has a positive limit at the far end.
The limiting cap tends to \(E_+\) or \(E_-\) by
[the half-line argument](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
Only \(\mathcal D\) can tend to \(E_-\). Convergence to
\(E_+\) is locally uniform in the required tail sense,
since a first exit from a fixed small neighborhood after
approach arbitrarily close would yield a nonconstant bounded
full-line solution starting at \(E_+\), excluded in that
proof. This proves properness and ensures that the analytic
test describes the caps locally. Sufficiency also follows
directly by forward stability, positivity of the nearby
initial germs and propagation of \(G,L>0\).

Thus the count is finite and locally constant on each of
the four open intervals of ratios. Each has a vertex end.
Consider a converging sequence of stable caps approaching
such an end in ratio. By the same compactness, the limiting
jet has exactly one positive factor. Its limit cap has
\(L=0\) by the vertex identities in §4 and is the unique
unit-slope vertex cap tending to \(A_+\) by
[TAIL_ZERO, §2](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
The transition from \(A_+\) to \(E_+\) on the sequence,
centered at first exit from a small vertex neighborhood,
converges on subsequences to an \(A_+\to E_+\) connection.
Indeed the list of full-line limits in that proof allows
only this type, with the same no-exit argument at the two
ends. There is exactly one such connection up to translation,
and it is transverse by [TAIL_CONNECTION](TAIL_CONNECTION.md).

Consequently [the passage chart](TAIL_ZERO.md#4-a-one-sided-test-at-each-vertex-and-connection)
applies on each of these two sides of the vertex at \(K=0\).
For clarity, its incoming variable \(\rho\) now equals one
of \(\pm1\), the incoming cut is on the corresponding
vertex cap after rescaling \(L\), and the outgoing cut is
on the connection. Between them all states stay near
\(A_+\) by the full-line limit argument, exactly as in
that chart construction. This gives coverage of every such
sequence, using the two face extensions there. Conversely
the graph at \(K=0,\ j\ne0\) reconstructs the corresponding
positive interior with the required face jet. In these
coordinates the stable equation is
\[
                 \Phi(z,j,H(z,j,0),0)=0 .
\]
Here \(H\) is the incoming graph of the passage chart.
By transversality its \(z\)-derivative as a composed
equation is nonzero at the added point, since \(H_z=0\)
there. Hence there is one arc for each sign of \(j\).
The ratio coordinate \(\theta\) tends to zero along each
such arc and has nonzero derivative away from zero by
radial transversality and the chart inverse. Thus each
small positive ratio occurs once. This proves the count
on all four intervals. Gluing across the three vertices
gives a single open arc, equivalently the boundary of the
projectivized jet triangle minus the exceptional direction.

### Return to large finite order

Use [the uniform cut and matching neighborhood](TAIL_ZERO.md#6-the-uniform-cut-and-the-end-chart-domain)
for the positive extreme of the log slope ratio.
At \(K=0\) the stable equation is regular on every face
in this neighborhood and in the vertex charts by the results
just proved. On overlaps the tests agree up to positive
units. Every retained zero in its closure is interior to
the matching neighborhood by the last paragraph of the
cited construction, since negative values approach every
such zero. On the cut \(\mathcal R=w\), the unperturbed
equation is transverse. In detail, those zeros are approached
by positive-\(K\) exact matches with \(n\) tending to infinity.
In the regular strip their jet derivatives in \(\mathfrak r\)
are bounded, with \(d\mathcal R/d\mathfrak r\to1\).
Passing to a subsequence gives a tangent to the unperturbed
zero set on which \(d\mathcal R=1\). There are exactly two
cut points. Indeed the two exact points, one of each sign,
have subsequential limits. They cannot coalesce since the
affine locus stays away from the cut by the affine test
in [TAIL_ZERO, §7](TAIL_ZERO.md#7-interpolating-the-full-surfaces).
Each limiting cut point persists uniquely by the two
independent derivatives, so a third is impossible.

The resulting compact regular curve with two boundary
points at \(K=0\) is a single interval. It lies on the
open arc proved above, which precludes any circle component.
For all sufficiently small \(K\ge0\) and large \(n\),
the exact equations are uniformly small \(C^1\) perturbations
in the chart variables at fixed \(K\) of this regular
equation. This uses (8), (10), (12) of TAIL_ZERO and
the blending construction there. Equivalently take
\(\sqrt K\) as parameter near zero. No new zeros can
enter from the boundary of the neighborhood by compactness
and the preceding sign argument. The regular interval
therefore persists, including its transverse boundary on
the cut. For instance interpolate linearly with the limiting
test and lift the parameter as in §7 of the cited proof,
solving in \(z\) at fixed \(j\) near the vertices.
The reflected interval and the two interior sign intervals
attach to give one circle, with no critical point of \(K\).
This proves the theorem by the fixed-level count of
[TAIL_STABILIZATION](TAIL_STABILIZATION.md).

## 7. Replay and rounding

Run in this directory, using Python with SymPy for the first
command. The second command checks the independent connection
theorem. The last two commands build and run the face proof.

```sh
python3 -B verify_face_identities.py
python3 -B verify_tail_connection.py
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread verify_tail_faces.cpp -o /tmp/pc3461-faces
/tmp/pc3461-faces 12
```

Use assertions enabled in both languages. The argument to
the executable is the number of workers from 1 to 32, with
8 the default. One run of the last command on Apple silicon
took about 73 seconds wall time and 460 CPU seconds. The
output was

```text
PASS A+ exit sections.
PASS six face sectors (418 angular intervals, 150273 accepted axis boxes, 94 A+ and 109 double-end tests).
```

The pass condition is exhaustive coverage. The intermediate
counts can depend on numerical frame choices. Each angular
partition uses exact dyadic grid points with no gaps.
Bisections of axis boxes check exact half widths and center
shifts, using subtraction of operands within a factor two.
Only thread-local boxes are mutated. The work index is atomic.

Use IEEE binary64 round-to-nearest, gradual underflow,
correctly rounded arithmetic operations and square root,
without excess precision, contraction or reassociation.
The program checks format, rounding mode and gradual
underflow, with build guards against `NDEBUG` and fast
math. Elementary functions other than square root in the
frame heuristics require no accuracy assumption. Powers of
two used for the mesh are exact.

Here are details of the outward rounding budget.

* `I(x,r)` encloses \(x\pm r\). Use machine error
  \(2^{-53}|z|+2^{-1074}\) for an operation with exact
  value \(z\). A rounded center of magnitude \(a\) is charged
  `roundbound(a)` or \(2^{-51}a+2^{-900}\).
  For radii, `up` and `wide` multiply by
  \(1+2^{-47}\) and \(1+2^{-38}\) respectively and add
  \(2^{-900}\). Even allowing for rounding the inflation,
  these cover chains of 32 and 4096 positive operations
  respectively, by the product bound \((1-2^{-53})^{-j}\).
  Signed centers in sums and products get their own error
  charges. The magnitude of a reciprocal deviation is bounded
  by \(|1/x|r/(|x|-r)\) plus center roundoff. For square
  root use \(r/(\sqrt x+\sqrt{x-r})\) plus center roundoff.
  The subtracted denominators must be positive and above
  \(2^{-900}\), so their relative error bounds also apply.
  Endpoints charge for rounding the last subtraction or addition
  by the center charge together with inflation of the radius.
* The longer positive sums in the axis proof go only up to
  degree 120 plus three, with each inner sum accumulated once.
  The acceptance inequalities use positive operations with
  `wide` on their right sides. Division by \(1-\bar Q\)
  is only used in choosing a proposed bound. The positive
  convolutions for the time-series tails have degree 13.
  Each `Abs` accumulation before widening has fewer than
  4096 operations on any path. The absolute estimates from
  the coefficient boxes are themselves widened.
* In `Acc` the signed constant and linear terms are accumulated
  before charging roundoff. Simultaneously accumulate the
  absolute majorants of the state and derivative terms,
  including the absolute sums of linear terms weighted by
  the radii via \(|x|+\Delta,D\). In a convolution these
  use the product and its product rule. All rounding errors
  in the signed terms, weighted and summed, are covered by
  \(2^{-40}\) times these majorants, then `wide` on the
  resulting errors. Indeed each path through products,
  summation, scaling and final addition has fewer than
  100 operations, including the rounded factors \(1/3\)
  and \(\tau/(n+1)\). Even with the analogous error in the
  absolute sums this costs less than \(2^{-45}\) times
  the majorant, plus the underflow allowance.
* The additive guard \(2^{-900}\) allows over \(2^{170}\)
  amplification of an underflow error. In these positive
  sums the largest potential amplification before a guard
  is by a radius or tangent weight below \(10^{20}\)
  in the linear columns. Polynomial products in the positive
  tail sums are formed before the bounded equation factors.
  In the axis sums the remaining factors are bounded by
  the cut, the jet norm below 130 and small integer weights.
  Even 4096 such errors times \(10^{20}\) times \(2^{20}\)
  fit the guard. Basic interval products form each pairwise
  product directly. In the reciprocal formula an underflow
  in \(r/(|x|-r)\) for nonzero representable \(r\) requires
  \(|x|-r\ge1\), so the next factor cannot amplify it.
  Inputs to the inflation functions must be nonnegative
  and below \(10^{100}\), or the attempt fails. Basis
  entries, box centers and radii are checked below
  \(10^{20}\) in magnitude. Invalid pivots, out-of-range
  estimates and failed tail checks cannot certify a box.
* Strict comparisons with non-dyadic thresholds use slack.
  For example the positive equilibrium test uses \(0.05\)
  inside \(0.051\), the negative Riccati exclusion uses
  \(-0.708\), and the double-end comparisons use
  \(9.99,3.99,2.99\) inside the bounds from §3. Exact
  dyadic tests use interval endpoints or outward radii.

This is a computer-assisted analytic proof. Its computational
inputs are the specified interval checks, the connection
certificate and elementary algebra. It is separate from the
[Lean scope](FORMAL_SCOPE.md).
