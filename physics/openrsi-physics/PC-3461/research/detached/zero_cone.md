# A quadratic test for a regular return at order zero

Take a complete non-affine solution of order zero with $W=G_{xxx}/G>0$.
Use $dx/ds=\sqrt Q$ and write
$$
 Y=(G,A,b,U,V)=(G,\sqrt Q\,G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
$$
In the [polynomial flow](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
this replaces $(r,u,v)$ by $(-b,U,-V)$. Subscripts $s$ denote derivatives
in the forward time towards the second axis.

**Test.** At an interior point suppose
$$
 G\ge .60,\qquad 2.25\le b\le4,\qquad
 0<A\le .24,\qquad 0<U\le .18 .
$$
If a two-dimensional plane of state variations there is positive
definite for the symmetric form $C$ below, its variations cannot
all be tangent to regular returns. In particular, when the plane
comes from two fixed-$K$ shooting directions, the fixed-$K$
differential of the [divided shot](../../UNIFORM_SHOT.md) is nonzero.
The matrix uses exactly the coordinate order and signs in $Y$.
$$
 100C=\begin{pmatrix}
 -1110&-453&-494&-695&632\\
 -453&-1110&-251&-1110&605\\
 -494&-251&318&-1110&199\\
 -695&-1110&-1110&-1110&-1110\\
 632&605&199&-1110&673
 \end{pmatrix}.
$$

## Forward bounds on the matched solution

The equations are
$$
 G_s=A,\quad A_s=-bA/2+U,\quad b_s=b^2/2+2-6G,\quad
 U_s=-bU+GV,\quad V_s=-10U+3bV/2 .
$$
Since $G_{xxx}=GW>0$, both $G_{xx}$ and $G_x$ stay positive to
the right, so $G$ increases. At any zero of $b_s$ one would have
$b_{ss}=-6A<0$. A nonpositive $b_s$ could therefore never become
positive again. This contradicts $b\to+\infty$ at the right simple
axis. Thus $b_s>0$ and
$$
 G<\min\{1,(b^2+4)/12\}
$$
by the [regular-profile bound](../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds).
In particular $b$ reaches 4 if it has not already done so.

Set $j=V/U$. Then $j_s=-10+5bj/2-Gj^2$ and
$j=\sqrt Q W/G_{xx}\to0$ at the right axis. Consider
$$
 J(b)=
 \begin{cases}
 12b/(b^2+4),& 2.25\le b\le\sqrt8,\\
 \sqrt8,& b\ge\sqrt8 .
 \end{cases}
$$
This is continuous and nonincreasing. At $j=J(b)$ the first piece
gives $j_s>-10+18b^2/(b^2+4)>0$ since $b^2>5$. On the second
piece $j_s>-10+5b\sqrt8/2-8\ge2$. Consequently the region
$j\ge J(b)$ would be forward invariant, contradicting the limit.
We have $0<j<J(b)<3$ and $Gj<b$. Thus $U$ decreases,
$0<V<3\cdot .18=.54$, and on $A=.24$ the derivative $A_s$ is
at most $.18-2.25\cdot .24/2<0$. These bounds hold through $b=4$.

## Propagating positivity

Let $f$ be the displayed flow and let $D$ be its Jacobian,
$$
 D=\begin{pmatrix}
 0&1&0&0&0\\
 0&-b/2&-A/2&1&0\\
 -6&0&b&0&0\\
 V&0&-U&-b&G\\
 0&0&3V/2&-10&3b/2
 \end{pmatrix}.
$$
The [exact verifier](zero_cone.py) proves
$$
                      D^T C+C D-.60 b C\succ0 .                 \tag{1}
$$
It checks the five vertices in $(b,G)$
$$
 (2.25,.60),\ (2.25,(2.25^2+4)/12),\ (2.82,1),\ (4,1),\ (4,.60)
$$
and both endpoints of each of the three remaining intervals
$[0,.24],[0,.18],[0,.54]$. The hull contains the required region.
Indeed on $[2.25,2.82]$ the convex quadratic lies below its secant,
whose right endpoint can be raised to 1 since $2.82^2<8$.
The matrix is affine in all five variables, so positivity at
the 40 vertices suffices.

Transport the plane by the variational equation $Z_s=DZ$ at fixed
elapsed time from the tested state. For every nonzero initial vector
the transported vector remains nonzero. By (1),
$$
 \frac{d}{ds}\left[
   \exp\left(-.60\int_{s_0}^s b(\sigma)\,d\sigma\right)
   Z^TCZ\right]>0 .
$$
The plane therefore stays positive definite through the terminal cut.

## Incompatibility at the cut

At $b=4$ use the [regular-cap tangent bound](zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
In its notation $a=-4A$, $d=16U$, $h=-4V/U$.
We have $|a|<2$, $|d|<3$ and $-4\le h\le-3$. The proof of that
bound is unchanged for $U>0$ since it uses $|d|$ and the same
regular ratio $h$ for either mode sign. For a tangent vector with
$\delta b=0$ it gives
$$
 |\delta V-k\delta U|\le3U\max\{|\delta G|,|\delta A|/2,
                       4|\delta U|/5\},\qquad
 k=V/U\in[3/4,1].
$$
Indeed $\delta V-k\delta U=-U\delta h/4$.

For fixed nonzero $w=(\delta G,\delta A,\delta U)$, the possible
last coordinates are bounded by the extreme values of
$$
    k\delta U\ \pm\ .54\,m_i w_i,\qquad
    k\in\{3/4,1\},\qquad (m_1,m_2,m_3)=(1,1/2,4/5).
$$
The verifier checks that all 12 substitutions into $Z^TCZ$ with
$\delta b=0$ are negative definite in $w$. The expression is convex
in the last coordinate since $C_{55}>0$, so it is strictly negative
throughout the allowed interval. If $w=0$, the only allowed vector
is zero.

Every two-plane at the terminal time contains a nonzero vector
with $\delta b=0$. For this linear combination the correction from
fixed elapsed time to fixed cut is zero since $b_s>0$. If both
directions were tangent to regular returns, this vector would have
strictly negative form, a contradiction. For the shooting statement,
vanishing differential on each incoming direction would match
the outgoing regular jet to first order at $b=32$ by the
[analytic shot](../../UNIFORM_SHOT.md#3-the-shooting-function).
Transport back to the transverse $b=4$ cut then gives exactly the
forbidden regular tangent vectors. No assertion of regularity of the
zero set is needed.

## Replay

Run `python3 -B research/detached/zero_cone.py` from the project root.
The verifier uses rational symmetric elimination with strictly
positive pivots, negating the terminal restrictions before the test.
The argument is outside Lean. Application to any particular incoming
box requires a separate certificate that the stated bounds and
positive plane hold there.
