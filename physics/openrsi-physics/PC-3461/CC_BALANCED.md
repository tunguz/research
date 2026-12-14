# Endpoint counts on the high-order C–C lines

Consider the non-affine C–C problem at zero angular constant.
For an ordered solution write \(\lambda_i=L(i)=D_i/(2p_i)>0\)
for the endpoint values of \(L=P/G\) in the usual unit-slope jets,
and put
\[
       f_i=\min(\lambda_i,1/\lambda_i),\qquad
       f=\min(f_L,f_R),\qquad
       r_* = \log(k_R/k_L),\quad a_n=2\pi(n+1)/\sqrt{15}.
\]
Here \(k_i\) are the inward slopes of \(Q\), and \(n\) counts
the interior zeros of \(G_{xxx}/G\). The sign refers to this mode
at the left endpoint. By [interlacing](SIMPLE_ENDS.md)
no \(\lambda_i\) equals one.

**Theorem.** At every sufficiently high order, for either sign:

* Any endpoint attaining \(f\) gives a regular local coordinate
  on the C–C locus, including both endpoints in a tie.
* There is exactly one match with \(f_L=f_R\). It is the unique
  maximizer of \(f\) on the smooth line of matches of this sign.
  The two endpoint functions cross there with opposite nonzero
  derivatives. Each \(0<f<f_{\max}\) occurs exactly twice.
  At odd order the tie is the symmetric match. At even order
  it satisfies \(\lambda_L\lambda_R=1\).
* Uniformly on both lines at such orders,
  \[
       1-f\asymp\min\{1,\exp[-(a_n-|r_*|)/2]\}.
  \]
  At the maximizing match \(r_*=o(1)\) and
  \(1-f_{\max}\asymp e^{-a_n/2}\), also at even orders.

These counts concern the smaller of the two endpoint coordinates.
They leave the multiplicities at fixed slope ratio in the transition
region unresolved. The order cutoff is existential. This argument
uses the existing differentiable long-passage estimates, without
a new interval sweep. Its algebra is checked in
[cc_balanced.py](cc_balanced.py). The analysis is outside Lean.

## 1. Reduction to two long sides

The [high-order C–C theorem](DETACHED_CONNECTIVITY.md)
already gives a smooth connected line for each sign. The
[classification of long profiles](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
applies along any unbounded-order sequence at zero as detailed
in [the face argument](DETACHED_CONNECTIVITY.md#applying-the-long-passage-tests-on-the-face).
Use subsequences and reflect as needed.

With one long side and a vertex, the incoming \(f_L\to0\),
while the right cap tends to the affine double end \(\mathcal D\),
so \(f_R\to1\). The
[small](CONNECTED_SHOTS.md) and [large](CC_SECOND_EDGE.md)
angular-ratio charts give regularity at that incoming end.
Here \(|r_*|-a_n\to+\infty\).

With one long side and an incoming cap away from a vertex, the
left limit is a C half-line tending to \(E_+\). It cannot have
\(\lambda_L=1\). The regular equations would give \(L=1\)
and affine \(G\), impossible for a positive bounded affine
function vanishing at the origin of an infinite volume interval.
Thus the limiting \(f_L<1\), while again \(f_R\to1\).
The [face certificate](TAIL_FACES.md) gives a nonzero radial
derivative for the stable test on the incoming C face. Varying
both jets by the same factor leaves \(\lambda_L\) fixed. The
[one-sided matching equation](TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
is this test plus a perturbation converging to zero in \(C^1\)
near the limiting cap. Hence the radial derivative stays nonzero
at the actual matches and \(f_L\) is a regular coordinate.
Here \(|r_*|-a_n=O(1)\).

These two cases satisfy the claimed size estimates along the
subsequence and preclude any tie there. It remains to treat the
case of two long sides, where both caps tend to \(\mathcal D\).
In particular both \(f_i\to1\). We use
[the two-sided matching calculation](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing)
with its [extension to zero](TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation).
The needed extra information is control of the directional
distortion of the central transfer.

## 2. The central oscillator and its quadratic forms

Use proper time \(t=\sqrt2 s\), so \(dx/dt=q/\sqrt2\)
with \(q=\sqrt Q\). Set \(R=(\log q)_t\). The central reference
solution through \(R=0\), scaled to \(q(0)=1\), has
\[
       R=\tfrac12\tanh(t/2),\quad q=\cosh(t/2),
       \quad G=1/2,\quad L=1 .
\]
Thus the exponential rate and rotation frequency in these units
are \(\gamma=1/2,\ \nu=\sqrt{15}/4\).

On this reference, for the linearized mode with zero variation of
the velocity of \(\log(G^3L)\), put \(u=\delta\log L\).
We have \(\delta\log G=-u/3\) by the energy equation, and
\[
 u''+Ru'+u=0,\qquad
 m=\sqrt q\,u,\qquad m''+\Omega^2m=0,\qquad
 \Omega^2=7/8+R^2/4 .
\]
Primes in this section denote time derivatives. The first
equation is the linearized angular equation of
[the double-end analysis](FACE_DOUBLE.md). In particular no
variation of \(R\) enters that equation.

Let \(b=\sqrt{7/8}\). Normalize by
\((b m(0),m'(0))=e_\theta=(\cos\theta,-\sin\theta)\).
The energy \(E=m'^2+\Omega^2 m^2\) has derivative
\((\Omega^2)'m^2\). On either half-line going outward,
\(\Omega^2\) increases from \(b^2\) to \(\nu^2\). Thus
\[
           1\le E\le \nu^2/b^2=15/14 .                         \tag{1}
\]
On the right let \(D e_\theta\) be the limit of
\((\nu m(t),m'(t))\) after removing the clockwise rotation
by \(\nu t\). This limit exists by variation of constants
since \(\Omega^2-\nu^2\) decays exponentially. Its determinant
is \(\nu/b\) by the Wronskian. On the left use \(e_{-\theta}\)
by time reversal. Define
\[
 a(\theta)=|De_\theta|,\qquad
 \psi(\theta)=\arg_{\rm cw}(De_\theta)
\]
with a continuous lift. From (1),
\[
 1\le a^2\le15/14,\qquad
 \psi'=\frac{\nu}{b a^2},\qquad
 |(\log a)'|\le1/28 .                                         \tag{2}
\]
Here primes are now angular derivatives. For the last bound, a
quadratic form with eigenvalues in \([1,M]\) on the unit circle
has derivative bounded by \(M-1\), by diagonalization.

The other form needed is
\[
                  J(\theta)=\int_{\mathbb R} u'^2/q\,dt .
\]
An integration by parts, with time derivatives again, gives
\[
 2J=\int_{\mathbb R}q^{-2}\big[m'^2+(\Omega^2+R^2/2)m^2\big]dt .
\]
Indeed the omitted derivative is \((m m'/q^2)'\), and its
boundary terms vanish by (1). The bracket is between \(E\)
and \((17/15)E\) since \(R^2\le1/4\). By (1) the positive
quadratic form \(J\) has eigenvalue ratio at most \(17/14\),
so
\[
                   |(\log J)'|\le3/14 .                       \tag{3}
\]

## 3. How the endpoint values enter the matching equations

Use lengths \(T_i\) from the central crossing to the end
sections, measured in the new time units. Write
\(a_L=a(-\theta), a_R=a(\theta)\), \(\theta_L=-\theta\),
\(\theta_R=\theta\). Denote the small central amplitude by
\(d>0\), using the normalization in §2. The matching equations
from [the two-sided calculation, §§3–5](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities)
then give
\[
 \begin{aligned}
  \nu T_i+\psi(\theta_i)&=\alpha+j_i\pi+o(1),\\
  d^2 J(\theta)&=A(e^{-\gamma T_L}+e^{-\gamma T_R})(1+o(1)),\\
  |\lambda_i-1|&=C d e^{-\gamma T_i/2} a_i (1+o(1)),\\
  r_*&=\gamma(T_R-T_L)+o(1) .
 \end{aligned}                                                \tag{4}
\]
The constants \(A,C>0\) and phase offset \(\alpha\) are the
same on both sides. The \(j_i\) are locally fixed integers.
Here are details of the change of basis and the errors.

* In the original passage variables
  \(\Gamma=(q^2G_{xx}/G,q^3W)\) the central linearized vector
  in the new normalization is
  \[
      \Gamma(0)=d\,\operatorname{diag}(2/(3b),\sqrt2)e_\theta .
  \]
  Use this as the exact parametrization of the initial vector.
  Indeed [the coordinate linearization](FIXED_K_TAIL.md#one-long-side-or-two)
  with \(\delta\log G=-u/3\) and
  \(\delta(\log G)_s=-\sqrt2 u'/3\) gives this formula.
  More generally along the central reference it takes
  \((u,u')\) to \(\Gamma\) by a matrix of determinant
  \(2\sqrt2/3\) tending to a fixed invertible matrix on
  the outgoing half-line. Thus the central transfer in
  (10) of that proof can use \(D\) from §2, followed by the
  same fixed invertible end transfer on either side. In detail,
  \(e^{\gamma t/2}(u,u')\) is asymptotically a fixed linear
  map of \((\nu m,m')\) since \(e^{\gamma t/2}/\sqrt q\to\sqrt2\)
  and \(R\to1/2\). The resulting limiting change of basis
  conjugates the asymptotic generators and can be used for
  the matrix called \(S\) in that proof.
* The sum of the two central quadratic terms in the matching
  equation for the velocity of \(\log(G^3 L)\) is a positive
  constant times \(d^2 J\). In the original units the integrand
  is \(3(\delta(\log G)_s)^2/q\), yielding this assertion by
  the preceding substitution. The two end terms have the same
  positive coefficient by the identical limiting affine cap.
* At the [regular end surface](TAIL_ZERO.md#regular-end-surface-near-the-double-end)
  the transverse jet is \(G_{xx}(0)=2p_0(\lambda_i-1)\)
  in inward unit slope, with \(p_0\to1/4\). The section
  vector \(\Gamma\) vanishes at zero transverse jet and has
  a nonzero derivative in that jet. Undo the fixed end
  transfer of the first bullet. Its limiting derivative
  gives a fixed nonzero vector, independent of the side and
  sign. Comparing its direction with the rotated \(De_{\theta_i}\)
  gives the first row of (4) modulo \(\pi\). Comparing norms
  gives the third row with a common constant. This step uses
  a linear map **before** taking the norm.
* For clarity on derivative control, take any sequence of these
  matches with both lengths diverging. Put
  \(\epsilon=e^{-\gamma\min(T_L,T_R)/2}\) at its base points.
  The first two rows of the original matching expansion give
  \(d\asymp\epsilon\) by positivity of \(J\). In variables
  \(T_i=T_i^{\rm base}+v_i,\ d=\epsilon z\), the passage
  errors converge to zero in \(C^1\) on bounded neighborhoods
  with \(z\) bounded away from zero, using
  [the derivative estimates](FIXED_K_TAIL.md#derivative-control)
  applied on each side, dividing the summed velocity equation
  by \(\epsilon^2\). This remains true if the lengths differ
  without bound. On each signed end the norm-to-jet relation
  just used has a smooth positive factor after removing the
  radius. Hence the *relative* error in the third row has the
  same control. The change of central polar variables is a
  smooth fixed reparametrization away from zero normalized
  amplitude, and the estimates extend through zero angular
  constant by [the uniform calculation](TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation).

## 4. Derivative at the minimizing endpoint

The first two rows of (4), with the second divided as above,
have uniformly invertible derivative in \((v_L,v_R,z)\) at
these matches in the limit. The two phase equations give
diagonal entries \(\nu\) and the final diagonal entry is
\(2zJ(\theta)>0\), uniformly separated from zero. Thus
\(\theta\) is a regular local coordinate for the matched line,
with bounded derivatives in these scaled unknowns. We can
differentiate (4) along it. With primes now angular,
\[
           T_L'=\psi'(-\theta)/\nu+o(1),\qquad
           T_R'=-\psi'(\theta)/\nu+o(1).
\]
Put \(w_i=e^{-\gamma T_i}/(e^{-\gamma T_L}+e^{-\gamma T_R})\).
If the left endpoint attains \(f\), then
\(|\lambda_L-1|\ge(1-o(1))|\lambda_R-1|\), because
\(1-f_i=|\lambda_i-1|(1+o(1))\). Equations (2), (4) imply
\(w_L\ge14/29-o(1)\). Consequently
\[
 \begin{aligned}
  (\log|\lambda_L-1|)'
   &=(\log a_L)'-\tfrac12(\log J)'
        -\tfrac\gamma2[(1+w_L)T_L'+w_R T_R']+o(1)\\
   &\le \tfrac1{28}+\tfrac3{28}
       -\frac1{4b}\left[(1+14/29)14/15-15/29\right]+o(1)
       <-0.07+o(1).
 \end{aligned}
\]
By reflection, at a minimizing right endpoint the corresponding
derivative is positive with the same strict margin. This proves
the claimed regularity for every sufficiently high order by
contradiction along sequences. At a tie, \(f_L\) increases and
\(f_R\) decreases, giving a strict local maximum.

## 5. Balance and size

There is no local minimum of \(f\), since any minimizing endpoint
would give a local minimum of a regular coordinate. At the two
ends of the line \(f\to0\). Thus it has a unique maximum, attained
at a tie, and is strictly monotone on either side. Every tie is
a strict local maximum by §4, so this is the only tie. Reflection
preserves a signed line at odd order and interchanges its ends,
giving the symmetry assertion.

At a tie both lengths diverge as the order tends to infinity,
since the one-sided cases were excluded in §1. Then
\[
  \gamma(T_R-T_L)=2\log(a_R/a_L)+o(1).
\]
Subtract the two phase equations to get
\[
    \psi(\theta)-\psi(-\theta)
       +\frac{2\nu}{\gamma}
             [\log a(\theta)-\log a(-\theta)]
            =(j_R-j_L)\pi+o(1).
\]
The left side is strictly increasing with derivative greater
than \(3/2\) by (2). At \(\theta=j\pi/2\) it is \(j\pi\)
since \(a\) is \(\pi\)-periodic and
\(\psi(\theta+\pi)=\psi(\theta)+\pi\). Hence
\(\theta=(j_R-j_L)\pi/2+o(1)\), so \(a_R/a_L\to1\).
This gives \(r_*\to0\).

Finally (4) yields \(1-f\asymp e^{-\gamma\min(T_L,T_R)}\)
in the two-long-side case. The
[order and ratio formulas](FIXED_K_TAIL.md#5-the-two-sided-matching-equations)
give \(\gamma(T_L+T_R)=a_n+O(1)\) and
\(\gamma(T_R-T_L)=r_*+o(1)\). This proves the displayed size
law there. Together with §1 it gives uniform constants, since any
sequence violating uniform comparison admits a subsequence in
one of the three cases. The estimate at the maximum follows.

Run `python3 -B cc_balanced.py` with SymPy and assertions for
the central coordinate, oscillator, integral and rational margin
checks.
