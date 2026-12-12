# Sharp global angular bound at order zero

Use ordered axes, \(\Lambda=-1,\ c=1\), and the volume interval
\([-1,1]\). An order-zero profile is a regular non-affine solution
with \(G'''\) nowhere zero in the interior, or an order-zero affine
resonance, as in [the compactness theorem](COMPACTNESS.md).

**Theorem.** The exact supremum at this order is
\[
 \boxed{M_0=K_0=\frac{3267}{117649}.}
\]
Only the homogeneous order-zero resonance attains it on the space
including resonances. Every non-affine profile of order zero satisfies
\(K<K_0\). For some \(\delta>0\) the **entire** order-zero space over
\(K\ge K_0-\delta\) is one closed disk, with no critical points of
\(K\) except its center. At every level \(K_0-\delta\le K<K_0\)
the fiber is one circle. Two affine points cut it into two open
non-affine arcs, interchanged by reflection. We give the signed
counts at prescribed slope ratio on this strip in §5.

The proof of the sharp bound is a spectral argument with a
computer-assisted pointwise inequality. It applies even without a
mode assumption in the following form. For every regular solution with
\(K\ge K_0\) other than the specified homogeneous solution, the test
function \((1-x^2)^2\) gives a strictly negative value for the form in
(3) below. The [exact identity checks](verify_order_zero_identities.py)
and [interval proof](verify_order_zero.cpp) can be replayed as in §4.
The local analysis used for the disk and counts is independent of
the interval proof.

## 1. Normalization and a global bound on Q

Use the [scalar system](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
\[
 Q''=6G-2,\qquad (Q(\log G)')'=2G-2+L,\qquad
 (Q(\log P)')'=2G-L+J,\qquad L=P/G,\quad J=K/(GP^2).
\]
Here \(0<G<1,\ P>0\) on the closed interval and \(Q>0\) in the
interior with simple zeros at both ends. The homogeneous seed has
\[
 m=3/14,\qquad b=1-3m=5/14,\qquad d=1-x^2,\qquad
 G_0=m,\quad Q_0=bd,\quad L_0=11/7,\quad J_0=8/7,\quad P_0=mL_0,
 \quad K_0=m^3L_0^2 J_0.
\]

Assume \(K\ge K_0\). Write bars for uniform means in \(x\).
The mean bound \(K\le8\bar G^3(1-\bar G)^2(1-2\bar G)\) and strict
increase of the right side up to \(1/3\) give \(\bar G\ge m\).
Consequently \(\bar L=2(1-\bar G)\le L_0\),
\(\bar J=2(1-2\bar G)\le J_0\). Since \(G^{-1}=(L^2J/K)^{1/3}\),
Hölder gives \(\overline{G^{-1}}\le1/m\).
Let
\[
 D_x(t)=\tfrac12(1+\min(x,t))(1-\max(x,t)).
\]
This is the Dirichlet Green kernel for the negative second derivative.
We have \(\int_{-1}^1\sqrt{D_x(t)}\,dt=\frac43\sqrt{d/2}\).
Hence by Cauchy–Schwarz
\[
 Q(x)=d-6\int_{-1}^1 D_x(t)G(t)\,dt
 \le d-6\,\frac{8d/9}{2/m}=\frac37 d .
\]
In particular the following logarithms are smooth up to the endpoints,
using the smooth quotient for \(r\) there.
\[
 r=\frac{Q}{bd},\quad h=\log r,\quad u=\log(G/m),\quad
 v=\log(P/P_0),\qquad
 h\le\log(6/5),\quad u<\log(14/3).
\]
Define
\[
 y=d(r-1),\qquad z=y',\qquad z'=k(e^u-1),
 \qquad k=6m/b=18/5 . \tag{1}
\]

## 2. The zero-free mode test and its adjoint

An order-zero profile has a smooth solution \(w\) of
\((Q^4 w')'=(6-28G)Q^3 w\) which is positive in the interior
and nonzero at the ends, by [endpoint uniqueness](COMPACTNESS.md).
For \(Y=Q^2w\) the equation becomes
\[
 Y''+\mathcal V Y=0,\qquad
 \mathcal V=\frac{16G-2}{Q}-2\left(\frac{Q'}Q\right)^2
 =\frac{10}{3Q}+\frac83\left(\frac{Q'}Q\right)'
                  +\frac23\left(\frac{Q'}Q\right)^2 . \tag{2}
\]
With \(f=d^2\), completing the square gives
\[
 \mathcal E=b\int_{-1}^1(f'^2-\mathcal V f^2)\,dx
 =b\int_{-1}^1(f'-Y'f/Y)^2\,dx\ \ge0 . \tag{3}
\]
Indeed \(f^2Y'/Y\) vanishes at the ends. At the seed \(f\) solves
(2) and \(\mathcal E=0\). We show directly that \(\mathcal E\ge0\)
and \(K\ge K_0\) imply the seed, without using \(w\) again.

Subtract the seed form, use \(Q'/Q=d'/d+h'\), and integrate the
\(h''\) term by parts. All integrals below are over \([-1,1]\).
This gives
\[
 \mathcal E=\frac{10}3\int d^3
       \left(1-e^{-h}+d'h'-\frac{d}{14}h'^2\right)dx .
\]
Define continuous functions, using removable values at zero, by
\[
 D(a)=e^a-1-a,\qquad
 \mu(a)=\frac{e^a-1}{a},\qquad \nu(a)=\frac{D(a)}{a^2},
 \qquad \lambda(h)=\frac{D(h)}{(e^h-1)^2}=\frac{\nu(h)}{\mu(h)^2}.
\]
The part linear in \(r-1\) is
\[
 \frac{10}3\int d^3(r-1+d'r')\,dx
 =-\frac53\int d^3 y''\,dx=-6\int d^3(e^u-1)\,dx .
\]
For the rest use \(1-e^{-h}-(r-1)=-(r-1)^2/r\),
\(h'-r'=-D(h)'\) and \(r d^2 h'=d z+2xy\).
One more integration by parts gives
\[
 \mathcal E=-\int\left(6d^3(e^u-1)+S\right)dx,\qquad
 S=\frac{10}3\left(\frac d r +(2d-12x^2)\lambda(h)\right)y^2
          +\frac5{21r^2}(d z+2xy)^2 . \tag{4}
\]

Take the two even polynomials
\[
 A=-\frac{21}{625}(13x^6-70x^4+165x^2+60),\qquad
 B=\frac{77}{1250}(x^6-15x^4-45x^2-5).
\]
They solve the adjoint identities
\[
 (bd A')'=\frac{-8A+6B}7-6d^3,\qquad
 (bd B')'=\frac{11A-27B}7.
\]
Add to \(\mathcal E\) the zero integral
\[
 \int\left[A(2G-2+L)+B(2G-L+J)-(Q A')'u-(Q B')'v\right]dx .
\]
It vanishes by the scalar equations and \(Q(\pm1)=0\). As \(B<0\),
replacing \(J\) by its lower bound \(J_0 e^{-u-2v}\) gives an upper
bound. Substitute \(L=L_0 e^{v-u}\), \(Q=b(d+y)\). The adjoint
identities cancel every first-order term, giving
\[
 \begin{split}
 -\mathcal E &\ge \int T\,dx,\\
 T&=S+gD(u)+lD(v-u)+jD(-u-2v)
       +b(A''y+A'z)u+b(B''y+B'z)v,\\
 g&=6d^3-\frac37(A+B),\qquad
 l=-\frac{11}7(A-B),\qquad j=-\frac87B . \tag{5}
 \end{split}
\]

## 3. Pointwise certificate

We subtract a total derivative to make the integrand nonnegative.
Use the following polynomials. Only these exact coefficients and
the checks below are needed to reproduce the proof.
\[
 \begin{split}
 10^6 p={}&4844867x-4498676x^3-20310272x^5
            +50906368x^7-66522624x^9,\\
 10^6 q={}&-799471-7345644x^2+22778768x^4
            -40116160x^6+25595776x^8,\\
 10^6 t={}&568876x-4457980x^3+8246928x^5
            -4830912x^7+473088x^9 .
 \end{split}
\]
Put \(R=T-(p y^2+q y z+t z^2)'\). Since \(y=t=0\) at both
ends, \(\int R=\int T\). For the pointwise calculation use (1) to
expand the derivative. Define
\[
 \begin{aligned}
 M&=-q-t',\qquad
 C=-p'+\frac{10}3\left(d/r+(2d-12x^2)\lambda(h)\right),\\
 a_y&=-p-q'/2,\quad a_u=bA'/2-kt\mu(u),\quad a_v=bB'/2,\\
 c_u&=(bA''-kq\mu(u))/2,\quad c_v=bB''/2,\qquad
 N=a_y y+a_u u+a_v v,\\
 E&=g\nu(u)u^2+l\nu(v-u)(v-u)^2+j\nu(-u-2v)(u+2v)^2 .
 \end{aligned}
\]
Then
\[
 R=Mz^2+2Nz+\frac5{21r^2}(d z+2xy)^2
       +Cy^2+2y(c_u u+c_v v)+E . \tag{6}
\]
We prove \(R>0\) unless \(y=u=v=z=0\), using only the pointwise
bounds on \(h,u\), \(y=d(e^h-1)\) and \(|x|\le1\), with arbitrary
real \(v,z\). Reflection \((x,z)\mapsto(-x,-z)\) preserves (6), so
it suffices to check \(0\le x\le1\).

The [finite interval check](verify_order_zero.cpp) verifies
\(M>1/64,\ g>0,\ l,j>1/4\). For \(M>0\), minimizing (6) over
all \(z\) gives
\[
 Cy^2+2y(c_u u+c_v v)+E-\frac{N^2}M+
    \frac5{21r^2+5d^2/M}\left(2xy-\frac{dN}{M}\right)^2 . \tag{7}
\]
When \(y=u=v=0\) the strict claim for \(z\ne0\) is immediate
from (6). We explain the reduction to finite boxes for all other
points, followed by the rigorous verification of (7).

### Lower tail in h

If \(s=-h\ge12\), then \(r=e^{-s}\), \(e^{12}>160000\), and
\(\lambda(h)=(s-1+r)/(1-r)^2\le s\), since
\((2s+1)e^{-s}\le1\). We have
\[
 S\ge 500y^2-\frac{z^2}{100}. \tag{8}
\]
Indeed if \(d\ge32sr\), the first term of \(S\) alone is at least
\((10/3)(32-12)s\,y^2\). Otherwise \(d\le32sr<1/2\), so
\[
 (2xy+d z)^2\ge 2x^2y^2-d^2z^2\ge y^2-d^2z^2 .
\]
Lower the coefficient of this square to
\(\eta=1/(100(32sr)^2)\). Since \(\eta d^2\le1/100\) and the
first term of \(S\) is at least \(-40s\,y^2\), (8) follows from
\(\eta>500+40s\). The last inequality holds at \(12\) by the
exponential bound, and \(\eta/s\) is increasing thereafter.
For this entire tail use (7) with \(C=-p'+500,\ M\) replaced
by \(M-1/100\), and the final square removed. It suffices to
take \(y\in-d[1023/1024,1]\).

### Tails in u and v

The functions \(\mu,\nu\) are positive and increasing by integrating
\(e^{ta}\) and \((1-t)e^{ta}\), respectively, over \(t\in[0,1]\).
In particular \(0<\mu(u)<3\).
If \(u\le-14\) or \(|v|\ge16\), then
\[
 w=\max(v-u,-u-2v)\ge |v|-u\ge14,\qquad u^2+v^2\le2w^2 .
\]
For \(u\le0\) this follows directly, and for \(0<u<2\)
use \(4+|v|^2\le2(|v|-2)^2\) at \(|v|\ge16\).
As \(\nu(14)>4000\), at least one of the last two terms in \(E\)
gives \(E\ge\nu(14)w^2/4>500(u^2+v^2)\).
Thus for these tails replace \(E\) by \(500(u^2+v^2)\) and check
positive definiteness in \((y,u,v)\) for all \(x,h\). It suffices
to do this for \(\mu(u)=0,3\), because **before** minimizing over
\(z\) the expression is affine in this coefficient.

## 4. Finite verification

The remaining box is
\[
 0\le x\le1,\quad -12\le h\le47/256,\quad
 -14\le u\le395/256,\quad -16\le v\le16 .
\]
Use also the lower-tail case of (8) in place of the \(h\)-interval
and the quadratic test for the \(u,v\) tails in place of the last
two intervals, in all combinations. The program checks the upper
logarithmic bounds and the scalar exponential estimates above.
It uses the following enclosures.

* For a given subbox, use lower bounds on each \(\nu\) factor in
  (7), and check both endpoints of an enclosure of \(\mu(u)\)
  as above. The coefficient of the last square in (7) can also be
  lowered. The function \(\lambda\) is decreasing, since
  \(\lambda(h)=\int_0^1 t/(1+(e^h-1)t)\,dt\). Use the two endpoints
  of the \(h\)-interval to bound \(\lambda\) and \(r\).
* The resulting quadratic form is evaluated as a symmetric matrix,
  allowing interval entries. The program first tries positive
  definiteness by the Schur complement of its \(yy\) entry, checking
  both diagonal entries of the complement and its determinant.
  Lowering the original diagonal entries is valid. For the bounded
  \(u,v\) cases it can also prove strict positivity on the current
  box for \((y,u,v)\) by completing the square in \(y\), by direct
  interval evaluation, or by exact quadratic expansion about the
  midpoint. For the last test, if the sign of an off-diagonal
  monomial is known, its coefficient may first be set to the worst
  endpoint. Unresolved boxes are split, always checking both closed
  children. No tests use sampled signs.
* The arithmetic uses IEEE binary64 round-to-nearest with strict
  evaluation and assertions enabled. Each basic endpoint result
  \(a\) is widened outwards by \(2^{-48}|a|+2^{-900}\), with
  ordinary rounding of the widening itself. This is ample for the
  relative error of at most \(2^{-53}\) for normal results, including
  rounding of the additions. The additive term also covers
  subnormal results. The lower and upper bounds of a product use
  the extremes of the four endpoint products. Integer polynomial
  coefficients and their derivatives are exactly representable.
  The polynomial evaluation translates the polynomial to the
  midpoint of the current interval by synthetic division and uses
  Horner evaluation, all with interval bounds.
* To enclose \(e^a,\mu(a),\nu(a)\), first set \(w=a/1024\).
  All calls check \(|a|\le90\). Sum
  \(\sum_{i=0}^{10} w^i/(i+2)!\) for \(\nu(w)\). The omitted
  absolute tail is at most
  \((90/1024)^{11}/(13!(1-90/(14\cdot1024)))<2^{-66}\).
  Recover \(\mu(w)=1+w\nu(w)\), \(e^w=1+w\mu(w)\), then double ten
  times with squaring for the exponential and the exact identities
  \(\mu(2w)=\mu(w)(e^w+1)/2\),
  \(\nu(2w)=\nu(w)/2+\mu(w)^2/4\).

Replay with SymPy and a C++17 compiler using strict floating point.

~~~sh
python3 -B verify_order_zero_identities.py
c++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off verify_order_zero.cpp -o /tmp/zero
/tmp/zero
~~~

The interval run succeeds in 2,812,444 box visits. Thus (6) has the
required pointwise sign. From (3) and (5),
\(0\ge-\mathcal E\ge\int R\,dx\ge0\). Continuity and strictness
give \(y=u=v=0\) throughout. The scalar equations then force
\(K=K_0\). The local non-affine branch approaches this value, proving
the asserted supremum.

## 5. The full upper disk and exact slope counts

By [compactness at fixed order](COMPACTNESS.md), every neighborhood
of the unique maximizing seed contains the entire solution set of
this order for \(K\) sufficiently close to \(K_0\) from below.
Otherwise an escaping sequence converges along a subsequence to a
different maximizer. Now use the [local sheet and its negative
definite Hessian](BRANCH_TOPOLOGY.md#the-local-maximum-at-order-zero).
The Morse lemma and the description of the two affine points there
prove the disk and circle assertions. In particular there is no
other component on this strip.

Write \(\rho=\log(-Q'(1)/Q'(-1))\), \(\epsilon=(G'''/G)(-1)\).
For \(K_0-\delta\le K<K_0\), decreasing \(\delta\) if necessary,
let \(\rho_a(K)>0\) be the positive affine ratio on the circle.
There is a unique positive maximum ratio \(\rho_{\max}(K)>\rho_a(K)\).
For \(\rho\ge0\) the counts of **non-affine** profiles are

| Prescribed ratio | \(\epsilon<0\) | \(\epsilon>0\) |
|---|---:|---:|
| \(0\le\rho<\rho_a\) | 1 | 1 |
| \(\rho=\rho_a\) | 1 | 0 |
| \(\rho_a<\rho<\rho_{\max}\) | 2 | 0 |
| \(\rho=\rho_{\max}\) | 1 | 0 |
| \(\rho>\rho_{\max}\) | 0 | 0 |

At negative ratios reflect and interchange the two signs.
At \(|\rho|=\rho_a\) one resonance is also present.

Indeed the first-order formula for \(Q\) in the same local
calculation gives
\(G'(0)=-(5/28)\rho-(3/140)\epsilon+O((|\rho|+|\epsilon|)^2)\).
These are valid local coordinates. Equation (11) there becomes
\[
 K_0-K=\frac{3}{48941984}\left(
 355875\rho^2+15210\rho\epsilon+\frac{24608}{5}\epsilon^2
 \right)+O((|\rho|+|\epsilon|)^3).
\]
On a sufficiently small convex neighborhood \(K_0-K\) has positive
definite Hessian. At fixed small positive \(\rho\) its minimum
in \(\epsilon\) is attained strictly on the negative side, by the
mixed coefficient and the implicit function theorem. This minimum
increases strictly in \(\rho>0\) by the positive Schur complement.
Its level determines \(\rho_{\max}\), while the level at
\(\epsilon=0\) determines \(\rho_a\). Strict convexity of each
slice gives the counts, with the reflection symmetry supplying the
negative side. The strip width here is existential. The argument
does not count possible additional components farther below the
order-zero maximum.
