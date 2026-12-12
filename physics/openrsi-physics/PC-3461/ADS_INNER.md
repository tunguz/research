# Uniform inner region for the stable-cap problem

In [canonical coordinates](ADS_CANONICAL.md) let \(u_i,e_i\) be the
two initial values at the regular axis and put
\(d_0=(11/64)^2\). The following test includes the limit
\(\gamma\downarrow0\) with no cutoff at positive frequency.

**Theorem.** Suppose a regular half-line tending to \(E_+\)
satisfies
\[
 0<\gamma\le d_0,\qquad
        -u_i\le10d_0^2,\qquad |e_i|\le\tfrac74d_0^{3/2}.
                                                               \tag{1}
\]
Then
\[
 -u_i<10\gamma^2,\qquad |e_i|<\tfrac74\gamma^{3/2}.
\]
The analytic stable test has nonzero gradient in the two initial
variables at fixed \(K\). This includes trajectories arbitrarily
close to the incoming affine double end. The theorem is local
in the **unscaled** initial values as specified by (1).

The proof uses the [finite interval certificate](verify_ads_inner.cpp).
Only a fixed short initial segment is integrated in the rapid time
variable. On the following segment we enclose six real slow
quantities and a single nonnegative bound. The two fast oscillator
coordinates may go through arbitrarily many periods. Section 6 gives
the build instructions and the arithmetic conventions.

## 1. A compact scaled domain

Use all the notation of sections 1–2 of
[the canonical test](ADS_CANONICAL.md), except that \(i\) here
means the actual axis. Choose
\[
  d=\max(\gamma,\sqrt{-u_i/10},(4|e_i|/7)^{2/3}),\qquad
  \lambda=\gamma^2/d^2,\quad \mu=u_i/d^2,\quad \nu=e_i/d^{3/2}.
\]
Thus \(0<d\le d_0,\ 0<\lambda\le1,\ -10\le\mu\le0,\
|\nu|\le7/4\), and one of the following holds.

* \(\lambda=1\). We test transversality or exclude the trajectory.
* \(\mu=-10\) or \(|\nu|=7/4\). We exclude the trajectory.

In both cases the bounds extend over the entire indicated
three-dimensional box, using \(\sqrt d\) as the first parameter.
Only strictly positive \(d,\lambda\) occur in the theorem.
Equation (1) of the canonical test still holds in \(t\) with this
scale \(d\), starting at \(t=0\). Define
\[
 \begin{gathered}
 z=d^2,\qquad M=-U,\qquad
 \eta=6m(1-m)/(2-m),\quad \Omega^2=6-8m,\qquad
 \mathcal P(X)=\lambda X+\eta X^2/4,\quad F=\mathcal P',\\
 X=U+\tfrac34 zE^2,\quad Y=p+\tfrac32 dEZ+\tfrac34 z R E^2,
 \quad S=R-1/t.
 \end{gathered}
\]
We have \(0\le M\le M_i,\ p\ge0\) on every stable trajectory.

Here are the derivative ranges used below. The check
[by rational intervals](verify_ads_canonical.py) covers
\(0\le\gamma^2\le0.001,\ -0.01\le u\le0.002,\ |e|\le0.055\).
Thus in particular the bounds hold for
\(-10\le U\le2,\ |zE|\le0.055\).
\[
 \begin{gathered}
 D(0,0)=D_E(0,0)=D_{UE}(0,0)=0,\quad D_U(0,0)=2\lambda,
 \quad D_{EE}(0,0)=6\Omega^2,\quad D_{UU}(0,0)=\eta,\\
 0.799\le\eta\le0.802,\quad 1.82<\Omega<1.826,\quad
 0.73\le D_{UU}\le0.87,\quad 17.3\le D_{EE}\le24,\\
 |D_{UUU}|\le0.47z,\qquad |D_{UUE}|\le1.1z,\qquad
 -1.4z\le D_{UEE}\le-0.2 z,\quad |D_{EEE}|\le68z .           \tag{2}
 \end{gathered}
\]
In particular these ranges can be checked directly by differentiating
the sum of four exponentials in the canonical test. In the check the
three physical intervals above have 4, 8 and 16 equal subdivisions
respectively. The degree-five exponential polynomial has error at most
\(2(0.21)^6/720\) for the arguments in use.

## 2. The regular axis

Use \(\sigma=t/d\) up to the fixed value \(B=3/2\). Put
\[
 V=\sqrt d E,\quad W=\sqrt d Z,\quad
 dR=1/\sigma+z\sigma r_*,\quad p=\sigma p_*,\quad W=\sigma w_*.
\]
For the four terms of the potential write \(v_j,c_j,f_j\) as in
the canonical test, and set
\[
 h=d^{3/2},\quad l_j=c_j\sqrt d\,U+f_j V,\quad
 A_j=(e^{h l_j}-1-hl_j)/h^2,\qquad
 \langle c,A\rangle=\sum_j v_j c_j A_j .
\]
Then \(\mathcal D=dD\) is the sum of \(2d\lambda U\) and
\(\sum v_j A_j\). In this formula \(D\) has arguments \(U,V/\sqrt d\).
In particular
\[
 D_U=2\lambda+\eta U+d\langle c,A\rangle,\qquad
 \partial_V\mathcal D=6\Omega^2 V+h\langle f,A\rangle .
\]
The regular axis solution has \(U(0)=\mu,\ V(0)=\nu,\
p_*(0)=\mathcal D(0)/2\). This follows by the energy equation
using \(dR\sim1/\sigma\).

Expand the even variables \(r_*,p_*,U,V,w_*,A_j\) in powers of
\(\xi=(\sigma/B)^2\), using brackets for coefficients. For \(n\ge1\),
\[
 \begin{aligned}
  2n[U]_n&=dB^2[p_*]_{n-1},&
  2n[V]_n&=B^2[w_*]_{n-1},\\
  2n[p_*]_n&=B^2[z r_*p_*-3w_*^2]_{n-1},&
  2n[A_j]_n&=B^2[(l_j+h A_j)(c_j h p_*+f_j w_*)]_{n-1}.
 \end{aligned}
\]
For \(n\ge0\), with a negative index meaning zero,
\[
 \begin{aligned}
 (2n+3)[r_*]_n
     &=[\lambda+\eta U/2+d\langle c,A\rangle/2]_n
                           -zB^2[r_*^2]_{n-1},\\
 (2n+2)[w_*]_n
     &=-[\Omega^2 V+h\langle f,A\rangle/6]_n
                           -zB^2[r_*w_*]_{n-1}.
 \end{aligned}
\]
These are the scaled equations by substitution. Analyticity at the
axis follows from the regular germ with \(x\) analytic in \(\sigma^2\)
and a nonzero leading coefficient. Indeed \(x_s=\sqrt Q\) with
a simple zero of \(Q\) and the additional time factor is analytic
and positive. At \(\sigma=B\) recompute \(p\) by the energy
\(2dR\,p=\mathcal D+3W^2\).

### Validation of the series

The function `axis` uses degree 16. It computes also the three first
derivatives in the box parameters. Use the submultiplicative norm
of the value plus \(1/64\) times the sum of the absolute first
derivatives. For exponential evaluation alone take the weight
\(1/8\) and require \(\|h l_j\|\le1/4\). For \(A_j\) compute
the exponential starting at degree 2 after removing the initial
terms. For \(\mathcal D\) use its exact linear and quadratic terms
\[
 d(2\lambda U+\eta U^2/2)+3\Omega^2 V^2
\]
and add the exponential remainders starting at degree 3.
Both evaluations use degree 16, factoring out the first included
term. Before restoring this factor the remaining error is bounded
by \(2^{-70}\) in the weighted norm since
\(2\cdot 6(1/4)^{14}/17!<2^{-70}\).

For each series use a candidate bound on the sum of the norms
of all omitted coefficients. In the recurrences with index \(n-1\)
the known linear contribution to this sum uses the last known
coefficient. For a bilinear term use the known pairs of indices
with sum at least 16, then bound all pairs involving an omitted
coefficient by the products of the corresponding sums. In doing
so use absolute values including for all constants. Use the first
omitted index in each denominator. The candidate has to dominate
the resulting upper bound in **every** component, using first the
recurrences for \(U,V,A\) and then those for \(r_*,w_*\) with their
same-index terms. This proves the bounds by induction on partial
tail sums, also for derivatives. The series converge absolutely up
to \(\sigma=B\), and the equations extend the regular solution there.

The midpoint computation and the mean value theorem sharpen the
value enclosures for \(U,V,W,r_*\). The whole germ satisfies
\(|e|=|h V|<0.055\) by either its absolute coefficient sum or
evaluation on eight intervals of \(\xi\) with the same tail bound.
Finally at the cut
\[
 X=U+\tfrac34 d V^2,\quad Y=p+\tfrac32 V(W+dR V/2),\quad
                         S=t r_* .
\]


## 3. Uniform bounds on stable trajectories

While \(|e|\le0.055\), (2) gives
\[
 D_U\le2\lambda,\qquad
 D\ge-2M+8.65 E^2,\qquad
 8.65 E^2+3 Z^2\le2 R p+2 M.                               \tag{3}
\]
For the first use
\(D_U(U,E)-D_U(U,0)\le z(1.1M|E|-0.1 E^2)\)
and \(D_U(U,0)\le2\lambda-0.73M\).
For the second use \(|D_E(U,0)|\le0.55 zM^2\), absorbing its
linear term by the \(0.365 M^2\) term of \(D_0(U)\).

Thus \(q''\le q\) with a simple initial zero, so
\(R\le\coth t\le1/t+t/3\). The first inequality follows by
differentiating \(q'\sinh t-q\cosh t\), and the second by
the same comparison with \(1/t+t/3\) in the Riccati equation.
Since \(p/q\) is nonincreasing, \(p/\sinh t\) is nonincreasing
also. Integration from zero gives
\[
                   p(t)\le M_i\coth(t/2).
\]
Starting at \(t=B d\), use these inequalities in (3). For
\(t\le1/4\) they give \(t^2 E^2\le4.9\), using
\(t\coth t\le1+t^2/3,\ t\coth(t/2)\le2+t^2/6\).
For \(t\ge1/4\) the same bounds on the two decreasing hyperbolic
cotangents evaluated at \(1/4\) give \(z E^2\le0.08\).
Consequently \(z E^2\le2.2\) throughout after the cut, and
\(|e|\le d\sqrt{2.2}<0.047\). This closes the bound by continuation.
In particular \(R\ge-1\) by \(q''\le q\) and positivity of \(q\)
in the future, and \(-10\le X\le2\). We also have
\(|D_U|\le2.05+M\), since
\(D_U\ge-0.87M-1.1 zM|E|-0.7 z E^2\).

### A radial bound for the full inner box

Suppose \(\lambda=1,\ t\ge1\). Put \(n=-X\), temporarily
using \(n\) as a continuous quantity. Then \(n\ge0\), and if
\(n\le6\),
\[
 n\sqrt{0.975-2n/15}\ \le Y\le\
 n\sqrt{1.025-2n/15}.                                     \tag{4}
\]
To prove this, first \(R\le1.32\) since \(\coth1<1.32\).
Equation (1) of the canonical test and (3) give
\(p'=D-Rp\ge-2M-1.32p\). If \(M(t)>0\) and \(p(t)\ge4M(t)\),
then on the next half-unit interval
\(p(t+s)\ge[4(1-1.32s)-2s]M(t)\), whose integral exceeds \(M(t)\).
The constant case is immediate, so \(p\le4M\). Thus
\[
 E^2\le1.46 M,\qquad n\le M\le1.002 n,\qquad
 |p-Y|\le0.013 p+0.010 M
\]
by (3) and \(2\sqrt{3\cdot8.65}|EZ|\le2.64p+2M\).

For the two functions \(f_\pm(n)=n\sqrt{1\pm0.025-2n/15}\),
we have \(|f_\pm'|\le1.1\) on \(0\le n\le6.1\).
At either boundary \(Y=f_\pm(n)\), \(p\le1.04 n\),
\(E^2\le0.55 n,\ |E|\le1.84\). The equations of section 4
below then give
\[
 |n'+Y|<0.001 n,\qquad |Y'+n-n^2/5|<0.011 n
\]
for \(n>0\). Indeed the error in \(\eta n^2/4\) relative to
\(n^2/5\) is at most \(0.0005 n^2\), and the remaining error
in \(Y'\) divided by \(z\) is bounded by
\[
 0.04 n^3 +0.14 M^2 |E|+2.9 |E|^3+0.75 R^2 E^2 .
\]
It follows that \((Y-f_\pm(n))'\) has the sign of \(\pm1\)
at this boundary since \(f_\pm f_\pm'=(1\pm0.025)n-n^2/5\).
At all sufficiently late times a nonconstant stable shot lies
strictly between these barriers by
[the slow bound (7)](ADS_CANONICAL.md#3-forward-bounds-and-weights)
and \(|Y-g(X)|\le5.91 z M\). When \(n\le6\), monotonicity of
\(M\) keeps \(n\) below \(6.1\) throughout the future. The
derivative signs therefore prove (4).

## 4. Differential enclosures

For this section \(d,\lambda\) are fixed. A variation \(\delta\)
will be either one of the two initial coordinate directions in
\(\mu,\nu\) at \(\lambda=1\), or zero in the two exclusion tests.
Put
\[
 A_*=\sqrt t\left(\Omega^2 (\delta E)^2+
                 (\delta Z+d R\delta E/2)^2\right)^{1/2}.
\]
Start this quantity by the germ in section 2. The shear uses \(R\)
on the reference trajectory. In particular the second component
inside the parentheses is not a derivative of \(Z+dRE/2\).
For \(a_*=d/t,\ r=tR\), use \(f,v\) as upper bounds on
\(\sqrt t\,|E|\) and \(\sqrt t\,|Z|\). They can be obtained
without integrating the angular state. Set
\[
 H=2rY-2t\mathcal P(X)+0.08zt|X|^3+t z^2 M^4 .
\]
Then
\[
 8.4t E^2+3t(Z+dRE/2)^2\le H,\qquad
 f^2=H/8.4,\quad v^2=H/3+a_*^2 r^2 f^2/4.                   \tag{5}
\]
Here and below the right sides used as bounds may themselves be
replaced by upper bounds. Indeed the exact identity
\[
 2RY=D+3(Z+dRE/2)^2+3zR^2 E^2/4
\]
and (2) give (5). Use
\(0.55 z M^2 |E|\le0.2 E^2+ z^2 M^4\) and
\(|D_0(X)-D_0(U)|\le 9\cdot0.75 z E^2\).
The formula for \(v\) follows by Cauchy–Schwarz. One pass uses
\(M\le M_i\), then one more uses
\(M\le\min(M_i,|X|+0.75 d a_* f^2)\).
A negative upper bound on \(H\) excludes a stable trajectory.

### Slow terms and their variations

Define \(H_0\) by
\[
 H_0=\frac{D-D_0-E D_E/2}{2z}
       +\frac38\left(D_U-\int_0^1D_0'(U+s(X-U))\,ds\right) E^2,
 \qquad D_0=D_0(U)
\]
in the first numerator. Directly from the corrected momentum
we have
\[
 \begin{aligned}
 X'&=Y-\tfrac34 z R E^2,\\
 Y'&=D_0(X)/2+z H_0-\tfrac34 z R^2 E^2,\\
 S'+2S/t&=D_U(U,E)/2-S^2.                                  \tag{6}
 \end{aligned}
\]
The following bounds follow by the same Taylor formulas as in
the canonical test, now using (2):
\[
 \begin{aligned}
 |H_0|&\le0.14 M^2 |E|+2.9 |E|^3,\\
 |(H_0)_U|&\le0.275 M |E|+0.14 E^2,\quad
 |(H_0)_E|\le0.14 M^2+8.8 E^2 .
 \end{aligned}
\]
For detail, half the difference in parentheses is bounded by
\(0.55z M|E|+0.52 z E^2<0.035 |E|\) when \(E\ne0\).
Its \(U,E\) derivatives have magnitude at most \(0.07\).
In the first term of \(H_0\), after the linear term
\(E D_{UE}(U,0)/(4z)\) of its \(U\) derivative, the remainder
costs at most \(0.075 E^2\) by subtracting \(-0.8z\) from
\(D_{UEE}\) in the integral remainder.

The program takes as main terms of (6) and their variations
\[
 \begin{array}{ccc}
 Y&\mathcal P(X)&F(X)-S^2\\
 \delta Y& F(X)\delta X&\eta\,\delta X/2-2S\delta S .
 \end{array}
\]
The same integrating factor \(t^2\) applies to \(S,\delta S\).
For clarity, the following list gives absolute bounds on the
remaining terms before replacing \(E,Z\) by their weighted
bounds. Denote
\(e_1=A_*/(\Omega\sqrt t)\ge|\delta E|,\quad
u_1=|\delta X|+1.5z|E|e_1\ge|\delta U|\).
\[
 \begin{aligned}
 E_X&=0.75 z|R| E^2,\\
 E_Y&=z(0.04|X|^3+0.14 M^2|E|+2.9|E|^3+0.75 R^2 E^2),\\
 E_S&=z(0.12 X^2+0.55 M|E|+0.7 E^2),\\
 E_{\delta X}&=0.75z(E^2|\delta S|+2|R E|e_1),\\
 E_{\delta Y}&= z\big[0.12 X^2|\delta X|+
 (0.275 M|E|+0.14 E^2)u_1+(0.14M^2+8.8 E^2)e_1\\
 &\hspace{35mm}{}+1.5 |R| E^2|\delta S|+1.5 R^2 |E| e_1\big],\\
 E_{\delta S}&=z\big[(0.24M+0.55|E|)u_1+
                  (0.55M+1.4|E|) e_1\big].
 \end{aligned}
\]
For \(S,\delta S\) use (2), \(X-U=0.75 z E^2\) and
\(|D_{UU}-\eta|\le z(0.47M+1.1|E|)\).
The extra positive terms in the program's bounds for \(E_Y\)
and \(E_{\delta Y}\) are harmless.

### Angular norm

In the varied angular equation use coordinates
\((\Omega\delta E,\delta Z+d R\delta E/2)\).
The rapid constant rotation contributes zero to the norm derivative,
the diagonal damping is \(R/2\), and the extra lower-left entry is
\[
 \frac{d}{\Omega}(R'/2+R^2/4)
      -\frac{D_{EE}-6\Omega^2}{6d\Omega}.
\]
Its contribution to the logarithmic derivative is at most
half its absolute value. Thus
\[
 \begin{aligned}
 A_*' &\le
 \left[-S/2+\frac{d(1.4M+68|E|)}{12\Omega}
          +\frac{d(2.05+M+R^2)}{8\Omega}\right] A_*\\
 &\qquad +v|\delta S|
       +\frac{d}{6}(1.1\sqrt t\, M+1.4 f)u_1 .               \tag{7}
 \end{aligned}
\]
This holds using upper right derivatives at zero.

### Integrable singular terms

After the indicated substitutions write \(zE^2\le d a_* f^2\),
\(z|E|^3\le\sqrt d\,a_*^{3/2}f^3\), and likewise for \(e_1\).
Apart from the handled integrating factors, only the \(R^2\)
terms remain singular. For each step \([t_0,t_1]\) use
\[
 \int_{t_0}^{t_1}\frac{d}{t^2}\,dt
   =\frac{d(t_1-t_0)}{t_0t_1}\le a_*(t_0),\qquad
 \int_{t_0}^{t_1}\frac{d^2}{t^3}\,dt
    =\tfrac12(a_*(t_0)+a_*(t_1))
                      \int_{t_0}^{t_1}\frac d{t^2}\,dt .
\]
The first integral bounds the term with \(R^2\) in (7) after
extracting \(r^2/(8\Omega)\). The second applies to \(Y,\delta Y\)
after extracting respectively \(0.75r^2 f^2\) and
\(1.5r^2 f A_*/\Omega\). For \(Y\) this term is nonpositive.
The common bound \(a_*(t_0)\le1/B\) applies even in parameter boxes
including \(d=0\) in their closure.


## 5. Verification of the steps

Use steps of length \(b=1/32\) from \(t=Bd\). At each cut intersect
with (3)–(5), the bounds \(M\le M_i,\ p\ge0\), and
\(-1-1/t\le S\le t/3\). The bound on \(Y-p\) in this
intersection uses
\[
 |Y-p|=\tfrac32 d|E(Z+dRE/2)|\le1.5 a_* f v .
\]
If the cut is in \(\lambda=1\) and (2) of the canonical test
holds, try its test (3), using
\(N\le A_*(1+|a_* r|/(2\Omega))/\sqrt t\).
Failure to verify an inequality gives no conclusion.

For the step itself `advance` first verifies an enclosure of all
seven quantities throughout the **entire** step by substitution
in the integral equations. For example the formula for \(S\)
at any \(t_0\le t\le t_1=t_0+b\) uses the factor
\((t_0/t)^2\) on the initial value, and integrates its right
hand side with the nonnegative weight \((s/t)^2\) of integral
at most \(b\). If the integral of the nonnegative upper bound
on the coefficient in (7) is at most \(k<1\), and the final
two terms of (7) are bounded by \(a\), use
\((A_*(t_0)+ba)/(1-k)\). Require strict containment for the
state and variation, with outward slack in this scalar bound.
This justifies the enclosure by a first-exit argument. When
an attempted enclosure containing the initial box violates
(5) at every point it already excludes the initial data.

At the endpoint the weight for \(S,\delta S\) integrates exactly to
\(b(1+j+j^2)/3,\ j=t_0/t_1\). For the four other signed quantities,
bound their mean values using the same right sides as above
with the factor \(b/2\) for bounded derivative terms, by integration
against \((t_1-s)/b\). For the singular terms use their whole
integral bounds. Inserting the means in the main terms requires only
two corrections. The mean of \(\mathcal P(X)\) differs from
\(\mathcal P(\overline X)\) by at most
\(0.5 b^2\sup|X'|^2\), by the quadratic formula. Likewise for
\(F(X)\delta X\) the correction from the covariance is bounded by
\(b^2\sup|X'|\sup|\delta X'|\). The enclosures in section 4
bound all the remaining integrals.

The covering routine either validates a whole initial box,
or bisects it and requires success on **both** halves. Acceptance
requires an exclusion or the tangent test for each terminal
box. The two exclusion problems use zero variation and have no
tangent acceptance. Thus the scale \(d\) must be \(\gamma\)
and both inequalities in the conclusion are strict. The
successful tangent test then proves the theorem.

## 6. Arithmetic and replay

The certificate uses standard C++20, binary64 round-to-nearest
arithmetic, correctly rounded square root, gradual underflow,
and the same strict flags and elementary interval arithmetic as
[the face certificate](TAIL_FACES.md#7-replay-and-rounding).
No transcendental library calls are used.

```sh
python3 -B verify_ads_canonical.py
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off \
    -fno-fast-math -frounding-math -pthread verify_ads_inner.cpp -o /tmp/ads-inner
/tmp/ads-inner 8
```

The Python checks use SymPy. The optional argument on the executable
selects the thread count. The 25 root boxes are independent and
the order of their evaluation does not affect the tests. The replay
here used about 50 CPU seconds, with 102530 accepted tangent boxes
and 13818 excluded boxes.

Here are details on the rounding margins in the source.

* `I` stores midpoint and absolute radius. Addition and multiplication
  add \(2^{-51}\) times the magnitude of the computed midpoint,
  plus \(2^{-900}\), for rounding there. For multiplication the
  radius before this allowance uses \(|a|s+r(|b|+s)\) for
  midpoints \(a,b\) and radii \(r,s\). For inversion require
  \(|a|-r>2^{-900}\) and use the absolute computed inverse of
  \(a\) times \(r/(|a|-r)+2^{-51}\). Endpoint and magnitude
  extraction and the radii have an additional outward allowance
  via `up` of \(2^{-47}\) in relative terms plus \(2^{-900}\).
  These cover the elementary formulas, each with fewer than 16
  dependent operations, including computation of the allowances.
  The lower bound on a square uses
  \(\max(0,|a|-r)^2(1-2^{-48})\) before the outward conversion
  to a midpoint interval. All bisections of the initial boxes
  are exact dyadic subdivisions.
* `wide` adds \(2^{-38}\) in relative terms plus \(2^{-900}\)
  for longer positive expressions. For example each tail sum
  before a comparison uses at most 17 coefficient indices, nine
  components and four exponential terms. In an expansion as
  nonnegative products the path to any term has fewer than
  512 operations counted with multiplicity. This follows directly
  from the two cumulative sums of at most 17 terms each, the
  bilinear formulas and the fixed number of tail substitutions
  in section 2. Each comparison is inflated anew. The same
  bound suffices for the much shorter positive formulas of sections
  4–5. Even 4096 factors of \(1+2^{-52}\) are covered by this
  allowance. The differences with possibly strong cancellation
  use midpoint intervals. In the scalar division by \(1-k\)
  we require \(k\le0.65\). The few decimal margins used directly
  for tests are strictly relaxed in the favorable direction for
  enclosure, for instance \(1.49\) against \(1.5\) for the last
  angular test, and factors \(0.99999,1.00001\) for (4).
  An empty interval or a strictly negative upper bound in (5)
  is an exclusion. Numerical exceptions and overlarge enclosures
  trigger subdivision, never an acceptance.
