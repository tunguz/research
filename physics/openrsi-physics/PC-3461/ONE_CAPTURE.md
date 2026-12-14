# Confinement of the upper order-one fibers

Use the parameters, basis, norms and maps of [the order-one disk](ONE_DISK.md).
In particular \(h=\langle G/m-1\rangle/b\) is the **unshifted**
mean in volume coordinates. For every regular order-one profile,
including affine resonances, we have
\[
 K\ge L_1=K_1(1-.002b^2),\qquad h\le.0196
 \quad\Longrightarrow\quad
 \text{the profile belongs to the attached disk}.
\]
The [mean-constrained comparison](ONE_COMPARISON.md) supplies
\(h<.0196\) on this entire superlevel. Thus the disk counts
exhaust the angular fibers there. See [the global result](ONE_GLOBAL.md).

The main step compares a true solution to a finite Taylor polynomial
**outside** the proven convergence ball. We control its residual
directly, so no assertion about the convergence radius there is needed.
An [additional variance bound](ONE_ATTACHMENT.md#4-a-stronger-variance-bound-for-upper-levels)
excludes competitors with \(\operatorname{sd}(G)\le .175bm\).
The global result uses the mean bound alone.

## 1. A real starting bound

Put \(r=.0004,\ \delta=.002b^2,\ k=\log(K/K_1),\ j=\zeta+k\).
Keep \(e=bE,\ f,\ u,\ v_0,\ \zeta,\ S_0,\ c_b\) from
[the mean estimates](ONE_DISK.md#4-capturing-competitors-and-the-shooting-peak).
The [shifted mean identities](FIVE_JACOBI.md#1-variables-and-preliminary-estimates)
give
\[
 3c_b b^2 h\ge k\ge-\delta/(1-\delta),\qquad
 \langle e^j\rangle=1-4mbh/\beta,\qquad
 \langle S_0\rangle=3c_b b^2 h-(1-e^{-k})\langle e^j\rangle .
\]
Consequently \(h>-r,\ \langle e^j\rangle<1.001\), and
\(1.001\delta/(1-\delta)<3c_b b^2 r\) gives
\[
 \langle S_0\rangle\le3c_b b^2(h+r).
\]
With \(H=.0196\), concavity and the previous \(L^2\) estimate on \(u\)
give \(\max u\le\sqrt{105c_b(H+r)}\,b=:M\). In particular
\(\exp(u)\le(1-M/8)^{-8}<3/2\).

We sharpen the pointwise estimate by keeping one more positive term.
Put \(Y=1+e,\ Z=e^u/Y^2,\ a=3/2,\ B_*=5/4\). Then
\[
 S_0=\frac{3e^2+(2Z+1)(1-Z)^2/Z^2}{Y}
 \ \ge\ \frac{3e^2}{B_*}.
\]
For \(Y\le B_*\) drop the second term. Otherwise
\(1/Z-1\ge(Y^2-a)/a>0\). Writing \(t=Y-B_*\),
\[
 B_*(Y^2-a)^2-3a^2(Y-1)^2(Y-B_*)=
 t^2(5t^2/4-t/2+1)+(115t^2/32-t/32+5/1024)>0
\]
by the negative discriminants. We conclude
\[
 |h|\le H,\qquad \|E\|\le\sqrt{B_* c_b(H+r)}<N_*:=.218 .
 \tag{1}
\]

## 2. Sharper columns of the volume operators

The following entries strengthen [the operator bounds](ONE_DISK.md#2-operator-bounds)
for inputs of unit norm. Here \(N\perp1,\ X\perp1,p_1,\ v\perp p\).

| Inputs | \(F\) | \(T\) | \(D\) |
|---|---:|---:|---:|
| \(N,p\) | 1.08 | 1 | .54 |
| \(X,p\) | .76 | .83 | .54 |
| \(p_1,v\) | .81 | .91 | .34 |
| \(p_4,v\) | .68 | .66 | .18 |
| \(p_1,p\) | .754 | .451 | 0 |
| \(p_4,p\) | .266 | .56 | .1308 |

The operator check integrates the same polynomial entries through
output 36. The coefficient of \(p_j,p_{k3}\) at output \(i\)
vanishes outside the triangle inequalities and when \(i+j+k\)
is odd, by the degree and parity tests in the disk proof. For
a finite matrix \(A_*\) use
\(\|A_*\|^{128}\le\operatorname{tr}((A_* A_*^\top)^{64})\).
At fixed \(k=4\) take \(j\) through 40. At fixed \(j=1,4\) take
\(k\ne4\) through \(36+j\). The \(D\) tests and fixed-vector
outputs use their finite squared sums directly.

For the remaining \(F,T\) output take \(d=37\cdot38-6,\ g=d-14\).
The tail bound, added in quadrature, is
\[
 \frac{\gamma}{g}\big(d a+4q\sqrt{d/3}+b c S\big),
 \qquad (\gamma,c)=(1,14)\text{ or }(\sqrt{5040}/k_{37,3},d).
\]
Here \(a,S\) bound \(\|\nu w\|_3,\|Ew\|_3\), respectively.
All multiplier ratios decrease from 37 onward. For fixed \(k=4\)
the input indices start at 33 in the tail. Take \(S=\sqrt{9/2}\)
and \(a=2qS/k_{33,2}\) by orthogonality. For fixed \(j\) take
\(S=\sqrt{2j+1}\), and \(a=q/\sqrt3\) at 1,
\(a=2qS/(\sqrt2\,k_{4,2})\) at 4 by the associated Legendre bound.

## 3. Finite jets and their residuals

First \(3.05N_*+2.21H<1\), so the regular mode has nonzero fourth
coefficient as in the disk proof. Normalize \(w=p+v\). From (1)
and the sharpened \(N,p\) column,
\[
 \|v\|_3\le V_*=\frac{1.08N_*}{1-3.05N_*-2.21H}<.81,\qquad
 |bR_4|\le U=.408N_*\sqrt{1+V_*^2}<1 .
\]
Using \(E_4=z(1+bR_4)\) and \(E_1=s\), the parameters satisfy
\[
 \rho=\sqrt{s^2+z^2}\le N_*/(1-U)<L=.25 .
\]

Let bars denote the Taylor polynomials through total degree \(d=34\)
of the germ at the origin. Compute the polynomials \(\bar E,\bar w\)
by [the exact recursion](ONE_DISK.md#5-exact-taylor-calculation-and-separation),
retaining each power of the tilt separately. Write \(y_{ji}\) for
the sum of weight-\(j\) norms of all coefficients at homogeneous
degree \(i\) of \(\bar E^{(j)}\), \(0\le j\le3\). Similarly let
\(v_i\) be the sum of weight-3 norms for \(\bar w\) with \(v_0=1\).
Each coefficient of \(t^k\lambda^i\) before normalization acquires
the factor \(3^{i-k/2}\) in \((s,z)\), and the coefficients for
\(\widehat w\) also acquire \(315/\sqrt{5040}\). Use \(w_i^*\)
for the corresponding bounds in \(\|A^{3/2}\bar w\|_\infty\).
For a coefficient polynomial of degree \(p_*\) the sup bound follows
by multiplying its weight-3 norm by \(p_*+4\) and applying
Cauchy–Schwarz to its basis expansion. Use \(w_0^*=\sqrt{9/2}\).
With \(n_i=y_{0i}\), the verifier checks
\[
 \sum_{i=2}^d v_iL^i<.067,\qquad \sum_{i=0}^d w_i^* L^i<4.5 .
\]

For lists \(a,c\) let
\(\mathcal R(a,c)=\sum_{i+j>d}a_i c_j L^{i+j}\), and write \(Za\)
for a shift by one position, inserting zero at the front.
The fixed point equations for \((\bar v,\bar X,\bar h)\) hold
through degree \(d\) by construction. Beyond this degree their
three residual norms are bounded respectively by
\[
 3.8\mathcal R(n,v),\quad
 4.7\mathcal R(Zn,v),\quad
 1.4\mathcal R(n,v),
\]
all below \(10^{-20}\). The first two constants use
\(\sqrt{3.05^2+2.21^2}<3.8,\ \sqrt{4^2+2.3^2}<4.7\)
by splitting off the mean. The third equation uses centered input.
The residual in
\(\bar E'''=\sqrt{5040}\,z(1+b\bar E)\bar w\) has weight-3
norm at most
\[
 71\big(L^{d+1}v_d+b\mathcal R(Zn,w^*)\big)<2\cdot10^{-18}.
\]

## 4. Comparing to any real solution

On a box \(s_0\le|s|\le s_1,\ z_0\le|z|\le z_1\) set
\(a=s_1,\ c=z_1,\ D_*=N_*^2-s_0^2-(1-U)^2 z_0^2\).
Discard the box if \(D_*<0\). Otherwise start with
\(B=\sqrt{D_*+U^2 c^2},\ V=V_*\) bounding \(\|X\|,\|v\|_3\).
Indeed \(D_*\) bounds the sum of squares of the complementary
coefficients of \(E\) outside indices \(0,1,4\); also
\(|X_4|=|E_4-z|\le Uc\). Apply the following updates 30 times.
\[
 \begin{aligned}
 A_F&=\min(3.05N_*,.81a+.68c+3.05B)+2.21H,\\
 A_T&=\min(4N_*,.91a+.66c+4B)+2.3H,\\
 A_D&=\min(1.4N_*,.34a+.18c+1.4B),\\
 V&\gets\min(V,\sqrt{(.754a)^2+(.266c)^2}+.76B+A_F V),\\
 B&\gets\min(B,c[\sqrt{(.451a)^2+(.56c)^2}+.83B+.193H+A_T V]).
 \end{aligned}
\]
These are consequences of the volume equations on the true solution
and §2. Parity gives orthogonal outputs at \(p_1,p_4\) with second
input \(p\). The three \(A\)'s bound the maps on the varying
second input with the first input held at \(E\) or \(N\).
For \(a=c=.075,\ s_0=z_0=0\) this proves \(V<.195,\ B<.022\),
so all solutions with \(\rho\le.075\) satisfy the disk chart bounds.

To handle larger radii set
\(v_J=\sqrt{(.754a)^2+(.266c)^2}+.067\), an upper bound for
\(\|\bar v\|_3\) by §3. Define
\(\Delta=(\|v-\bar v\|_3,\|X-\bar X\|,|h-\bar h|)^\top\).
By subtracting the polynomial equations with residuals from the
true ones and applying bilinearity,
\[
 \Delta\le M_*\Delta+10^{-20}\mathbf1,\qquad
 M_*=\begin{pmatrix}
 A_F&.76+3.05v_J&2.21v_J\\
 c A_T&c(.83+4v_J)&c(.193+2.3v_J)\\
 A_D&.54+1.4v_J&0
 \end{pmatrix}.
\]
For example the difference in \(F\) is
\(F(E,v-\bar v)+F(X-\bar X,p+\bar v)+F(h-\bar h,\bar v)\).

The verifier starts from \([0,N_*]\times[0,L]\) for
\((|s|,|z|)\) and bisects the longer edge as needed. On each
non-discarded terminal box it finds a vector
\(\mathbf1\le y\le200\mathbf1\) with \(M_*y+\mathbf1\le y\).
Indeed from \(y=\mathbf1\) it checks the inequality or tries
\(y\gets M_*y+2\mathbf1\), rounding products summed in each row
up to \(10^{-12}\) precision. The search terminates with 65 leaves.
Hence by the weighted maximum norm,
\(\Delta\le10^{-20}y\le2\cdot10^{-18}\mathbf1\).

On the true solution \(\|E\|_\infty<8\) by the derivative estimate in
[the chart](ONE_DISK.md#3-the-complex-chart-and-its-majorants)
using \(H,N_*,L,V_*\) here. Thus \(\|E-\bar E\|\le4\cdot10^{-18}\)
and
\[
 \|E'''-\bar E'''\|_3\le
 71 L\big[(1+8b)2\cdot10^{-18}+4.5 b\cdot4\cdot10^{-18}\big]
 +2\cdot10^{-18}<2\cdot10^{-16}.
\]
The first two derivatives of the difference obey the same final
bound at their respective weights by the Legendre inequalities
in that chart proof.

## 5. A polynomial test for the angular level

Let \(\bar K\) be the total degree 34 Taylor polynomial of \(K\),
computed by the axis formula and tilt interpolation as in the disk
proof. Define
\[
 Y=GQ'G'+GQG''-Q(G')^2+2G^2(1-G),\quad
 Y'=GQ''G'+2GQ'G''+GQG'''-QG'G''+2GG'(2-3G).
\]
Thus \(Y=GP\). Clearing denominators in the conservation law gives
the polynomial
\[
 \begin{split}
 \mathcal P(G,Q,C)={}&GQ'(G'Y^2+GYY')
 -Q((G')^2Y^2-GG'YY'+G^2(Y')^2)\\
 &+G^2(4-6G)Y^2-Y^3-G^3C .
 \end{split}
\]
In particular
\(\mathcal P(G,Q,\bar K)=G^3(K-\bar K)\), while
\(\mathcal P(\bar G,\bar Q,\bar K)\) has no terms of degree
through 34. Here \(\bar G=m(1+b\bar E)\) and \(\bar Q\) uses
the Dirichlet solution for \(\bar E\).

The following estimates use a single common point \(|x|\le1/2\).
At each of \(t=L,.8\), let \(a_j=\sum_i y_{ji} t^i\).
The pointwise sum of absolute parameter coefficients of
\(\bar E^{(j)}\), weighted by \(t^i\) for each degree \(i\),
has weight-\(j\) norm at most \(a_j\). At the chosen point
bound each sum by \(6a_j/(.75)^{j/2}\). Use the same pointwise
factor on the four derivative bounds for \(E-\bar E\) including
degree zero, and bound \(|E|\) by \(6N_*\). These thirteen
constraints hold simultaneously somewhere since the exceptional
measure in \(dx/2\) is at most \(13/36<1/2\).
In particular \(G>.2\) there.

At either \(t\) coefficient sums of \(\bar G,\bar G',\bar G'',\bar G'''\)
are thus bounded by
\(m(1+6b a_0),\ 6mb a_j/(.75)^{j/2}\) for \(j=1,2,3\).
For \(\bar Q,\bar Q',\bar Q''\) use
\(b(1+q\sqrt{4/3}\,a_0),\ b(1+4q a_0),\ 2b(1+6q a_0)\)
by the Dirichlet kernel. The coefficient sum for \(\bar K\) at
.8 is below 1 by direct calculation. Call the triangle bound
obtained from these substitutions in \(\mathcal P\) and its two
auxiliary polynomials \(P_t\).

The cleared polynomial on barred inputs is at most
\(P_{.8}(L/.8)^{35}\) at the actual parameters by its order
of vanishing. Moving the seven fields and derivatives from
barred to true inputs changes each by less than \(10^{-15}\)
by §4 and the kernel bounds. Each of their upper estimates at
\(L\) exceeds .1. Thus the polynomial changes by at most
\(((1+10^{-14})^9-1)P_L\le10^{-13}P_L\), by expansion and its
total degree at most 9. The verifier checks
\[
 P_{.8}(L/.8)^{35}+10^{-13}P_L<.001(.2)^3 K_1 b^2 .
\]
It follows that \(|K-\bar K|<.001 K_1 b^2\).

Finally let \(a_i^*\) be the sums of absolute coefficients at
degree \(i\) for \(\bar\Phi=(\bar K/K_1-1)/b^2\). The same
quadratic completion as in the disk proof gives
\[
 \bar\Phi\le\frac{.746^2}{4(12.8)}-3.84\rho^2+
        \sum_{i=3}^{34}a_i^* \rho^i<-.003
 \qquad(.075\le\rho\le L).
\]
The last check uses convexity in \(\rho^2\) and both endpoints.
This contradicts \(K\ge L_1\), so \(\rho<.075\).
Now §4 puts the solution inside the complex chart. The annulus
exclusion of [the disk proof](ONE_DISK.md#5-exact-taylor-calculation-and-separation)
forces \(\rho<.06\) and proves the assertion.

## Replay

Use python-flint with assertions enabled. Run both checks to cover
the original disk and the strengthened confinement.

~~~sh
python3 -B one_disk.py
python3 -B one_capture.py
~~~

The [additional verifier](one_capture.py) uses exact rational
arithmetic with upward square-root bounds and Arb enclosures
for finite operator matrices. Its [recorded output](one_capture_replay.txt)
is complemented by [a Lean proof of the residual comparison](LEAN_PROJECTION.md#7-order-one-and-two-rational-certificates).
The operator and Taylor inputs, annulus exclusion and analytic
argument remain external.
