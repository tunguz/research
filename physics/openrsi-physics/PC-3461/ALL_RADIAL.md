# A bound on the length response at every angular constant

Take any regular-ended wing of the [maximum test](ADS_MAXIMUM.md)
for \(0<K<32/729\). Use its volume coordinate starting at the maximum
and pointing to the regular cap, with
\[
 Q(0)=1,\quad Q'(0)=r,\quad U'(0)=0,\quad
 Q(T)=0,\quad Q'(T)=-\kappa<0.
\]
Vary \(r\) at fixed \(K\), field values and field derivatives at zero,
allowing the cap to become singular. Put \(A(x)=\partial_r Q(x)\) at
fixed \(x\). Then
\[
\begin{array}{c|c|c}
\text{hypothesis} & \text{for }0<x<T & \text{cap response}\\ \hline
 T\le9/16 & A(x)>x/2 & T_r>T/(2\kappa)\\
 r\le-15/7 & A(x)>x/8 & T_r>T/(8\kappa)\\
 r\le-21/10 & & T_r>-121/128+7T/(128\kappa)
\end{array}                                                     \tag{1}
\]
The estimates use [finite upper sums](all_radial.cpp) outside Lean.
They also apply when the derivatives of the cap angle and cap slope
are nonzero.

In particular, the detachment tests in
[the earlier exclusion](PERSISTENT_WINGS.md) now require
\[
 \boxed{T>9/16,\qquad r>-21/10,\qquad
        \int_0^T (T-x)/Q(x)\,dx>\log(63/50).}                   \tag{2}
\]
Indeed a detached open component in the angular band gives a
[maximum-test wing](ADS_MAXIMUM.md) with
\(T_r=-1/[2(3m-1)]<-1\), where \(m\) denotes the upper homogeneous
parameter. A bounded component of the closed exterior gives
[biased wings](ADS_BIASED_WINGS.md) with the same strict inequality
\(T_r<-1\) for sufficiently negative bias. This narrows the
obstructions for high orders. It leaves the wings obeying (2)
unresolved. An extra circle in a single fixed angular slice alone
need not give \(T_r<-1\).

## 1. The mean of the field and the shape of Q

Use \(F=\log G,\ H=\log(GP),\ U=F+H,\ h=(F-H)/2,\ L=P/G,\)
\(J=K/(GP^2)\) and \(\mu=6G+L+J\).
The equations in \(x\) are
\[
 (QF')'=2G-2+L,\quad (QH')'=4G-2+J,\quad Q''=6G-2,\quad
 U''=-U'^2/4-3h'^2 .
\]
As in [the earlier exclusion](PERSISTENT_WINGS.md), \(G<1\).
At the maximum \(\mu\le4\), and after a first crossing of \(G=1\)
the nonnegative \(F\) flux would strictly increase, contradicting its
vanishing at the regular cap.

Write \(y=x/T,\ d=T^2,\ \mathcal Q(y)=Q(Ty),\
 C(y)=\mathcal Q(y)/(1-y),\ \sigma(y)=-TU'(Ty)\).
In integrals with normalized variable \(s\), fields such as \(G\)
and \(\mu\) below are evaluated at \(Ts\). Then \(\sigma\) is
nondecreasing from zero and
\[
 \int_0^y\mu=4y-\mathcal Q(y)\sigma(y)/d,\qquad
 \int_0^yG\le 2y/3-\mathcal Q(y)\sigma(y)/(6d).                \tag{3}
\]
In particular \(\gamma=\int_0^1G\) belongs to \((0,2/3)\).

When \(r\le-\lambda\) for \(\lambda>2\), integration of (3) gives
\(Q(x)\le1+rx+x^2\), forcing \(T<1\). Furthermore,
\[
 \lambda\le-r=1/T+T\left(6\int_0^1(1-s)G-1\right)
       \le 1/T+T\delta,\qquad
 \delta=1-(2-3\gamma)^2/2 ,
\]
since the integral is at most
\(\int_0^1\min(2y/3,\gamma)\,dy=\gamma-3\gamma^2/4\).
The right side is decreasing on \(0<T<1\), so
\[
 T\le t_\lambda=\frac2{\lambda+\sqrt{\lambda^2-4\delta}},
 \qquad
 1+\kappa/T=3-r/T-6\gamma\ge3+\lambda/t_\lambda-6\gamma.    \tag{4}
\]

Solving for \(\mathcal Q\) with its two endpoint values gives
\[
 C(y)=1+dy-6d\int_0^1 k_y(s)G\,ds,\qquad
 k_y(s)=\min\{s,y(1-s)/(1-y)\}.
\]
For \(0<y<1\) the superlevel set at height \(0<u<y\) has length
\(1-u/y\). Its \(G\)-mass is at most \(\min(\gamma,1-u/y)\). Thus
\[
 C(y)\ge 1+dy\,(-2+3(1-\gamma)^2).
\]
Also \(k_y(s)\le s\), so
\(C(y)\ge d(y+1-6\gamma-r/T)\) by the formula for \(-r\).
We use the following upper bounds on \(q(y)=d/C(y)\) whenever
the respective denominators are positive and \(T\le t\):
\[
 q(y)\le\frac{t^2}{1+t^2y(-2+3(1-\gamma)^2)},\qquad
 q(y)\le\frac{1}{y+1-6\gamma+\lambda/t}
               \quad(r\le-\lambda).                          \tag{5}
\]
The first fraction is increasing in \(t^2\) throughout the relevant
interval. Finally \(C'(y)\ge-2d\), by integrating \(Q''\le4\) from
the right. For \(s\le y\) this gives
\[
 \frac{C(y)}{C(s)}\ge\frac1{1+2q(y)(y-s)}.                     \tag{6}
\]

## 2. Controlling the field derivatives

Let \(b(y)=(1-y)^{-1}\int_y^1G,\ a=q(1-b)\) and put
\[
 z=q\left(\frac13+\frac{2/3-\gamma}{1-y}\right),\qquad
 a\le\min(q,z-\sigma/6).
\]
The second bound follows by subtracting (3) from the total mass.
Integrating both fluxes from the regular cap gives
\(TF'(Ty)\le2a,\ TH'(Ty)\le2q(1-2b)\le2a\).
Their sum is \(-\sigma\), so \(T|h'(Ty)|\le2a+\sigma/2\) and
\[
\begin{aligned}
 f(y)&=T\max(|F'(Ty)|,|H'(Ty)|)
       \le\min(2q+\sigma,2z+2\sigma/3),\\
 \frac{d\sigma}{dy}
 &\le \sigma^2+6a\sigma+12a^2\\
 &\le \min(\sigma^2+6q\sigma+12q^2,\ \sigma^2/3+2z\sigma+12z^2).
\end{aligned}                                                   \tag{7}
\]
The last two polynomials are increasing in their nonnegative
arguments. In particular, using upper bounds on both \(z\) and
\(\sigma\) is justified after expanding the polynomial.

## 3. An integral inequality keeping both endpoints of the inner integral

Write \(g=\partial_r F,\ j=\partial_r H\) at fixed \(x\). Then
\[
 A''=6Gg,\quad
 (Qg'+AF')'=2Gg+L(j-2g),\quad
 (Qj'+AH')'=4Gg+J(g-2j).
\]
Initially \(A'=1\) and \(A,g,j,g',j'\) vanish. Set
\[
 \mathcal A(y)=A(Ty)/T,\quad
 N(y)=\max(|g(Ty)|,|j(Ty)|)/T,\quad M=4G+3(L+J)=3\mu-14G,
\]
\[
 B(y)=d\int_0^y M N,\qquad E(y)=f(y)|\mathcal A(y)|+B(y).
\]
Direct integration gives \(N(y)\le\int_0^y E(s)/\mathcal Q(s)\,ds\).
Consequently, changing the order of integration,
\[
 B(y)\le\int_0^y R(s,y)E(s)\,ds,\qquad
 R(s,y)=\frac{d}{\mathcal Q(s)}\int_s^y M ,
\]
\[
 |\mathcal A(y)-y|\le
 6d\int_0^y\frac{E(s)}{\mathcal Q(s)}
                 \left(\int_s^y(y-u)G(Tu)\,du\right)ds .
\]
Bounding \(G\le1\) in the last expression gives
\[
 E(y)\le yf(y)+\int_0^y
 \left(3f(y)q(s)\frac{(y-s)^2}{1-s}+R(s,y)\right)E(s)\,ds . \tag{8}
\]

Put \(\eta=(y-s)/(1-s)\). By (3)
\[
 R(s,y)=\frac{d}{\mathcal Q(s)}
   \left(12(y-s)-14\int_s^yG\right)
     +3\sigma(s)-3\frac{\mathcal Q(y)}{\mathcal Q(s)}\sigma(y).
\]
We can take the minimum of three upper bounds:
\[
\begin{aligned}
 R(s,y)&\le12q(s)\eta+
       3\sigma(s)\left(1-\frac{1-\eta}{1+2q(y)(y-s)}\right),\\
 R(s,y)&\le12z(s)+\sigma(s),\\
 R(s,y)&\le\frac{q(s)}{1-s}
       \left(14(1-\gamma)-2y-\frac83s\right)+\frac23\sigma(s).
\end{aligned}                                                   \tag{9}
\]
For the first use (6) and \(\sigma(y)\ge\sigma(s)\).
For the second extend to \(R(s,1)\le12a(s)+3\sigma(s)\).
For the third subtract from \(\gamma\) the prefix bound (3) at
\(s\) and the suffix bound \(1-y\). The bracket is nonnegative.

For the final estimate use \((y-u)/y\le1-u\) and redistribute at
most \(\gamma\) mass on \([s,1]\), with density at most one,
as far left as possible. Thus for every \(0<y<1\),
\[
 \left|\mathcal A(y)/y-1\right|\le
 \mathcal I:=3\int_0^1 q(s)(1-s)w(s)(2-w(s))E(s)\,ds,\qquad
 w(s)=\min(1,\gamma/(1-s)).                                   \tag{10}
\]
The same bound holds for \(|\kappa T_r/T-1|\) by the
[differentiable cap expansion](PERSISTENT_WINGS.md#2-positive-response-by-a-volterra-bound).
No endpoint bound on \(N\) is needed.

## 4. Finite upper sums

The [checker](all_radial.cpp) divides \([0,2/3]\) into 192 equal
intervals for \(\gamma\). Each run uses a constant upper bound \(t\)
equal to \(9/16\) or to an upper enclosure for \(t_\lambda\) from (4).
It divides \([0,1]\) into 256 intervals \([a_i,b_i]\) of length
\(e=1/256\). The following operations give one-sided bounds.

1. Use (5) for \(q_i\), and use \(b_i\) for the time in the factor
   multiplying \(q\) in \(z\). On the last interval omit all uses
   of \(z\).
2. Starting with \(v=0\), accept a proposed height \(u>v\) only
   if \(v+eP_i(u)<u\), where \(P_i\) is the upper polynomial
   minimum of (7). A first crossing would contradict this test.
   Use \(u\) on the whole interval for \(\sigma\) and then update
   \(v=u\). This gives \(f_i\) by (7).
3. For \(s\) in interval \(j\le i\), \(y\) in interval \(i\),
   \(s\le y<1\), bound \(y-s\) by \(b_i-a_j\) and
   \(\eta\) by \((b_i-a_j)/(1-a_j)\). Insert these into (8) and
   the first line of (9), using exact upper bound one for \(\eta\)
   when \(j\) is the last interval. Omit the last two lines of
   (9) for that \(j\). Otherwise use \(a_j\) in the bracket and
   \(b_j\) in the denominator of its third line.
   If \(k_{ij}\) bounds the kernel in (8) times \(e\), verify
   \(k_{ii}<1\) and take
   \[
      E_i=\frac{b_i f_i+\sum_{j<i} k_{ij} E_j}{1-k_{ii}}.
   \]
   This bounds the supremum by induction, first on any truncation
   ending strictly before 1. The bounds are independent of the
   truncation.
4. Sum (10) with \(s=a_i\) in \(1-s\), \(s=b_i\) in \(w\), and
   \(w=1\) on the last interval. The function \(w(2-w)\) increases
   on \([0,1]\).

All upper and lower interval operations use strict round-to-nearest
binary64 with no contraction. Each rounded endpoint pair is widened
by \(2^{-50}\) times its largest absolute value plus \(10^{-100}\).
The relative term exceeds the errors in rounding the operation,
the padding and the outward endpoint additions. The absolute term
covers subnormals and zero. The time grid and the subtractions of
its endpoints from 1 are exact. The trial heights in step 2 require
no directed rounding because the acceptance inequality is checked
separately with interval arithmetic.

~~~sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off \
  -fno-fast-math -frounding-math all_radial.cpp -o /tmp/all_radial
/tmp/all_radial
~~~

The three quantities checked are respectively \(\mathcal I\),
\(\mathcal I\), and \(\mathcal I/(3+\lambda/t_\lambda-6\gamma)\).
The replay prints rounded maxima of the computed bounds and their
zero-based mean intervals.
~~~
bounds 0.47101930[63] 0.86334674[178] 0.94012055[186]
~~~
The unrounded bounds pass the comparisons with \(1/2,7/8,121/128\).
Combining (4) and (10) gives (1).
