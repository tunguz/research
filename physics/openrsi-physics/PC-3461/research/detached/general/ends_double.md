# The offset through the long passage at the double end

On the two open C rows of [the limiting problem](tilt_zero.md),
\[
 \boxed{\quad (t-1) B_\pm'(t)>1/10\qquad (0<|t-1|\le 2^{-20}).\quad}
\]
Here \(t=D_0/(2P_0)\) with zero initial warp, and the plus row
has \(t<1\). There is no \(E_+\) cap at \(t=1\). This is a
computer-assisted proof outside Lean. Only the cap up to a fixed
time uses a new interval calculation. The length of the subsequent
passage can be arbitrarily large.

The key choice in the variation is to subtract the oscillator itself.
A change in its amplitude then barely affects its terminal phase, but
it changes the positive integral that determines the initial velocity
\(p\). A stationary offset would make the remaining corrections too
small to reconcile the two changes.

## 1. Incoming data

Use the time of [the double-end test](../../../FACE_DOUBLE.md),
denoted here by \(\sigma\), started at volume \(1/8\).
Use its variables \(R,p,\ell,H\) with \(\ell=\log L\).
Introduce two parameters by
\[
 t=1+2^{-19}d,\qquad P_0=1/4-2^{-19}d/6+2^{-36}v.
\]
The initial cut of the estimates below is \(i\) at \(\sigma=20\).
Let \(Q_*\) be the squared scale at volume \(1/8\) and
\(J=\int_0^{20}R\,d\sigma\).
[The finite calculation](ends_double.cpp) proves the following
uniform bounds on the complex bidisk \(|d|,|v|\le1\).

| Quantity | Approximation | Maximum absolute error |
|---|---|---:|
| \(Q_*\) | \(0.10986328125\) | \(6\cdot10^{-10}\) |
| \(R_i\) | \(-0.49994552+0.001226v\) | \(0.000047\) |
| \(p_i\) | \(0.00016344+2\cdot10^{-7}v\) | \(8\cdot10^{-9}\) |
| \(L_i-1\) | \(2.9642\cdot10^{-5}d\) | \(1.1\cdot10^{-8}\) |
| \(H_i\) | \(-5.8333\cdot10^{-5}d\) | \(3.4\cdot10^{-8}\) |
| \(J\) | \(-7.67380734+0.001226v\) | \(0.000051\) |

Both angular quantities vanish identically at \(d=0\), since then
\(G=P_0x\) and \(L=1\) on the affine shot. This follows on the
real interval by the face equations, hence on the disk. The errors
in those two rows retain their bounds after division by \(d\)
by the maximum principle. For \(\ell_i\) the corresponding error
after division by \(d\) is at most \(1.2\cdot10^{-8}\) by the
log series.

By [face transversality](../../../TAIL_FACES.md) and the
[double-end limit](../../../TAIL_ZERO.md), the stable cap for
real \(0<|d|\le1/2\) is unique, analytic separately on each side
and has \(v\to0\) at zero. We prove below that \(|v|<1/2\)
throughout. On this half bidisk,
\[
 \begin{gathered}
 0.000162<p_i<0.000165,\quad
 |\ell_i|\le0.000015,\quad |H_i|\le0.000030,\quad
 |H_i|\ge 0.000058|d|.
 \end{gathered}
\]
Use \(\delta=d\,\partial_d\) along the real stable family and denote
\(w=\delta v,\ (Y,P,A,B)=\delta(R,p,\ell,H)\).
Write \(G_i^*=\delta(\tfrac12\log Q_*+J)\) for the incoming
log scale variation. Cauchy's inequality on the half bidisk,
with cost two per partial derivative, gives
\[
\begin{aligned}
 |Y_i-0.001226w|&\le0.000047(1+2|w|),\\
 |P_i|/p_i,\ |G_i^*|&\le0.00006+0.0014|w|,\\
 |A_i-\ell_i|+|B_i-H_i|&\le5\cdot10^{-8}|d|(1+2|w|).
                                                               \tag{1}
\end{aligned}
\]
The last line differentiates the divided errors.

## 2. Estimates independent of passage length

Translate time so the first zero of \(R\) after \(i\) is at zero,
and normalize \(q(0)=1\) for the base orbit. The following notation
and identities are from [the double-end test, §§1–2](../../../FACE_DOUBLE.md).
Write
\[
\begin{gathered}
 q_c=\cosh(\sigma/2),\quad R_c=q_c'/q_c,\quad r=R-R_c,\quad
 \Omega^2=7/8+R_c^2/4,\quad D=R'/2+R^2/4,\quad D_*=1-\Omega^2,\\
 Z=(p^2+pH+H^2)/3,\quad F=Rp-(e^\ell-1)/4-Z/2,\quad
 r'+2R_cr=-r^2+F,\quad p'=Rp-Z,\\
 m=\sqrt q\,\ell,\quad E=m'^2+\Omega^2m^2,\quad M=\sup\sqrt E,\quad
 m''+\Omega^2m=(D-D_*)m-\sqrt q\,N,\quad N=e^\ell-1-\ell .
\end{gathered}
\]
All norms and integrals without limits are on \([i,\infty)\),
with \(i\) now denoting the translated cut. The oscillator never
vanishes as a pair on these rows. Use the following bootstrap bounds
in addition to \(|v|\le1/2\).
\[
 \|r\|_\infty\le0.003,\quad \|r\|_1\le0.02,\quad
 \|p\|_\infty\le0.0002,\quad \|p\|_1\le0.001,\qquad
 q_i\ge100,\quad M\le0.0015.                              \tag{2}
\]
Here and throughout \(p>0\) by the stable cap constraints.

These bounds hold strictly for sufficiently small \(0<|d|\).
Indeed, at the later fixed cut \(j\) at original time 32,
the hypotheses (2) of the cited double-end test hold by
convergence on finite intervals to the affine double cap.
On that cap, for \(u=\tanh(\operatorname{arctanh}(1/4)+\sigma/4)\)
in the original time,
\[
 R=(1-3u^2)/(4u),\qquad p=3(1-u^2)/(2u).
\]
Thus \(p_j\) is between \(4\cdot10^{-7}\) and \(5\cdot10^{-7}\).
The estimates of §§1–2 there apply starting at \(j\) and give
\(q_j>90\), \(\sup\sqrt E\le0.000054\),
\(\|r\|_1\le0.00045,\ \|r\|_\infty\le0.00023,\
\|p\|_1\le0.000062,\ \|p\|_\infty\le10^{-5}\) on that tail.
On \([i,j]\), finite-interval convergence gives
\(|R+1/2|<0.00006,\ p\le0.00017 e^{-0.49(\sigma-i)}\)
using the differential inequality for \(p\).
Hence \(q_i>100\), and \(q_c(j)>89\) gives
\(|R_c+1/2|<0.00004\) there. The bound on \(\sqrt E\)
extends backwards with factor less than two by its log variation
estimate below, since \(\ell,F\) are uniformly small there
(\(|\ell|<10^{-5},\ |F|<0.0001\) suffice).
This proves the starting bounds.

Now assume (2). We have \(e^{-0.02}\le q/q_c\le e^{0.02}\),
\(\int q^{-1/2}\le12,\ \int q^{-1}\le7,\ 3.83\le\int W\le4.17\)
for \(W=q^{-2}\), using \(\int_{\mathbb R}q_c^{-2}=4\) and
\(\int_{-\infty}^i q_c^{-2}\le2/q_c(i)^2\).
The energy gives
\(\sqrt q|\ell|\le1.07M,\ \sqrt q|H|\le1.04M\), the second by
\(H=(m'-Rm/2)/\sqrt q\) and the Euclidean norm. In particular
\(\|\ell\|_1<0.0193,\ \|H\|_1<0.0188\) and
\[
 \|F\|_1\le0.503\|p\|_1+0.251\|\ell\|_1+
                 \tfrac14\int(p^2+H^2)<0.0054,\qquad
 \|D-D_*\|_1<0.0078
\]
by \(D-D_*=F/2-(R^2-R_c^2)/4\).
The total log variation of \(\sqrt E\) is at most
\[
 \int |\Omega'|/\Omega+1.07\|D-D_*\|_1+0.55\|\ell\|_1
 \le0.072+1.07\|D-D_*\|_1+0.55\|\ell\|_1<0.092.
\]
Thus \(E\ge0.83 M^2\).

Define
\[
 a(\sigma)=\exp\int_i^\sigma (p+H)/3,\qquad
 \Theta=(e^\ell-1)/\ell-R'/2+R^2/4
\]
using the continuous quotient. The positive integral identities are
\[
 3p_i/q_i=\int aH^2/q,\qquad
 2\int H^2/q=\int W(m'^2+\Theta m^2)-W_i m_i m'_i.           \tag{3}
\]
In fact \((ap/q)'=-aH^2/(3q)\), and the second identity follows
by integrating the derivative of \(Wmm'\).
Here \(0.992<a<1.008\), \(0.995<\Theta/\Omega^2<1.15\)
by substitution of \(R'\), using \(\|F\|_\infty<0.00052\).
Thus \(1.55 M^2\le\int H^2/q\le2.41 M^2\), and
\[
 0.50 M^2\le p_i/q_i\le0.82 M^2,\qquad
 M\le4.5\cdot10^{-5}\sqrt{q_i}.
\]
The last estimate uses \(\sqrt{E_i}\le 4\cdot10^{-5}\sqrt{q_i}\)
from the incoming bounds. Combining gives \(q_i>300\)
and \(M<0.00091\).

On the negative side \(p\le p_i q/q_i\) by \(Z\ge0\),
and \(\int_-q/q_i\le2.1\). On the positive side the first
formula in (3) from any time \(\sigma\ge0\) gives
\(p\le M^2/q\) since \(q(\sigma)^2\int_\sigma^\infty W\le2.1\).
Both kernel bounds follow from those for \(q_c\) and
\(\|r\|_1\le0.02\). Thus \(\|p\|_1<0.00036\) and
\(\|p\|_\infty<0.0002\).
The inverse of \(\partial_\sigma+2R_c\) with zero value at zero
has kernel of modulus \(q_c(u)^2/q_c(\sigma)^2\) between zero
and \(\sigma\). Its integral in either variable is at most two.
Consequently \(\|r\|_1\le2(0.0054+0.003\cdot0.02)<0.012\)
and \(\|r\|_\infty<0.00075\) by the improved
\(\|F\|_\infty<0.00035\).

For control of \(v\) use
\[
 (\partial_\sigma+2R_c)(r-p/3)=-r^2+2rp/3-(e^\ell-1)/4-Z/6 .
\]
The improved bounds give a right side smaller than \(0.00025\)
in modulus. The value at zero contributes at most
\(p(0)/(3q_c(i)^2)\) to the incoming value.
Since \(0<R_c(i)+1/2<0.000004\),
\[
 |R_i+1/2-p_i/3|<0.00051 .
\]
The cap table now implies \(0.001226|v|<0.00056\), strictly
improving the bound on \(v\).

This closes the bootstrap by continuity on each side. In detail,
a zero of \(R\) in these estimates has \(R'>0.24\), so the first
zero varies smoothly and cannot switch to a different crossing.
On a compact subinterval of either open row the incoming cap and
the tail at any fixed time vary continuously. Locally about any
one cap a sufficiently late fixed cut lies on the local stable graph
with uniform exponential estimates by radial transversality and
uniqueness. Thus the first zero stays at finite time at any proposed
first loss of the bounds, and the norms are continuous there.
For \(M\) use the uniformly convergent rotated oscillator from
[the tail estimates](tilt_tail.md) together with the converging
log scale correction. All improvements are strict.

## 3. Variation with the amplitude removed

Freeze the time translation for differentiation and keep \(q_i\)
fixed when varying \(q\) in the equations. Set
\[
 K=\delta\log q=\int_i^\sigma Y,\qquad n=\delta m-m,\qquad
 y=4Y(0),\qquad e=\|Y-yR_c'\|_\infty+\|Y-yR_c'\|_1,
 \qquad D_n=\sup\sqrt{n'^2+\Omega^2 n^2}/M,\quad
 T=1+|y|+e+D_n .
\]
Here \(K\) denotes a primitive only. These quantities are finite
by exponential stability and the differentiable tail formulas.
In particular \(\|K\|_\infty,\|Y\|_\infty,\|Y\|_1\le|y|+e\).
We show
\[
 e\le0.020 T,\qquad |w|\le6T,\qquad
 D_n\le0.146|y|+0.074T.                                     \tag{4}
\]

First \(\sqrt q|A|,\sqrt q|B|\le1.07 M T\), by
\[
 \sqrt q A=n+m-Km/2,\qquad
 \sqrt q B=n'-Rn/2+\sqrt q H-Ym/2-K\sqrt q H/2 .
\]
Backward integration gives
\[
 |P(\sigma)|\le1.008 q(\sigma)\int_\sigma^\infty
       [p|Y|+(p+2|H|)|B|/3]/q
\]
since \(P'=(R-(2p+H)/3)P+pY-(p+2H)B/3\).
On the negative side this is at most \(7.5T p_i q/q_i\).
Indeed the \(p\) terms use \(p/q\le p_i/q_i\) and
\(\|B\|_1<0.0117T\), and the other term costs at most
\(2(1.04)(1.07)M^2 T\int W/3\) inside the bound.
On the positive side it is at most \(4T M^2/q\) by the
positive-side kernel bound above. Thus
\(\|P\|_1<0.003T\). Consequently
\[
 \begin{aligned}
 \delta F&=pY+(R-(2p+H)/6)P-e^\ell A/4-(p+2H)B/6,\\
 \|\delta F\|_1&<0.005T,\\
 (\partial_\sigma+2R_c)(Y-yR_c')&=-2rY+\delta F.
 \end{aligned}
\]
The kernel is at most one, with integral at most two, so
\(e\le3(0.0015+0.005)T\).
As \(R_c'(i)<0.000004\), also \(|Y_i|<0.00651T\),
which with (1) gives \(|w|\le6T\).
Since \(2\delta D=-RY+\delta F\) and
\(\int_{\mathbb R}|R_cR_c'|=1/4\),
\[
 \|\delta D\|_1\le 0.125|y|+0.008T.
\]

The initial energy norm of \(n\) divided by \(M\) is below
\(0.026T\). Indeed \(n_i=\sqrt{q_i}(A_i-\ell_i)\) and
\[
 n'_i=\sqrt{q_i}(B_i-H_i+R_i(A_i-\ell_i)/2+Y_i\ell_i/2).
\]
Use (1), \(\sqrt{q_i}|d|\le1.04M/0.000058\) and the
bound on \(Y_i\). The equation is
\[
 n''+\Omega^2n=(D-D_*)n+\delta D\,m
    -\sqrt q[(e^\ell-1)A+(K/2-1)N].
\]
After division by \(M\) the integrated absolute forcing is at most
\[
 1.07\|D-D_*\|_1 D_n +1.07\|\delta D\|_1+2\|\ell\|_1 T.
\]
Use \(\|\ell\|_1<0.0117\) from the improved amplitude.
The propagator bound \(e^{0.072}<1.08\) gives (4).

## 4. A small derivative contradicts the positive integral

Suppose \(|\delta B_\pm|=|(t-1)B_\pm'(t)|\le0.1\). The
[scale and phase formula](tilt_tail.md#2-from-the-two-complex-coordinates-to-the-offset)
gives
\[
 |G_i^*+K(\infty)|\le 0.1+(2/\sqrt{15})D_n/\sqrt{0.83}.
\]
Indeed the phase equals the limiting phase of
\(\omega m-i m'\) after removal of the rotation, with
\(\omega=\sqrt{15}/4\). The difference from the rotating
\(L-1,H\) expression there vanishes by exponential decay after
scaling, and likewise for its derivative. The normalization
factor on the limit is positive real. In its phase derivative
subtracting the vector itself has zero effect. Thus the
numerator is bounded by \(M D_n\) in the limit, while the
denominator is at least \(\sqrt{0.83}M\).
It follows using (1) and (4) that
\[
 |y|\le 0.575D_n+0.030T+0.101
\]
since \(1/2-R_c(i)>0.999996\) and \(K(\infty)\) differs from
\(y(1/2-R_c(i))\) by at most \(e\). Substituting (4) gives
\(0.91605|y|\le 0.07255T+0.101\). Combine this with
\(0.906T\le1+1.146|y|\) from (4) and the definition of \(T\).
It follows that \(T<1.40,\ |y|<0.223,\ D_n<0.137\).

Differentiate the first equality of (3). The relative derivative
on the left has modulus \(|P_i|/p_i<0.013\).
Write \(h=\sqrt q H=m'-Rm/2\), so the right side is
\(I_a=\int a W h^2\), with
\[
 \delta h=h+n'-Rn/2-Ym/2,\qquad \delta W=-2K W.
\]
By Cauchy–Schwarz,
\[
 \frac{\delta I_a}{I_a}\ \ge\
 2-2\|K\|_\infty-\|\delta\log a\|_\infty
 -2\sqrt{\frac{\int aW}{I_a/M^2}}
       (1.04D_n+0.535\|Y\|_\infty)>0.5.
\]
Indeed \(I_a/M^2\ge1.5,\ \int aW\le4.21\),
\(\|K\|_\infty,\|Y\|_\infty<0.252\), and
\(\|\delta\log a\|_\infty\le(\|P\|_1+\|B\|_1)/3<0.005T\).
This contradiction proves \(|\delta B_\pm|>0.1\). On both sides
the offset tends to \(-\infty\) at the double end by the
[limiting offset theorem](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip).
Hence the derivative has the claimed sign.

## 5. Finite replay

From the problem directory run

~~~sh
python3 -B research/detached/general/ends_double.py
~~~

[The driver](ends_double.py) compiles and runs the C++ program in
a temporary directory and checks the main numerical inequalities
in Sections 1–4 using rational arithmetic, including the elimination
in Section 4. Its exponential upper bound uses the geometric
majorant from the quadratic term onward.

The program checks the table on the entire bidisk. It uses
[the first volume cut](tilt_cap.md) and 4 time steps of length
\(1/32\) followed by 159 of length \(1/8\).
The time Taylor series in \(R,p,L-1,H\) use degree 26. The linear
row norms are at most one, and the bilinear row norms at most
\(2.5\) in the component max norm. The constant term contributes
only to degree one. The [time tail test](tilt_offset.md#3-enclosing-the-finite-mesh)
therefore applies with these two constants. The log scale integral
is the integral of the first coordinate.

Each entry consists of a bivariate polynomial of total degree at
most four and a holomorphic error on the bidisk. Use the sum of
absolute coefficient bounds plus the error as norm.
Products charge omitted monomials and all products involving errors.
Trial inverses and square roots are checked by residuals exactly as
in the time tail reference, with both constant lower bounds reduced
by a relative \(10^{-12}\). The Newton sweeps that generate trial
polynomials need no accuracy assumption.

Use binary64 with gradual underflow and round to nearest, including
correctly rounded fused multiply-add for the explicit call only.
Coefficients use two words with renormalization by Knuth's TwoSum.
For normal intermediates write \(u=2^{-53}\). TwoSum is exact
and the low word is at most \(2u\) times the high in modulus.
In coefficient addition the two rounded additions of low words and
the first residual therefore cost at most \(10u^2\) times the sum
of the input magnitudes measured by absolute word sums. In a product
the high product residual is obtained by fused multiply-add. Its
rounding error is at most \(u^2\) times the input magnitude product.
Rounding the two cross terms and adding them to that residual costs
at most \(16u^2\) times that product, and the omitted low product
costs at most \(4u^2\). Thus \(32u^2\) suffices. At most 15 terms
enter a retained coefficient. The allowances \(2^{-98},2^{-93}\)
on the sum and product of polynomial norms cover these errors,
including accumulation, with slack. Absolute errors from gradual
underflow are covered by the additive \(10^{-290}\) per bound.
The nonnegative bound sums and products use the same inflation
as the cap routine, relative \(10^{-12}\) and absolute \(10^{-290}\).
Each accumulation between guards has fewer than 1000 operations.
The final tests add \(10^{-15}\) to cover decimal input rounding
and the final comparison. A failed bound or assertion fails the run.
