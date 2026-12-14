# A warp-factor test for compact components at order zero

Work on \([0,1]\) with \(c=1,\ \Lambda=-1,\ K>0\). Write
\[
 W=G'''/G,\quad R=Q',\quad L=P/G,\quad J=K/(GP^2).
\]
**Theorem.** Every non-affine regular solution satisfying
\[
                   \frac15\le G\le\frac8{35}                      \tag{1}
\]
on the interval has order zero. It has **no nonzero regular first
variation fixing \(K\), both endpoint slopes of \(Q\) and the
interval**. In particular every compact detached component of
order zero must leave (1), by the
[support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).
This test assumes no separate bounds on derivatives or on the
other fields. The interval is centered at the order-zero
homogeneous resonance \(3/14\). It does not cover the entire
order-zero family or settle its connectivity.

**Test from the two slopes and \(K\) alone.** The conclusion
also holds under
\[
  \frac45\big[(K_{\rm aff}/K)^{1/3}-1\big]
             +(m-3/14)^2+a^2/3\le 1/300^2,                      \tag{1a}
\]
where \(k_L=Q'(0),\ k_R=-Q'(1)\),
\(m=(2-k_L-k_R)/6,\ a=(k_L-k_R)/2\), and
\(K_{\rm aff}=8m(m^2-a^2)(1-2m)((1-m)^2-a^2)\).
Section 5 proves this using a uniform estimate on the third
derivative and cubic projection.

The proof gives a more general test in §2 and uses only rational
computations for the bounds in (1). The [replay](order_zero_window.py)
runs with standard Python. The analytic argument is outside Lean.

## 1. Two weighted inequalities

Use \(\mathbb E_\nu\) for averaging with positive density \(\nu\).
For \(\nu=Q^3\) or \(Q^3PJ\), set
\[
 B=(Q\nu)'/\nu,\qquad \mathcal D f=Qf''+Bf'.
\]
If \(-B'\ge\lambda>0\) then
\[
 \int Q\nu (p')^2\ge\lambda\int\nu(p-\mathbb E_\nu p)^2.         \tag{2}
\]
Indeed take \(p\) of mean zero and solve \(\mathcal D f=p\)
by \(Q\nu f'=\int_0^x \nu p\). The end factors in the quotient
cancel at both axes, giving smooth \(f'\). Integration by parts
twice gives
\[
 \int\nu p^2=\int Q\nu\big[Q(f'')^2-B'(f')^2\big],
 \qquad \int\nu p^2=-\int Q\nu p'f' .
\]
This proves (2) by Cauchy–Schwarz.

For \(\nu_0=Q^3\) one has \(-B'=8-24G\). For
\(\nu_1=Q^3PJ\) one has \(B=4R-Q(\log GP)'\),
so \(-B'=6-20G+J\).
Assume positive lower bounds \(\lambda_0,\lambda_1\) respectively.
Suppose \(|28G-6|\le v<\lambda_0\). The angle in \(L^2(\nu_0)\)
between \(W\) and the constant function has sine at most
\(\sigma=v/\lambda_0\). Indeed \(\mathcal D W=(6-28G)W\)
for this first density. Testing against
\(W-\mathbb E_{\nu_0}W\) and using (2) gives the bound.

Suppose \(\max(GP)/\min(GP)\le U\). For any \(y\) with
\(\int Q^3 W y=0\) it follows that
\[
 \int Q\nu_1(y')^2\ge \lambda_1\gamma\int\nu_1y^2,\qquad
 \gamma=\frac{4U(1-\sigma^2)}{[U+1+(U-1)\sigma]^2}.               \tag{3}
\]
Here are details of the change of measure. Under \(\nu_1\)
the orthogonality is against \((GP)W\). Thus projection away
from constants retains at least the squared cosine between
that vector and the constant function in this measure. In
\(L^2(\nu_0)\) let \(w,e\) be the unit normalizations of \(W,1\).
Divide \(GP\) by the geometric mean of its extrema to give a
multiplication operator \(H\) with
\(U^{-1/2}\le H\le U^{1/2}\).
The required cosine in absolute value is
\[
      \frac{|(w,e)|}{\|H^{1/2}w\|\,\|H^{-1/2}e\|}.
\]
The product in the denominator is bounded above by the average
of the two squared norms. Splitting the average into its
\(H+H^{-1}\) and \(H-H^{-1}\) terms bounds it by
\[
 \tfrac12(\sqrt U+1/\sqrt U)
 +\tfrac14(\sqrt U-1/\sqrt U)\|w+e\|\,\|w-e\|
 \le \frac{U+1+(U-1)\sigma}{2\sqrt U}.
\]
This proves (3) by (2).

## 2. A sufficient test for the fixed-slope problem

Use \(\mathcal A(\alpha,y,z)\) from
[the exact mode test](MODE_INDEX.md#1-the-exact-linear-problem).
Every field in the theorem gives a triple in the radical,
with \(\int Q^3 W y=0\). The form in \(z\) alone is strictly
negative by [the scalar positivity identity](SLOPE_INDEX.md#2-a-positive-lower-bound-for-the-scalar-equation)
under \(\delta Q=3Q^2Gz\). Thus for a radical element, replacing
\(z\) by \(r\alpha\) gives a value at most zero for every real
constant \(r\). This follows directly by adding the difference
in the last coordinate to the radical element.

Suppose \(L>r^2\) and assume the hypotheses of §1. The replacement
and completion of the square in \(\alpha'\) give
\[
 \mathcal A(\alpha,y,r\alpha)\ge
 \int Q^2P\left[4-20G+4r-\frac{(10-20G-L)r^2}{L}\right]\alpha^2
 +\int\nu_1\left[\lambda_1\gamma+4-20G-\frac{Jr^2}{L-r^2}\right]y^2 .
                                                                    \tag{4}
\]
Indeed the terms \((\alpha'-Jy)^2-(r^2/L)(\alpha')^2\)
are bounded below by \(-J^2 r^2 y^2/(L-r^2)\), and (3)
controls the derivative of \(y\). **Strict positivity of
both brackets throughout the interval excludes every such
field.** It forces \(\alpha=y=0\), hence \(z=0\) by the
strict negative form.

For (1) we will prove
\[
                       9/10\le L\le23/10 .                       \tag{5}
\]
Take \(g_-=1/5,\ g_+=8/35,\ v=2/5\), with
\(\lambda_0=8-24g_+,\ \lambda_1=6-20g_+\). Since \(GP=G^2L\), use
\[
 U=(g_+/g_-)^2\,23/9,\qquad
 J\le\frac{8g_+^3(1-g_+)^2(1-2g_+)}{g_-^3(9/10)^2}
\]
by [the mean bound](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and monotonicity of \(K_{\rm hom}\) below \(1/3\).
At \(r=1/5\) both brackets in (4) exceed \(1/40\).
For the first bracket take \(G=g_+,L=9/10\) by monotonicity.
These numerical comparisons are rational.

## 3. A bound on the third derivative from the oscillation equation

Set \(\epsilon=1/70,\ d=x(1-x),\ q=Q/d\).
From \(|G-3/14|\le\epsilon\) and \(Q''=6G-2\),
\[
 q_-=11/35\le q\le 2/5=q_+,\qquad |q'|\le6\epsilon.
\]
Indeed
\[
 q=\frac1x\int_0^x s(2-6G(s))\,ds+
    \frac1{1-x}\int_x^1(1-s)(2-6G(s))\,ds .
\]
In its derivative the constant part of \(2-6G\) cancels.

On the left half let \(M_L=\max |W|\) on that half.
Integrating \((Q^4W')'=(6-28G)Q^3 W\) from zero gives
\[
 |W'(t)|\le\frac{v M_L}{q_-}(1+6\epsilon t/q_-)^3 h(t),\qquad
 h(t)=\frac{\int_0^t d(s)^3\,ds}{d(t)^4}
     =\frac{1/4-3t/5+t^2/2-t^3/7}{(1-t)^4}.
\]
Here \(q(s)/q(t)\le1+6\epsilon t/q_-\) for \(s\le t\).
The integral of the multiplier of \(M_L\) over this half is
less than \(\theta=3/8\). The replay uses 256 right rectangles,
valid since \(h(t)=\int_0^1 s^3(1-ts)^3/(1-t)^4\,ds\)
is increasing. Reflect for the right half. On each half the
oscillation of \(W\) is strictly smaller than its absolute maximum.
Thus \(W\) has no zero and the order is zero.

Reflect if necessary so \(W>0\), and write \(M=\max W\).
On the half containing a global maximum, \(W\ge(1-\theta)M\).
At the midpoint this gives the same lower bound for the maximum
on the other half, so \(W\ge(1-\theta)^2M\) there.
The third divided difference of \(G\) on the nodes
\[
                   0,\quad 1/4,\quad 3/4,\quad 1
\]
multiplied by six is a symmetric weighted average of \(G'''\).
For example the divided difference is the integral of
\(G'''(\sum t_i x_i)\) over the standard three-simplex of
barycentric coordinates, by repeated integration of the
fundamental theorem of calculus. Symmetry gives half the
weight to each half. The absolute sum of the four coefficients
after multiplication by six is 192, and constants are killed.
Consequently
\[
 g_-(1-\theta)(1-\theta/2)M\le192\epsilon,
 \qquad
 \operatorname{osc}G'''\le
 D:=192\epsilon\frac{g_+/g_--(1-\theta)^2}
                       {(1-\theta)(1-\theta/2)} .                 \tag{6}
\]

## 4. Recovering the ratio bound without an axis assumption

For either differential functional \(T_x G=uG'(x)+v_2G''(x)\)
with \((u,v_2)=(d',d)\) or \((1,0)\), let
\(c_i=T_x\ell_i\) for the four cardinal cubics at the nodes
of §3. Taylor integration with cubic interpolation gives
\[
 T_x G=\sum_i c_i G(x_i)+\int_0^1 B_x(s)G'''(s)\,ds ,
\quad
 B_x(s)=\big(u(x-s)+v_2\big)\mathbf1_{s<x}
                   -\tfrac12\sum_i c_i(x_i-s)_+^2 .
\]
Indeed the formula follows by applying the interpolation error
functional to the Taylor formula through degree two. Since it
also kills cubics, \(\int B_x=0\). Therefore (6) implies
\[
 |T_xG|\le\epsilon\sum_i|c_i|+\frac D2\int_0^1|B_x(s)|\,ds .
                                                                    \tag{7}
\]
Denote upper bounds on (7) in the two cases by \(H_0,H_1\).
The [exact polynomial check](order_zero_window.py) gives
\[
 q_+H_0+6\epsilon d H_1+q_+ d H_1^2/g_-<7/50 .                 \tag{8}
\]
Here is the finite verification. Partition \(s\) by the four
nodes and \(x\), and trisect each piece. On every subinterval
\([a,b]\) the kernel is quadratic. Bound the integral of its
absolute value by \((b-a)/3\) times the sum of the absolute
values of its three Bernstein coefficients, using the
nonnegative basis. Use one-sided polynomial values at jumps.
For \((x_i-s)_+^2\) the middle coefficient is
\((x_i-a)_+(x_i-b)_+\). For an affine function it is
the midpoint value.

As \(x\) varies within any of the 32 equal cells of \([0,1]\),
the ordering of the knots is fixed. The right side of (7)
after this estimate is a sum of absolute values of polynomials
of degree at most six in \(x\), including each subinterval
length inside its absolute value. Convert the vector of these
polynomials to degree-six Bernstein coefficients in the cell
by inverting evaluation at seven equally spaced points. Its
absolute sum is bounded by the maximum absolute sum of the
seven coefficient vectors, since the basis is a partition of
unity. Use these two bounds and the cell maximum of \(d\) in
(8). The largest upper bound is
\(210959815861/1514524677120<7/50\).

Finally
\[
 L=2-2G+\frac{q(dG')'+q'dG'-Q(G')^2/G}{G}.
\]
The last numerator has absolute value below \(7/50\) by (8).
Thus \(2-2G-7/(50G)\le L\le2-2G+7/(50G)\).
The lower function is concave and the upper one is decreasing.
Evaluation at the two endpoints of (1) proves (5), completing
the proof.

## 5. From slope and angular data to pointwise control

Set \(m_*=3/14,\ e=1/300\). Assume (1a), without assuming (1).
The [quadratic gap comparison](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap)
gives \(\|G-m_*\|_2\le e\), since \(m+a(2x-1)\) is the
orthogonal projection of \(G\) onto the affine functions.
All norms here are in the unit volume interval.
By the integral expression for \(q=Q/d\) in §3,
\[
 q_0=5/14-7e/2\le q\le 5/14+7e/2=q_1 .
\]
Indeed the integral kernel applied to \(2-6G\) has squared
norm \(1/3\), so the error is at most \(2\sqrt3 e\).

Let \(M=\max |W|\). Integrate the mode equation from the nearest
end, then integrate the absolute derivative over each half. On the
left half this gives
\[
 \int_0^{1/2}|W'|\le 28M\frac{q_1^3}{q_0^4}
         \int_0^{1/2}|G(t)-m_*|D(t)\,dt,
 \quad D(t)=d(t)^3\int_t^{1/2} d(s)^{-4}\,ds .
\]
Here \(D(t)\le4/5\). For \(t\ge1/4\) let \(z=1/2-t\).
Using the chord \(d(s)\ge d(t)+z(s-t)\) gives
\[
 D(t)\le4z-16z^3+64z^5/3\le4/5,
\]
since this polynomial is increasing up to \(z=1/4\).
For \(t\le1/4\), the endpoint limit at zero is \(1/3\)
and any interior maximum has value
\(1/(3d'(t))\le2/3\) by differentiation. Reflect for the
other half. Addition and Cauchy–Schwarz give
\[
 \operatorname{osc} W\le \tau M,\qquad
        \tau=28\cdot\tfrac45(q_1^3/q_0^4)e<1 .
\]
Reflect to have \(W>0\). For the shifted Legendre polynomial
\(P_3=-(d^3)'''/6\), integration by parts gives
\[
 6e/\sqrt7\ge6\int G P_3=\int d^3 G W
     \ge (1-\tau) M\left(m_*/140-e/\sqrt{12012}\right).
\]
Here \(\int d^3=1/140\), \(\int d^6=1/12012\).

Let \(\Pi_3\) be the orthogonal projection onto cubics. The
shifted Legendre polynomials through degree three have sup norm
one and squared norms \(1/(2j+1)\), so
\(\|\Pi_3(G-m_*)\|_\infty\le4e\). For the remainder use
\[
 E_x(t)=(1-\Pi_3)_x\big((x-t)_+^2/2\big),\qquad
                \int E_x(t)^2\,dt\le1/90090 .
\]
The replay computes the degree-at-most-12 polynomial on the
left by integrating the square of the kernel, its mixed term
with the projection and the square of the projection. Its
largest degree-24 Bernstein coefficient is \(1/90090\).
Taylor integration gives
\((G-\Pi_3 G)(x)=\int E_x(t)G'''(t)\,dt\), and \(\int E_x=0\)
by exactness on cubics. With \(W_c=(\min W+\max W)/2\) one has
\[
 \|G'''-m_* W_c\|_2\le M(e+m_*\tau/2).
\]
Consequently \(\|G-m_*\|_\infty\le4e+M(e+m_*\tau/2)/300<1/70\),
using the displayed bound on \(M\). This proves (1).

Run `python3 -B order_zero_window.py` for all rational checks.
