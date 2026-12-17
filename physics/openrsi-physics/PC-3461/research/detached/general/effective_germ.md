# Arbitrary-precision data at the first regular cut

The [axis solver](effective_germ.py) takes three real jet balls and
encloses a state and one fixed-\(K\) derivative at \(h=1/64\) in
inward volume \(x\). Only the true jets need to satisfy
\[
      0\le g\le 1,\qquad 0\le P\le 11/4,\qquad 0\le D\le 4.
\]
These bounds follow for the relevant finite profiles from
[the finite guards](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume).
Write \(v=(g,P,D)\). With zero-based distinct \(i,j\), set
\[
       \delta=v_i\partial_{v_i}-v_j\partial_{v_j}.
\]
Then \(\delta K=0\) since \(K=2gPD\), even on a zero face.
For positive \(v_i,v_\ell\) and the remaining index \(j\), this
is the log derivative in \(v_i\) holding \(K,v_\ell\) fixed.

The function `germ(g,P,D,i,j,degree)` returns
\((R_f,G,a,L,p,\delta R_f,\delta G,\delta a,\delta L,\delta p)\)
in physical time \(\sqrt2 s\), or `None` when inconclusive. It
leaves the caller's `flint.ctx.prec` unchanged. The argument
below gives uniform convergence on the closed domain where at
least two jets are at least \(2^{-41}\), as the input radii
shrink to zero and the precision and degree increase without bound.

## 1. Uniform complex neighborhood

Use \(Y=G''\), \(G'''=GW\), \(q=Q/x\), and
[the adjoint](../../../AXIS_ADJOINT.md#1-the-adjoint-equation)
\(b=GP_{\rm w}\) with \(b'''=-Wb\). Primes are in \(x\).
Work on the complex disk of radius \(r=1/32\), allowing each
jet a complex displacement of modulus at most \(h\) from its
real value. For \(\|Y\|_\infty\le20\), define
\[
\begin{aligned}
 G &=g+[P-2g(1-g)]x+\int_0^x (x-t)Y(t)\,dt,\\
 Q &=x+(3g-1)x^2+6\int_0^x (x-t)(G(t)-g)\,dt,\\
 W(x)&=-10q(x)^{-3}\int_0^1 t^2 q(tx)^2Y(tx)\,dt,\\
 \mathcal T(Y)&=D-2(1-g)(P-g)+\int_0^x G(t)W(t)\,dt .
\end{aligned}
\]
The nonsingular formula for \(W\) follows from
\((Q^3W)'=-10Q^2Y\). It also applies directly at \(g=0\).

Indeed \(|g|,|1-g|\le1+h,\ |3g-1|<2.05\) and
\(|P-g|\le11/4+2h\). Consequently
\[
 \|G-g\|<.2,\quad\|G\|<1.25,\quad
 \|q-1\|\le(2.05+3\cdot.2)r<.1,\quad
 \|W\|\le\frac{10\cdot1.1^2\cdot20}{3\cdot.9^3}<112 .
\]
Thus \(\|\mathcal T(Y)\|\le 10+1.25\cdot112r<20\).
For two inputs the Lipschitz factors for \(G,q\) are at most
\(A=r^2/2,\ B=3rA\). The factor for \(W\) is at most
\[
 \frac{10}{3}\left(\frac{1.1^2+40\cdot1.1 B}{.9^3}
          +\frac{60\cdot1.1^2 B}{.9^4}\right)<6.
\]
Here the derivative bound on \(q^{-3}\) uses the convex disk
\(|q-1|<.1\). It follows that the factor for \(\mathcal T\)
is below \(r(112A+1.25\cdot6)<1/4\). Uniform iteration starting
at zero gives a solution holomorphic jointly in the interior
variables and continuous on the closed polydisk. It agrees with
the regular axis germ by the recurrences below.

The first three coefficients of the adjoint are
\[
 b_0=gP,\quad b_1=2[(2g-1)gP+gD],\quad
 b_2=PD/2-2(1-g)gD+[P+(1-g)(1-4g)]gP .
\]
Their moduli are below \(3,15,32\), respectively. The Volterra
operator for the remainder has norm at most \(112r^3/6\).
Since \(3+15r+32r^2+5\cdot112r^3/6<5\), it follows that
\(\|b\|<5\), again with joint holomorphy. The following bounds
also follow by direct integration.

| Function \(F\) | \(G\) | \(G'\) | \(Q\) | \(Q'\) | \(b\) | \(b'\) |
|---|---:|---:|---:|---:|---:|---:|
| Bound \(M_F\) | 2 | 6 | 1 | 2 | 5 | 18 |

## 2. Recurrences and tail bounds

Use ordinary Taylor coefficients with the subscript indicating the
power of \(x\). Start with \(G_0=g,\ G_1=P-2g(1-g),\ q_0=1,\)
\(q_1=3g-1,\ Y_0=D-2(1-g)(P-g)\). For \(n\ge0\) use
\[
\begin{aligned}
 Y_n&=(GW)_{n-1}/n &&(n\ge1),\\
 G_{n+2}&=Y_n/((n+1)(n+2)),\\
 q_{n+2}&=6G_{n+1}/((n+2)(n+3)),\\
 W_n&=-\frac{10Y_n+\sum_{k=1}^n(n+3+2k)q_k W_{n-k}}{n+3},\\
 b_{n+3}&=-(Wb)_n/((n+1)(n+2)(n+3)).
\end{aligned}
\]
The fourth equality is the coefficient of \(x^n\) in
\(QW'+3Q'W=-10Y\). The code propagates each coefficient together
with its derivative under \(\delta\), using the product rule.

Cauchy estimates on the spatial disk and separately in each jet
give, at any true real triple,
\[
      |F_n|\le M_Fr^{-n},\qquad
      |\delta F_n|\le (|v_i|+|v_j|)M_Fr^{-n}/h
                 \le 448 M_Fr^{-n}.
\]
At \(x=h=r/2\), after including powers through \(N\), the tail
radii are \(M_F2^{-N}\) and \(448M_F2^{-N}\). At degree \(d\)
the code uses \(N=d+1\) for values and \(N=d\) for spatial
derivatives. It also tries every smaller power of two as \(d\)
and keeps the smallest finite radius separately for each quantity.
All operations use Arb enclosures. Choosing among valid balls
does not need an assumption about correlations between them.

With \(C=\sqrt{Q/2}\), the output is obtained from
\[
 R_f=\frac{Q'}{4C},\qquad a=C\frac{G'}{G},\qquad
 L=\frac b{G^2},\qquad p=a+C\frac{b'}b .
\]
In particular \(p\) is the derivative of \(\log(Gb)\). Division
at the cut requires strict positivity of \(Q,G,b\) in the computed
balls. A failure at this stage gives no exclusion.

## 3. Convergence including the zero faces

For nonnegative real jets put \(H=g+hP+h^2D,\ B=gP+hgD+h^2PD\).
For two jets at least \(2^{-41}\) we have \(H\ge h\,2^{-41}\),
\(B\ge h^2\,2^{-82}\). As in the
[real normalized estimate](../../../FINITE_VERTICES.md#4-lower-volume-at-a-fixed-distance-from-the-smaller-axis),
the quadratic polynomials for \(G/H,b/B\) have modulus at most
2 on \([0,h]\) and are at least \(1/2\) at \(h\). The individual
coefficients of \(g,hP,h^2D\) in the first polynomial before
normalization at \(h\) are
\(1-2(1-g)h+(1-g)h^2,1-(1-g)h,1/2\).
For \(gP,hgD,h^2PD\) the corresponding coefficients are
\(1+2(2g-1)h+[P+(1-g)(1-4g)]h^2,2[1-(1-g)h],1/2\).
The remainder operator has norm at most \(112h^3/6\), so
both normalized functions have supremum below 3 and endpoint
value above .49. Hence \(G,b\) have uniform positive lower bounds
at the cut. The estimate for \(q\) also gives
\[
        .1<2\sqrt{h/1.1}\le s(h)\le2\sqrt{h/.9}<1 .
\]

For the [finite transfer estimate](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent)
one can use this earlier cut directly. In fact \(G>2^{-49}\),
\(b>2^{-96}\), \(Q>2^{-7}\) and \(1/16<C<1\) there.
Each of the six functions in the table and \(C\) has magnitude
at most 18 and variation below \(2^{13}\) by Cauchy in the jets
and \(\delta C=\delta Q/(4C)\). For \(0\le K\le1\), append
\(J=KG/b^2\), with \(\delta K=0\). The displayed physical
coordinates and their derivatives are all below \(2^{320}\)
in absolute value. Indeed each expression has at most six terms,
each bounded by \(2\cdot18\cdot2^{13}2^{288}\), using at worst
\(b^{-3},G^{-3}\) or \(C^{-2}\) in the denominator estimates.

For each fixed prefix length the finitely many polynomial operations
and exact integer divisions converge uniformly to point values as
the input radii and rounding errors tend to zero on this compact set.
Here a fixed prefix uses the same coefficients at every higher
degree. The only remaining radii at that prefix are the analytic
tail allowances, up to rounding. Given any tolerance, first choose
one power-of-two prefix making the tails smaller than one quarter
of the tolerance. Then that prefix is available at every sufficiently
large degree and gives radii below the tolerance with sufficiently
small input radii and sufficiently high precision. Taking the best
available ball can only improve the bound. Thus the proof does
not require uniform control of roundoff accumulation in arbitrarily
long series. The final coordinate map and its derivative are
regular with the lower bounds above, giving the claimed convergence.

## 4. Checks

Run `python3 -B research/detached/general/effective_germ.py` with
python-flint. The rational inequalities and tests at degrees
16, 32, 64 and 128 passed with precision \(4d+80\) bits.
At \((g,P,D)=(1/4,5/8,9/16)\), \(i=0,\ j=2\), the variation
preserves \(Y_0=0\) to first order. The test compares all ten
outputs with the independent affine formulas
\[
\begin{aligned}
 G&=(1+x)/4,&\delta G&=(1-x)/4,\\
 Q&=x-x^2/4+x^3/4,&\delta Q&=(3x^2-x^3)/4,\\
 b&=5/32+x/8+x^2/16,&\delta b&=5/32-x^2/8 .
\end{aligned}
\]
This checks a local germ without assuming global solvability.
Other checks include cyclic variations of nonconstant and
homogeneous data, nonzero input radii, the three zero faces at
the two-jet lower cutoff, and failure at the origin. These
checks and the analytic estimates are outside Lean. They supply
initial data only and make no claim about a completed angle cover.
