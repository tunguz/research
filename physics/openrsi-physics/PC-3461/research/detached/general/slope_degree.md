# Existence and the signed count for every prescribed pair

Use the [stable half-line shooting problem](halfline_order.md) with
\(0<g<1,\ S=-G_{xx}(0)\ne0\) fixed. Count solutions over **all**
\(0<K<32/729\). Write
\[
 b=g+\frac{S}{2(1-g)},\qquad D=2(1-g)(P-b),\qquad K=2gPD .
\]
The slope variable is \(P>\max(0,b)\). Let \(d\) be the number of
negative-to-positive crossings of the residual \(F\) minus the
number of positive-to-negative crossings, with tangencies contributing
zero. The [finite bound](slope_contact.md#1-compactness-and-a-uniform-finite-bound)
ensures these numbers exist.

Define \(\alpha(z),\beta(z)\) for \(z>0\) by the two **zero-level**
initial-value problems
\[
 (g,P,D)=(g,zg,0),\qquad (g,P,D)=(g,0,zg)
\]
respectively. The threshold is the unique value of \(g\) on that
ray giving a cap tending to \(E_+\), by the
[face theorem](../../../TAIL_FACES.md). These functions are analytic,
and \(0<\alpha,\beta<1\). For the strict upper bound, an initial
\(g\ge1\) gives a positive initial derivative in the first case,
or a positive second derivative at \(g=1\) in the second. Then
\((Q(\log G)_x)_x=2G-2+L\) prevents a return to \(1/2\).

**Theorem.** The signed count is exactly

| Input | \(d=1\) precisely when |
|---|---|
| \(b>0\) | \(g<\alpha(b/g)\) |
| \(b=0\) | always |
| \(b<0\) | \(g<\beta(-2(1-g)b/g)\) |

It is zero otherwise, including equality at a threshold.

**Existence theorem.** A regular stable solution exists **if and
only if** \(d=1\). In particular there are no solutions on the
threshold rays at equality. At \(S=0\), excluded above, there is
just the constant solution for \(1/3<g<1/2\) and none otherwise.
The functions \(\alpha,\beta\) in this classification are specified
by zero-level cap problems. The theorem uses computer-assisted
estimates outside Lean.

The proof that \(d=1\) implies existence is immediate by counting
crossings. For the converse, a line with at least one solution has
either only strict upward crossings, giving \(d\ge1\), or some solution
with \(X\Phi\le0\). In the latter case the
[previous warp bound](below_warp.md), [lower pressure argument](band_lower.md)
and [upper ratio exclusion](band_ratio.md) give
\[
         g<1/3,\qquad 0<b/g<2<4-6g .
\]
In particular \(g^2b<2/27<1/8\). As \(P\downarrow b\), the
axis potential tends to \(6g+b/g-4<0\), so the
[initial sign](halfline_order.md#5-a-region-of-existence-and-uniqueness)
is negative. The terminal sign is positive, giving \(d=1\) again.
This uses the signed table proved below and rules out a cancelling
pair of crossings or a lone tangency on a line of degree zero. It
does not assume uniqueness. Only the upper ratio calculation at
\(b/g\ge2\) is needed from the new ratio tests.

**Multiplicity.** The [continuous angle proof](scale_upper.md)
now shows that every regular stable zero is simple and crosses
upwards on its line of fixed \(g,S\). Consequently the table gives
the exact count. The signed calculation below is independent of
this stronger result.

## 1. The two open faces

On either ray the [finite sign tests](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph)
extend to \(K=0\) with \(A=1/8,\ J=0\). Here a test compares the
solution with the threshold on that ray. Put \(U=\log(G^3L)\),
\(L=P(x)/G\), use proper distance \(dx/ds=\sqrt Q\), and write
\(p=U_s,\ r=Q_x/\sqrt Q\). The upper event is \(G^3L>1/8\),
the lower event is \(p<0\) or \(r<-2\).
On the second ray \(P(x)=2D x+O(x^2)\), so the log variables exist
at a short positive cut. The first ray already has positive axis
pressure. In both cases \(L>0\) persists while the polynomial
trajectory is regular. In fact if \(L\) reaches zero, the polynomial
[energy identity](halfline_order.md#4-an-interval-test-of-ordered-input-pairs)
forces \(F_p=Lp_{\rm phys}=0\) there. But \(L,F_p\) satisfy a linear
homogeneous system along the given trajectory by
[the polynomial equations](halfline_vertex.md#1-two-representations-of-the-same-orbit),
contradicting positivity at earlier times.

We include the details of the endpoint test. For \(U<\log(1/8)\)
initially, the same supporting-plane and velocity arguments as at
positive \(K\) prove exclusivity. At \(K=0\) the two remaining
exponentials \(6G,L\) have independent exponents, so the strict
convexity used there still holds. In the absence of both events
\(U\) is bounded below from any positive cut onwards, since \(p\ge0\).
The energy bound and the derivative of \(re^{-U}\) give upper bounds on
\(r,p,G,L\) and both log velocities as in the positive-level proof.
Now \(G^3L\) bounded below gives the two required positive lower
bounds. Translates at infinity have constant \(U\), hence zero log
velocities, \(G=1/2,\ L=1\). The only possible limiting ends are
\(E_\pm\), and the negative end would require the
[double cap](../../../TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
with \(g=0\). Thus precisely the stable cap has neither event.

For initial \(G^3L\ge1/8\) on the first ray, the supporting plane
gives \(6g+P/g-4>0\), excluding the constant case \(z=1\) at
equality. That ray is omitted because \(S=0\). The initial volume
therefore increases, giving the upper event and excluding the lower.
These arguments also show that a stable nonconstant cap starts
strictly below \(1/8\).

The labels are open under changes of the data. For small positive
\(g\) at fixed \(z\), \(Q\to x(1-x)\) and \(G/g\) converges on
\(0\le x\le9/10\) to
\[
   (1-x)(1+(z-1)x),\qquad (1-x)^2+zx^2/2
\]
respectively. Indeed the regular scalar equations have \(W=G'''/G\)
initially \(O(g)\), and \(G'''=GW\). The analytic scalar germ and
continuation away from the axis give the limits by scaling \(G,W\)
by \(g\), with both displayed polynomials strictly positive on the
segment. At its end \(r\to-8/3<-2\). At \(g=1\), \(G\) increases
above one and stays increasing by the log equation, \(r\) stays positive,
and \(p\) starts positive and cannot vanish by the energy equation.
Thus the upper event occurs, also for \(g\) just below one.
Uniqueness of the stable cap on each ray proves that the lower label
holds below the threshold and the upper one above it.

## 2. Transferring the labels to the positive interval

At the lower slope endpoint \(K\downarrow0\) with \(b\ne0\), the
input limits are exactly the two rays of the table. Strict finite
events persist by continuous dependence at a positive cut. If the
limiting axis volume is at least \(1/8\), the allowed open interval
is empty because \(g^2P/A(K)\) is strictly increasing. Otherwise
the initial sign of \(F\) on this interval is therefore negative
below the threshold and positive above. Its terminal sign is always
positive by [the terminal sign argument](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).

For equality at a threshold, keep the ray parameter \(z\) fixed
and use \(g,K\) as coordinates. The raw jets are analytic near that
cap since exactly one of \(P,D\) vanishes and \(K_P>0\).
Radial transversality and the
[analytic face chart](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
give a local curve \(g=g_*(K)\) of stable shots starting at the
threshold. All nearby stable shots are on this curve by the
[no-exit argument](slope_faces.md#2-compactness-on-the-stable-half-lines).
Choose fixed nearby \(g\)'s on either side of the threshold. For
small positive \(K\) their signs are respectively negative and
positive by the preceding paragraph. The zero between them is simple
in \(g\), with \(F_g|_{K,z}>0\). On the other hand \(F_K|_{g,z}>0\)
at that zero by the [small angular theorem](slope_faces.md), since
holding \(g,z\) fixes \(S\). Thus \(g_*'(K)<0\) for all sufficiently
small \(K>0\). At the original threshold the sign is positive for
small positive \(K\). This proves the equality convention without
assuming a strict transverse derivative at \(K=0\).

At \(b=0\), the limiting data are \((g,0,0)\) with \(0<g<1\).
Here \(L=0\) identically by the [axis adjoint](../../../AXIS_ADJOINT.md).
As long as \(Q>0\),
\[
 (Q(\log G)_x)_x=2G-2,\quad G\le g,\quad
 (\log G)_x\le-2(1-g)/(1+2x).
\]
The first equation makes \(G\) decreasing, and \(Q\le x+2x^2\)
gives the last bound. There can be no earlier loss of regularity
on a compact segment with \(Q>0\), by the integrated log equation.
If \(Q\) stayed positive for all \(x\), then \(G\to0\), making
\(Q_{xx}=6G-2\) eventually less than \(-1\), a contradiction.
Its first positive zero has negative derivative since \(Q_{xx}\)
is decreasing and \(Q_x(0)=1\). Thus \(r<-2\) at a finite prior cut,
a lower event persisting for the positive data. This gives the
remaining row. The signed count follows in every case by adding
the sign changes from the initial to the terminal sign.

## 3. Reproducible enclosures

Each cell in the next table gives \(l\) with the relevant threshold
strictly in \((l,l+2)/2^{24}\). The omitted value is
\(\alpha(1)=1/2\) from the constant cap.

| \(z\) | \(\alpha\) numerator | \(\beta\) numerator |
|---:|---:|---:|
| \(1/16\) | 14246520 | 14156976 |
| \(1/8\) | 13209040 | 13006426 |
| \(1/4\) | 11875700 | 11489314 |
| \(1/2\) | 10248778 | 9619840 |
| \(1\) | exact | 7520038 |
| \(2\) | 6429838 | 5422852 |
| \(4\) | 4567534 | 3592354 |
| \(8\) | 2995237 | 2199832 |
| \(16\) | 1822858 | 1263290 |

For instance on \(b=-g/[2(1-g)]\), where \(S=-g-2g(1-g)\),
there is precisely one solution below \(\beta(1)\) and none at
or above it. On \(b=2g\) the transition is \(\alpha(2)\), and
on \(b=g/2\), equivalently \(S=-g(1-g)\), it is \(\alpha(1/2)\).
In each example the count holds throughout \(0<g<1\) by
[the ratio exclusions](band_ratio.md).

Run from the problem root with Python 3.9+ and Clang C++20.

~~~sh
python3 -B research/detached/general/slope_degree.py
~~~

The [driver](slope_degree.py) specializes the
[interval event solver](halfline_order.py) to one zero jet, using
only \(R_{\rm phys}<-3/4\), \(F_p<0\) or a strict negative axis
potential for the lower label, and \(G^3L>1/8\) for the upper one.
It rechecks every final pair of endpoints, requiring both strict labels.
The positivity argument in §1 justifies the same polynomial propagation
on each face. Arithmetic and Taylor bounds are those of the cited solver.
The table certifies individual ratios and uses no interpolation.

## 4. The region of prescribed data

The existence result also determines the topology of the **image**
in the \((g,S)\) plane. Use the continuous coordinate
\[
 w=\begin{cases}
     b/g,&b\ge0,\\
     2(1-g)b/g,&b<0,
   \end{cases}
 \qquad
 h(w)=\begin{cases}
     \alpha(w),& w>0,\\
     1,& w=0,\\
     \beta(-w),& w<0 .
   \end{cases}
\]
The change from \((g,S)\) to \((g,w)\) is a homeomorphism of
\((0,1)\times\mathbb R\), since it is piecewise affine with strictly
positive slopes in \(S\), with a continuous inverse. Also \(h\) is
continuous at zero. Indeed, at any fixed \(0<g<1\) the \((g,0,0)\)
trajectory in §2 has a strict lower event \(Q_x/\sqrt Q<-2\) at
a regular finite cut. This persists for both zero-level rays as
their positive parameter tends to zero, so both thresholds exceed
that \(g\) eventually. Both are bounded above by one.

Put \(v=g/h(w)\). For \(w\ne1\), there is a solution exactly when
\(0<v<1\). At \(w=1\) we have \(S=0,\ h(1)=1/2\). Here the
constant rule gives \(2/3<v<1\). Thus in \((w,v)\) the full region
of solvable prescribed pairs is homeomorphic to
\[
       \big(\mathbb R\times(0,1)\big)
                  \setminus \big(\{1\}\times(0,2/3]\big).
\]
Its inverse is \(g=v h(w)\), followed by the inverse change to
\(S\). Each sign of \(S\) separately gives an open rectangle with
\(w<1\) or \(w>1\). The full image is open and contractible. Move
\(v\) linearly to \(5/6\) first, then \(w\) linearly to 1.
These paths never enter the deleted segment.

Together with [strict orientation](scale_upper.md), this describes
the stable surface itself in the prescribed coordinates. The
implicit function theorem applies at each regular shot. The
question of detached families at low finite orders remains separate.
