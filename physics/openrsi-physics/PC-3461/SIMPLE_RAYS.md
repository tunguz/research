# Two simple axes at zero angular constant

**Computer-assisted proof.** The corrected symbolic tests and all
1,063 interval tasks passed in the completed replay recorded in §7.
The earlier numerical endpoint test was incorrect and its results
are discarded. The claims below concern A–C and B–C. The case of
[two C ends](DETACHED_CONNECTIVITY.md) requires a separate analysis.

Consider the boundary problem of [SIMPLE_ENDS](SIMPLE_ENDS.md),
with \(K=0,\ L>0\) inside, slopes \(1,\beta>0\) and a right
axis of type C. We work modulo translation and positive scaling,
using the [axis jets](TAIL_FACES.md#1-the-finite-domain)
\[
    g=G_L,\qquad P_0=G'_L+2g(1-g),\qquad
    D_0=G''_L+2(1-g)(P_0-g).
\]
The jets at C have \(g=0,\ P_0,D_0>0\) in unit inward slope.
The order counts the interior zeros of \(W=G'''/G\), extended to
the endpoints by the regular equation. At affine data count only
regular resonances, using the order of the divided mode.

**Theorem.** For each integer \(n\ge0\) the complete ordered
boundary list with \(g>0\) is as follows. Each entry gives
**exactly one solution at every value of its parameter**.

| Left axis | Parameter | Sign of the left mode |
|---|---|---|
| A, \(D_0=0\) | \(0<P_0/g<1\) | − |
| A, \(D_0=0\) | \(P_0/g=1\) | affine resonance of order \(n\) |
| A, \(D_0=0\) | \(1<P_0/g<\infty\) | + |
| B, \(P_0=0\) | \(0<D_0/g<\infty\) | − |

The first three rows form one analytic curve, the fourth a second
one. On the non-affine parts the radial direction (multiplying
both positive jets by the same factor) is everywhere transverse
to the C condition. Hence these curves have regular collars at
positive \(K\) with no fixed-\(K\) bifurcations on any compact
part away from the two ends of each curve. Near the resonance
this assertion concerns the additional sheet after affine division.

All non-affine profiles sufficiently close to any one point
in this list, at small positive \(K\), lie on the component
of their sign with Kerr in its closure. At fixed order the
only remaining possible zero-constant limits of components
missing Kerr have **two C axes** and \(L>0\) in the interior.
In particular none are possible for order zero or the negative
sign at order one.

Sections 1–5 give the transversality proof, including a finite
[interval certificate](verify_simple_rays.cpp). Section 6 turns
it into the exact list and attachment assertions. Section 7 gives
the arithmetic and replay details. The interval and analytic arguments are outside Lean.

## 1. The shooting test

Use \(R_0=Q_x,\ d=Q(\log L)_x/2\) and fix the origin by
\[
 x=R_0-\tfrac32 Q(\log(GP))_x,\qquad x_R=2\beta,\quad
 x_L=1\ \text{in A},\quad x_L=-1/2\ \text{in B}.
\]
These formulas follow from the [end equations](ADS_COMPONENTS.md#2-the-possible-limits).
In particular the length is at least one by \(Q_{xx}\ge-2\)
and the unit left slope. The estimates \(0<G\le1\) and
\[
                 g/2+3P_0/16+D_0/48\le1                       \tag{1}
\]
follow from [the maximum test](SIMPLE_ENDS.md#1-the-relative-logarithmic-flux-and-its-zeros)
and [the unit-slope bound](TAIL_FACES.md#1-the-finite-domain).
The latter uses only the first quarter of the interval.
An affine profile in this problem has \(L=1\), by the left
second derivative and uniqueness for \(L\).

For early propagation we use the polynomial coordinates
\[
      R=R_0/(2\sqrt{2Q}),\quad p=(\log(G^3 L))_t,\quad
      L,\quad H=(\log L)_t,\qquad dx/dt=\sqrt{Q/2}
\]
of [TAIL_FACES, (1)](TAIL_FACES.md#1-the-finite-domain).
For \(x>0\) we also have the regular coordinates
\[
 \begin{split}
 X&=2R-p-H/2=x/\sqrt{2Q},\qquad b=1/(2X^2)=Q/x^2,\\
 a&=2R/X=R_0/x,\qquad v=a-3b+1/2,\\
 c&=H/X=2d/x,\qquad z=b(L-1),\qquad g_*=6bG .
 \end{split}                                                     \tag{2}
\]
With a dot for \(dx/dy=Q/x\) the equations are
\[
 \begin{split}
 \dot b&=b(b-\tfrac12+v),\\
 \dot v&=-v+\tfrac23 v^2-cv/2-c^2/4+(1/4-3b/2)c-z
          =g_*-6b^2-4bv,\\
 \dot c&=-2z-bc,\qquad
 \dot z=z(b-\tfrac12+v+c)+bc .
 \end{split}                                                     \tag{3}
\]
See [EXTERIOR_COUNT, §1](EXTERIOR_COUNT.md#1-polynomial-shooting-coordinates)
for derivation and reconstruction.

The test at issue is local at a match. The regular C data give
an analytic hypersurface on an interior section, for instance
at small fixed \(b>0\) near the right end. The section at
\(K=0\) has three coordinates \(v,c,z\). The fields
\(Q,R_0,G,G',G'',W\) there are recovered smoothly up to
translation and positive scale by (2), (3) and differentiation.
The C data have two free unit-slope jets. A variation vanishing
in the section gives only translation and scaling by interior
uniqueness. Fixing the position and nonzero slope of the right
axis eliminates both, and all jet variations then vanish.
This is the [opposite germ argument](ADS_PASSAGE.md#the-section-approached-from-the-opposite-end).
The analytic germ construction there also gives the hypersurface
with \(K\) variable. At \(K=0\) the full interior energy equations
are regular after adjoining \(K\), since \(G,L>0\) there and
\(J=K/(G^3L^2)\). For example at fixed \(b\) the energy determines
\(G\) with coefficient \(6b\ne0\) at \(K=0\), with
\(x=R_0-3Q(\log(GP))_x/2\) now used just as a section variable.
In both axis charts \(K=2gP_0D_0\) is a submersion.

Thus it suffices to exclude a radial variation tangent to a
regular C germ. At any intermediate time the variation is
understood modulo the vector field. A parameter-dependent
time or unit of length at a cut has no effect on the test. We
use two kinds of conclusion in the computation. **OUT** is a
violation of a necessary condition for the reference match.
**HIT** is a violation of a necessary condition for tangency
at any remaining match. Neither requires solving an equality
numerically.

## 2. A terminal bound for the tangent

Write \(T=2\beta\), \(s=T-x,\ \epsilon=s/x,\ A=-a\). When
\(A>0,\ A^2>8b\) we have
\[
 \epsilon\le S=\frac{2b}{A+\sqrt{A^2-8b}},\qquad
        \frac{\beta}{x}\ge\sqrt{A^2-8b}.                        \tag{4}
\]
In fact \(Q_{xx}\le4\) bounds \(Q\) from above by a quadratic
with first zero at distance \(xS\). The slope bound follows
from monotonicity of \(R_0^2-8Q\) while \(R_0<0\), which thus
persists to the end. Conversely Taylor expansion *from* the
end and \(-2\le Q_{xx}\le4\) give
\[
 \epsilon(1-\epsilon)/2\le b\le\epsilon/2+5\epsilon^2/2.         \tag{5}
\]
When \(S<.49,\ b<.124\) one can therefore replace \(S\) by
\(4b/(1+\sqrt{1-8b})\) as upper bound for \(\epsilon\).

Assume now \(b\le.0039,\ A\ge.3099\). Equations (4)–(5) give
\(\epsilon\le3.55 b\), then \(\epsilon\le2.04 b\).
Rescale to \(\beta=1\), so \(s\le.016\). The right jet has
\(P_0\le16/3,\ |G_{xx}(T)|\le48\) by (1). The normalized
second-derivative bounds used in proving (1) give
\[
 G(T-u)\le (16/3+24s)u\quad (0\le u\le s).
\]
Consequently, for \(I=x^{-1}\int_x^T6G\) and
\(B=x^{-2}\int_x^T(y-x)6G(y)\,dy\),
\[
 I\le144b^2,\quad 0\le B\le\epsilon I,\qquad
 b=\epsilon(1-\epsilon)/2+B,\qquad
 v=3\epsilon/2-3b-I .
\]
The bounds at this cut and all later cuts are
\[
 0<g_*\le160 b^2,\qquad |v|\le200 b^2,\qquad -.02\le c\le1.04. \tag{6}
\]
For \(c\) use \(d_x=1-L,\ d(T)=0\), so \(c\ge-2\epsilon\).
For the upper bound use \(z\ge-b\) and the formula for \(g_*\)
in (3), whose right side is strictly negative for \(c\ge1.04\)
within these bounds. Continuation follows since \(b\) decreases
and \(A=1/2-v-3b>.31\) strictly whenever (6) holds.

Set \(Y=G_{xx}\) and introduce
\[
  U=(bx)^2 Y/G=(c^2+2c+4z)/6,\qquad
  N=(bx)^3 W,\qquad J_T=xW/Y.
\]
Here \(J_T\) is a quotient of modes, unrelated to the angular
constant. Differentiating \(U\) using (3) gives the polynomial
for \(N\) in the routine `terminal`. We have
\[
    N=g_* J_T U/6,\qquad
    \dot J_T=(3/2-8b-3v-g_*J_T/6)J_T-10.                         \tag{7}
\]
At the right endpoint \(Y\ne0\) for a non-affine match, since
zero would force the regular linear pair \(Y,W\) to vanish.
The endpoint value of \(J_T\) is \(20/3\). At 6 the derivative
in (7) is strictly negative and at \(15/2\) strictly positive.
Backward continuation keeps
\[
                              6\le J_T\le15/2.
\]
It also proves that \(Y\) has no zero on this terminal interval.

Take variations at fixed \(b\), and let
\[
   M=\max(|\delta v|,3|\delta g_*|,|\delta c|/32).
\]
For a regular right variation,
\[
                         |\delta J_T|\le101M.                   \tag{8}
\]
Here is an estimate proving it. In time \(-\log b\) divide
the dotted equations by \(d_0=1/2-b-v\in[.492,.508]\).
Use the second formula for \(\dot v\) and
\[
 \dot g_*=g_*(-1+2b+4v/3-c/2),\qquad
 \dot c=c(c-1)/2+(2-8b+c)v-4v^2/3+2bc+2g_*-12b^2 .
\]
The logarithmic norm in \(M\) is at most \(1.7\). The
three row bounds are given explicitly in
[`check_terminal`](verify_simple_rays.py), taking each
diagonal entry with its sign and summing absolute off-diagonal
terms with the stated weights. The \(J_T\) variation has
diagonal coefficient at least \(2.8\) and remaining term at most
\(65M\) in absolute value. This variation stays bounded as
\(b\downarrow0\) by analytic right jets and \(Y(T)\ne0\).
Variation of constants from infinity now gives (8), even
with \(65/(2.8-1.7)\) in place of 101.

In `testTerminal` subtract from each propagated tangent its
\(b\) component times the flow divided by \(\dot b\). Test (6),
(7) and the necessary consequence
\[
 \left|\delta N-\frac{J_T}{6}
          (g_*\,\delta U+U\,\delta g_*)\right|
                 \le |g_* U|\cdot101M/6 .                       \tag{9}
\]
The test is homogeneous in the tangent. In particular no
division by \(Y,W\) or the small endpoint factors is needed
in interval arithmetic. We can also divide \(U,N\) together
by any nonzero constant held fixed in the variation.

## 3. Earlier exclusions

The following optional tests save subdivisions and permit
replay on the whole parameter domain. They only exclude
trajectories, so need no derivatives.

* Throughout, \(Q>0,\ 0<G\le1,\ L>0\). Whenever \(p>0\)
  in the early variables, \(8G^3L\le1\). Indeed at the first
  subsequent zero of \(p\), which exists since \(p<0\) near C,
  \(6G+L\le4\) by (1) of TAIL_FACES. This implies the product
  bound, and \(G^3L\) is increasing up to that zero.
* For early \(R<-1\), the argument of (4) gives
  \(2\beta\ge4\sqrt{2Q}\sqrt{R^2-1}\) and
  \(2\beta\le\sqrt{2Q}(X+(|R|-\sqrt{R^2-1})/2)\).
  Thus \((4R+X)R\le9/2\).
* Under (4), \(\frac12-1.5S\le A\le\frac12+4.5S\) by integration.
  Also \(d\ge-s\) and
  \[
   Z=Q(L-1)+R_0d+d^2,\qquad Z_x=6Gd,\qquad Z(T)=0
  \]
  by [the flux identity](SIMPLE_ENDS.md#1-the-relative-logarithmic-flux-and-its-zeros).
  Hence \(Z\le\int_x^T6G(y)(T-y)\,dy=x^2(\epsilon^2+A\epsilon-b)\).
  Rearranging gives
  \[
      c\ge-2S,\qquad
      0<bL\le(\epsilon-c/2+A)(\epsilon+c/2)
                   \le(S-c/2+A)(S+c/2).
  \]
  Both factors must be positive. The two first moments
  of \(6G\) about the ends, divided by \(x^2\), are
  \(\epsilon^2+A\epsilon-b,\ b-\epsilon(1-\epsilon)/2\).
  Both are at least \(I^2/12\) since \(0\le6G\le6\) and
  \(I=1.5\epsilon+A-1/2\). Indeed the minimum puts the full
  density 6 next to that end. Use (5) to bound
  \(\epsilon\) below by \(2b/(1/2+\sqrt{1/4+10b})\).

A further test, `quick`, uses
\[
 D=\sqrt{R_0^2+4Q},\quad h=-R_0/D,\quad E=(R_0+2x)/(3D),
 \quad r_0=(R_0+2d)/D,\quad w=6GQ/D^2,\quad l=QL/D^2 .
\]
The energy gives \((r_0^2+3E^2)/4+w+l=1\). In time
\(dx/d\tau=Q/D\),
\[
 h'=(1-h^2)(1/2-w),\quad E'=w(1/3+hE),\quad
 (\log w)'=-2h(1-w)-(r_0+E)/2 .
\]
The terminal value of \(E\) is 1. Thus \(E>1,\ h>-.333\)
excludes a match, since \(w<1/4\) keeps \(h\) increasing,
and \(E'\) is positive just above 1, blocking a limit at 1.

Start at \(h\ge-.3201,\ E\ge0,\ w\le.191,\ E<1\).
Use \(e\) as a fixed initial lower bound for \(E\). In
steps of length \(1/8\), let \(d_1\) be a current lower
bound for \(h\), and \(W_0,E_0\) upper bounds for \(w,E\).
Stop without a conclusion if \(W_0>.241\) or \(E_0\ge1\).
Throughout the step \(w\le W_1=1.25W_0<1/2\), by
\((\log w)'\le1.641\). In fact \(h\) then increases, and
so does \(E\) until 1, which it cannot cross in a match.
These estimates close by continuation. By the energy
\(-(r_0+E)/2\le1-e/2-3e^2/8\). Put
\[
 \lambda=2d_1(1-{\bf1}_{d_1>0}W_1)-1+e/2+3e^2/8.
\]
Then \((\log w)'\le-\lambda\). If \(\lambda>0\), this
persists forever, and \(\lambda(1-E_0)>1.334 W_0\)
excludes the terminal value by \(E'\le4w/3\).
Otherwise we can advance by the following safe assignments,
also valid for positive \(\lambda\) without exclusion,
\[
 \begin{split}
 V&=W_0/(1+\lambda/8),\qquad
 k=(.5-W_1)(1+\min(d_1,0))/8,\\
 E_0&\gets E_0+1.334\max(W_0,V)/8,\qquad
 W_0\gets V,\qquad d_1\gets d_1+(1-d_1)k/(1+k).
 \end{split}
\]
Use \(\exp(-s)\le1/(1+s)\) for \(s>-1\) on \(w\) and
\(1-h\), respectively. The [symbolic checks](verify_simple_rays.py)
include these compact variables.

## 4. Arbitrarily long passages

A direct finite integration need not reach the terminal
region in bounded time. The certificate covers two passages
with unbounded time and propagates a whole cone of variations
out of each.

### The vertex \(A_+\)

We use exactly the early-coordinate block, eigenmatrix and cone
in [TAIL_FACES, §2](TAIL_FACES.md#vertex). The inward estimates
and cone argument there use only the local field, \(G\le1\)
and positivity of \(L\). Thus a match entering that block must
leave through \(u=-1/32\) or \(l=1/2048\) with
\[
          \delta u=1,\quad |\delta v|,|\delta w|\le1/16,
                  \quad |\delta l|\le2l
\]
after rescaling the variation, provided it entered in this cone.
Both entire exit faces and cones are propagated by `EdgeTask`
without another vertex test. As in that proof the variations
are evaluated at the exit time of the reference trajectory.

### The region near \(E_+\)

In the \(b\) chart let \(m=L-1=z/b\) and write
\[
 S_b(m,c)^2=2b(m+c/4)^2+(1-b/8)c^2,\qquad S=S_b(m,c).
\]
Use the block
\[
             7/16\le b\le9/16,\qquad |v|\le1/64,\quad S\le1/80
\]
and the following cone, up to overall sign,
\[
 B=\delta b>0,\qquad |V|=|\delta v|\le(5/32)B,\qquad
          S_b(\delta m,\delta c)\le10.1 S B .                 \tag{10}
\]
Here \(S>0\) along each non-affine match. Indeed \(S=0\)
forces \(L=1,\ d=0\), hence \(Y=0\) throughout.

To verify the block and cone, \(\dot m=c+mc,\ \dot c=-2bm-bc\).
For fixed \(b\) the linear part has norm rate \(-b/2\) in
\(S_b\). If \(T_b\) is the Gram matrix, the eigenvalues of
\(T_b^{-1}(b\,\partial_b T_b)\) are \(1,-b/(8-b)\).
Thus the contribution from change of \(b\) to the logarithmic
rate of a norm, or the difference of such contributions for
two vectors, is bounded by \(.54|b-1/2+v|\).
The elementary bounds used below are
\[
 \begin{split}
 |m|&\le1.11S,\quad |c|\le1.04S,\quad |mc|\le.70 S^2,\\
 |2m+c|&\le2.21S,\qquad |-bm+(1/4-3b/2)c|\le.72 S .
 \end{split}
\]
The last two follow by the dual norm. For the product, compare
\(S^2=2bm^2+bmc+c^2\) with \((2\sqrt{2b}-b)|mc|\).
The nonlinear vector \((mc,0)\) has norm at most \(.75 S^2\)
and its differential has operator norm at most \(1.37 S\).
For the latter, in \((\sqrt{2b}m,c)\) coordinates compare the
symmetric product with the Euclidean norms using the lower
Gram eigenvalue \(1-\sqrt{b/8}\).

The \(S\) and \(|v|\) faces point strictly inward by (3).
In (10),
\[
 \dot B/B=2b-\tfrac12+v+bV/B>.291.
\]
The upper rate of \(U=S_b(\delta m,\delta c)/(SB)\) satisfies
\[
 \dot U\le\big[.54(1/16+1/64)+(.75+1.37)/80-.291\big]U+2.21.
\]
The last term bounds the forcing \((0,-(2m+c)B)\).
This is negative at \(U=10.1\). Similarly for
\(u=|V|/B\), its upper derivative is bounded by
\[
 (-1-.291+4|v|/3+|c|/2)u
       +|m|+3|c|/2+(.72+(|v|+|c|)/2)\,10.1 S ,
\]
strictly negative at \(u=5/32\). The rational checks for all
these bounds are in [`check_cylinder`](verify_simple_rays.py).

On the upper \(b\) face, \(p/X=3(b-.5)+v-c/2>0\).
The lower estimate for \(g_*\) from (3) gives
\((g_* /(3b))^3(1+m)>1\), contradicting §3. Since \(b\to0\)
at a match, every visit with variation in (10) therefore
ends at \(b=7/16\) with the same cone. Put
\(k_0=\max(|c|,2|z|)\) at exit. We have \(0<k_0\le1/64\),
\(S/k_0\le1.63\) by the quadratic form, and
\[
              \max(|\delta c|,2|\delta z|)\le20 k_0 B .
\]
The last assertion uses \(\delta z=mB+b\delta m\).
This gives the third of the finite tests in the next section.

## 5. The finite tests

Use the triples \((b,v,k_0)\) and tangent bounds below. In
each row \(\delta b=1\) after rescaling, and
\(\max(|\delta c|,2|\delta z|)\le C k_0\), where
\(k_0=\max(|c|,2|z|)>0\).

| Test | \(b\) | \(|v|\le\) | \(k_0\le\) | \(|\delta v|\le\) | \(C\) |
|---|---|---:|---:|---:|---:|
| 0 | \(3/8\pm1/64\) | \(1/16\) | \(1/8\) | \(1/4\) | 4 |
| 1 | \(7/16\pm1/128\) | \(1/32\) | \(1/32\) | \(1/4\) | 9 |
| 2 | \(7/16\) | \(1/64\) | \(1/64\) | \(5/32\) | 20 |

For each row the class `Gate` certifies OUT or HIT by
propagating (3) to §2. It replaces \(c,z\) by \(c/k,z/k\)
for fixed signed \(k=\pm k_0\) chosen so that one of these
coordinates is \(1\) or \(1/2\), respectively. The other
lies in \([-1/2,1/2]\) or \([-1,1]\) respectively. It
propagates the full box for \(k\), using the polynomial
extension of the equations at zero. The variations are
divided by this same **constant** \(k\). Neither the choice
of signed maximum nor a time of crossing is differentiated.
The scaled terminal test divides \(U,N\) by \(k\) as well.
Once these separate certificates hold we can stop in either
of the first two rows, or upon entering the block and cone
of §4 giving the third row on exit.

At a left axis the two positive jets in the order
\((g,P_0)\) or \((g,D_0)\) are \((r,r\theta)\) or
\((r\theta,r)\), \(0<\theta\le1\). These are sector pairs
0, 1, 2, 3 in that order. We cover \(r\) from zero up to
\(1,8,1,64\), respectively, by (1) and \(g\le1\).
The propagated tangent is \(\partial_r\) at fixed \(\theta\).
The [initial series](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
gives the variables on a short cut with the two first
derivatives and mixed partial. For small \(\theta\), the
removable estimate there gives \(L,\partial_r L\) as
\(\theta\) times averages of
\(L_\theta,L_{r\theta}\). In particular `fromJet` bounds
\(|\partial_r\log L|\) at arbitrarily small positive
\(\theta\) when \(L_\theta\) is bounded below. Later the
bound increases by at most the integral of \(|\delta H|\).
It is used only at the vertex test.

For A near \(\theta=1\), `affineInput` goes directly from
the axis series to (3) with \(k=\theta-1\). The converted
\(c,z\) vanish for all \(r\) on \(\theta=1\). Indeed
\(G\) is affine by the jet equation and \(L=1\), or use
the formulas at the cut and continuity at \(r=0\).
The same average argument as before, now from 1, encloses
\(c/k,z/k\) and their \(r\)-derivatives. This test is
applied only to the claim at \(\theta\ne1\), so the interval
proof can include the limit without imposing tangency tests
on the undivided affine family.

The ordinary early flow `start` stops by exclusion, vertex
entrance or transfer to the \(b\) chart. The flow `run` in
this chart stops by exclusion, the terminal tangent test,
one of the first two rows, or (10). The vertex exits are
verified by the same propagation with vertex entrance
disabled. The code checks the whole domain, with interval
subdivision whenever the tests do not decide a box. The step
limits and width or depth cutoffs are only reasons to retry
a smaller box or fail certification. The successful replay in §7 supplies
the finite tests needed for radial transversality in §§1–4.

## 6. Counting and continuing the roots

We include the details of the compactness argument since a
transversality certificate alone does not give a count.

### Local continuation

At a non-affine match, use \(q=P_0/g\) in A or \(q=D_0/g\)
in B. By the implicit function theorem on the section in §1,
the full solution near this point is an analytic graph in
\((q,K)\). We can use the two nonvanishing jets as coordinates
at fixed \(K\), recovering the third by \(K=2gP_0D_0\).
For small \(K>0\) the resulting match is positive and regular.
In fact the right vanishing warp value becomes positive with
positive inward derivative, and the left warp value stays
positive. The simple zeros of \(Q\) persist. The endpoint
\(P_0\)'s are positive and an interior zero of \(P\) would
give \(K=-GQ(P')^2\le0\) by the expanded constant formula.
The order persists by simplicity and nonzero endpoint mode
values. Thus every such boundary solution is a limit of
positive profiles. The signs in the table follow from
[SIMPLE_ENDS, §2](SIMPLE_ENDS.md#2-transfer-to-the-geometric-mode).

The case A with \(q=1\) is affine and has
\[
    G(x)=g-g(1-2g)(x-1),\qquad
    T-1=1/(1-2g),\qquad t=-g/(2-3g),\qquad 0<g<1/2 .
\]
Here \(t\) is the tilt on rescaling to \([-1,1]\). There
is precisely one regular mode of order \(n\) along these
data, at \(t=-t_n\) by the [spectral description](BIFURCATION.md#4-the-admissible-part-of-each-curve).
Indeed the endpoint warp value is zero, so this is exactly
the threshold equality in that description. The analytic
implicit proof in [BIFURCATION, §§2–3](BIFURCATION.md)
works unchanged at the threshold. It only requires
\(Q/(1-x^2)>0\) in the normalized coordinate and uses
\(G'''=\epsilon Gw\), regular through the right endpoint.
The same compactness of normalized modes proves exhaustion
for fixed order. On the resonance curve the derivative of
the right warp value in \(t\) is strictly positive there.
Indeed \(G_R=(1-b_n(t))/3+b_n(t)t\), where \(b_n(t)>0\)
has nonpositive derivative for negative \(t\) by the
spectral comparison. Since \(K=2g_R P_{0,R}D_{0,R}\)
with both remaining factors positive, \((K,\epsilon)\)
are local coordinates on the additional sheet. When
\(K=0\), \(D_0=0\) at the left and
\[
        W_L=-(10/3)G''_L=(20/3)(1-g)g(q-1)
\]
in unit left slope. The interval normalization multiplies
this by a smooth positive factor. Thus \(q\) varies with
nonzero derivative there, giving \((K,q)\) coordinates
on the divided sheet. The same positivity check applies
for \(K>0\).

### No escape over compact parameter intervals

Fix \(n\). For any closed bounded interval of positive
\(q\), in either face the space of boundary solutions over
it, with just the indicated affine point allowed, is compact.
Indeed for a given sequence approximate each member by a
positive profile at arbitrarily small \(K>0\) as just proved,
preserving any required accuracy in slopes, jets and
profiles. We may therefore apply the fixed-order
[compactness and rescaling theorem](ADS_COMPONENTS.md)
to a diagonal sequence in the normalized interval.
The smaller-to-larger slope ratio cannot tend to zero
with the *right* slope degenerating. In the left unit
normalization the length \(h\ge1\) gives
\(\beta=(h+1)/2\) in A and \(\beta=(h-1/2)/2\) in B.
If the left slope degenerates, only a single positive
unit jet survives there, by
[the three half-line limits](ADS_COMPONENTS.md#9-uniqueness-on-the-half-line).
That contradicts the ratio bound and (1).

Thus both ends are simple, with smooth convergence in
axis jets. All three jets cannot vanish at either end by
the regular linear equations and positivity in the interior.
Both indicated jets on the left stay positive. In particular
the exceptional \(L=0\) cases are impossible, since neither
has a positive endpoint warp value. The right warp value
remains zero and the only possibility is C. The normalized
regular modes converge through both ends, so the order
persists, including at an affine limit. This proves compactness.
The graph property and compactness show the number of roots
is finite and locally constant in \(q\) on the whole positive
line in each face. This also proves uniformity of local
collars over compact parameter intervals by taking finite
subcovers and using uniqueness on overlaps. In A the count
is already determined by \(q=1\).

### The count at the end \(q\downarrow0\)

For both A and B, at this end the same compactness argument
leaves only degeneration of the left slope with the pure
\(g\) jet. If the slopes stayed comparable, the left jet
would be pure \(g>0\), since triple vanishing is excluded.
This would force \(L=0\) in the interior by
[the pure-jet equations](ADS_PASSAGE.md#the-regular-shooting-variables),
incompatible with a positive endpoint warp value.
In the degenerating case \(g\to1\), the half-line type is
0 and the exterior has order \(n\) by
[the transfer rule](ADS_ARCS.md#1-the-three-types-and-their-counts).
There is only one such exterior and it is simple by
[EXTERIOR_COUNT](EXTERIOR_COUNT.md).

Use the [passage chart at this exterior](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
The small factors here are \(P_0,D_0\). The two closed sides
\(\rho=\pm1\) of that chart give precisely A and B, one
each. To see this, their exact linear coordinates are positive
multiples of \(P_0\sqrt g,D_0\sqrt g\), in some order,
and are \(\epsilon(1\pm\rho)/2\). The unique small root
extends to both sides, by the same uniform implicit estimates.
For each fixed sufficiently small \(\epsilon>0\) these
points give simple ends by finite propagation and the
regular jets. Equivalently take limits from \(|\rho|<1\)
at this \(\epsilon\), where the slopes are comparable, the
two indicated left jets stay positive and the interior is
in the positive-\(L\) case. Conversely the coverage result
for positive profiles applies to any sequence of boundary
solutions tending to this degeneration. To justify this
last use of the closed sides, approximate each by positive
profiles, choosing the jet errors small compared with the
nonzero small jet. On the left the coordinates
\(\epsilon,\rho\) are continuous functions of those jets
for \(\epsilon>0\). For all sufficiently far members every
sufficiently close such approximation must be in this chart,
since otherwise choosing a diagonal sequence would
contradict positive coverage at this unique pair of limits.
At each of these members take the approximation error to
zero and use continuity of the chart at fixed positive
\(\epsilon\).

At either side \(q=C\epsilon g^{-3/2}\), \(C>0\). We have
\(g\to1,\ \epsilon\partial_\epsilon g\to0\) from the
[incoming estimates](ADS_PASSAGE.md#4-the-passage-estimate).
Hence exactly one root occurs for each small \(q>0\).
Local constancy now proves the entire table.

### Attachment

In A follow the compact segment of the graph to \(q=1\),
using the divided chart there. For any sufficiently small
fixed \(K>0\) the segment deforms to a regular interval
ending at a Kerr resonance. One can stop at the moving
zero of the amplitude by local uniqueness. In B follow a
compact segment to small fixed \(q\) in the passage chart.
There the positive fixed-level arc is on every link of
this sign between the Kerr attachments by
[SLOPE_ARCS, §3](SLOPE_ARCS.md#3-connection-to-kerr).
The positive collar at the chosen boundary point lies
in that chart by continuity at fixed \(\epsilon>0\).
Thus in either case all nearby positive solutions of
the indicated order and sign are on the attached component.

At a fixed order unbounded ratios have already been dealt
with by the same passage theorem, and both exceptional
\(L=0\) sectors by [ADS_COMPONENTS, §6](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors).
Reversing the axis order as needed leaves only C to C.
The exclusions at order zero and negative order one follow
from [SIMPLE_ENDS](SIMPLE_ENDS.md).

## 7. Arithmetic and replay

Run the commands below in this folder. The first two need
Python and SymPy. The last command accepts a worker count
from 1 through 64.

~~~sh
python3 -B verify_face_identities.py
python3 -B verify_simple_rays.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread verify_simple_rays.cpp -o /tmp/pc3461-simple
/tmp/pc3461-simple 20
~~~

Use assertions, IEEE binary64, nearest rounding, gradual
underflow, correctly rounded square root, without excess
precision, reassociation or contraction. The program includes
the [face verifier](verify_tail_faces.cpp) as a library.
It uses the same floating point environment checks, interval
type, dyadic regular series and degree-13 flow proof as in
[TAIL_FACES, §§4–5, 7](TAIL_FACES.md#7-replay-and-rounding).

* Each `Band` consists of a center plus a sum of generators
  with coefficients independently in \([-1,1]\). The state and
  tangent bands are independent enclosures. For a step the
  input basis in the shared Taylor code is the identity.
  The state deviation radii are sums of absolute generator
  entries. The tangent bounds include the absolute center.
  The computed central derivative acts on all generators
  and the tangent center, with separate new coordinate boxes
  enclosing state and tangent errors.
* For (3) `integrate` uses the same coefficient recurrence
  and majorant rule as `advance` with the new quadratic
  polynomial after scaling. With \(c=kC,z=kZ\) its last
  two right sides become \(-2Z-bC,\ Z(b-.5+v+kC)+bC\).
  Use the center of the interval for \(k\), enclosing the
  coefficient discrepancies in the state and tangent errors
  term by term. In particular, for interval radius \(r_k\)
  around \(k_c\), the square discrepancy is bounded by
  \(r_k(2|k_c|+r_k)\). Tail majorants use an upper bound for
  \(|k|\). There is no \(k\) variation in the directional
  derivative. Degree truncations alone cannot certify a step.
* `mapBand` uses the interval Jacobian on the full state
  band, applied to individual generators and, for the
  tangent, its center. This is sufficient by the mean
  value formula. `linearForm` keeps correlations of linear
  combinations when evaluating (2) and the vertex test.
  `sixG` optionally uses the Taylor expansion of the
  quadratic energy with absolute quadratic remainder.
* `splitBand` halves one generator and includes the shift
  error at both centers. For compression `recombine` chooses
  a coefficient vector \(a\) and a pivot \(i\). Replace each
  generator \(v\) by \(v_i a\) plus the interval remainder
  \(v-v_i a\). Combine the first terms using
  \(\sum |v_i|\) and enclose all remainders in a coordinate
  box. `focus` can divide the tangent by its first component
  if this stays away from zero. For each ratio \(v_j/v_0\)
  subtract an approximate ratio \(a\), bounding
  \(v_j-av_0\) on the band before dividing by the lower
  bound on \(|v_0|\). The relative logarithmic derivative
  used for vertex entrances is only used before this change.
* The rounding allowances `up`, `wide` and `roundbound`
  are those in the shared proof. The longest new positive
  generator sums use fewer than 4096 terms. Even starting
  with 10 columns, each of at most 140 early and 360 later
  steps adds four, each split up to depth 151 adds four
  on the current path in either chart, and conversion adds
  four. Compression only reduces this bound. The allowance
  \(2^{-38}\) in `wide` covers the sum errors. For the
  four-entry matrix products `act` adds another \(2^{-38}\)
  times the absolute matrix acting on the total input bounds,
  covering all the short dot products. The auxiliary additive
  allowance \(2^{-900}\) covers rounding of subnormal terms
  including halving generators. Width and step limits keep
  the data small. More explicitly, `start` and `run` continue
  a step only for coordinate radii at most .044 and .016,
  respectively. For the early Taylor steps, denominators
  in the initial series and changes of variables are tested
  by the interval operations. In `run` the tangent modulus
  is limited to \(10^{25}\) before stepping, so even
  \(4096\cdot 10^{25}\cdot 2^{20}\) times a subnormal error
  is smaller than \(2^{-900}\). Strict auxiliary tests have
  slack, for instance .156 inside \(5/32\), 10.09 inside
  10.1, the terminal cut .0039 inside \(1/256\) and
  \(A\ge.31\) inside \(A\ge.3099\).
* The six finite tests cover both orientations for each
  row of §5. The 129 exit tasks cover the whole negative
  face of the vertex block and 128 dyadic intervals for
  the other face. For each of the four jet pairs the initial
  angular partition has 232 dyadic intervals covering
  \([0,1]\). Axis bisections check exact center displacements
  and half-widths. `verify` requires all 1063 tasks to
  succeed. Scheduling uses an atomic index, with each
  task writing only its own result.

On 12 December 2026 the replay above exited with status 0 on arm64
with Apple Clang 21.0.0. The two Python checks also passed. The
completed run visited 1,014,606 gate boxes, accepted 838 A+ exit
boxes, and recorded 309 vertex entrances in 1,666,359,766 trial
steps. All four pairs covered 232 sectors each.

| Pair | Axis boxes visited | Propagated | Direct tangent tests |
|---|---:|---:|---:|
| 0 | 560,882 | 280,557 | 43,842 |
| 1 | 662,438 | 330,700 | 48,564 |
| 2 | 383,456 | 191,844 | 26,929 |
| 3 | 3,556,976 | 1,773,203 | 73,038 |

The checked source files had the following SHA-256 digests.

~~~text
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
27589d508f935f2eb8c706b3697922e792a97d231cf62f599ba3f6a82b1f046b  verify_simple_rays.py
3a9e5c49cb6730273a1b14cea2269d474e67cfe7949ae49bb5b199f7f8038b57  verify_face_identities.py
~~~

The coverage and success tests determine acceptance. Subdivision
counts may vary. No approximate root locations enter the proof.
