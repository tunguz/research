# Uniform uniqueness near the boundary of the shooting directions

Use the ordered negative-Λ normalization of [the ray theorem](ADS_RAYS.md).
Write \(S_n\) for the order-\(n\) non-affine locus **with** its own
regular affine resonances adjoined. With the first inward slope set
to one, use jets
\[
 g=G(0),\qquad p=G'(0)+2g(1-g),\qquad
 D=G''(0)+2(1-g)(p-g),\qquad K=2gpD.
\]
The shooting direction is
\[
 d=(x,y,z)=\frac{(g,p,D)}{g+p+D}\in\Delta^\circ,\qquad
 \Delta=\{x+y+z=1,\ x,y,z\ge0\}.
\]
Thus a ray specifies \(L=y/x,\ J=2z/y\) in the earlier notation.
The angular constant varies on the ray. Denote the three *open*
edges by A (\(z=0\)), B (\(y=0\)), C (\(x=0\)). Write
\(d_*=(0,1/3,2/3)\), the direction of the affine double end.

## Conclusions

1. **All orders at once.** There is a relatively open neighborhood
   in \(\Delta\) of A, B and all three vertices such that on every
   interior direction there, **each** \(S_n\) has exactly one point.
   The projection to \(d\) is a local analytic diffeomorphism there,
   and \(K\) has no critical point on these parts of \(S_n\).
   Equivalently one compact subinterval of the open C edge suffices
   to contain all possible boundary accumulation directions of
   multiple roots, ramification or angular critical points.
2. **Large orders.** On any compact part of \(\partial\Delta\)
   missing \(d_*\) there is a common neighborhood and a common
   order cutoff above which the same conclusions hold. Thus if the
   orders tend to infinity, the only possible limiting direction
   on the boundary for multiple roots or ramification is \(d_*\).
3. **Consequences for attachment.** Every point found in these
   neighborhoods is on the component containing the resonances.
   Along each of the rays in part 1 the values of \(K\) increase
   strictly with order. Uniqueness here is consistent with the
   [many hits in the interior](ADS_RAY_MULTIPLICITY.md).
   None of the neighborhood widths or cutoffs is numerical.

Part 1 on the open edges A and B uses the computer-assisted
[finite two-axis argument](SIMPLE_RAYS.md). The vertex analysis
and part 2 do not need that computation. All parts rely on the
prior analytic results cited below. These are written deductions,
outside the Lean replay.

## 1. The possible limits

All three jets are uniformly bounded by the
[quarter-interval estimate](TAIL_FACES.md#1-the-finite-domain).
Consequently \(K\to0\) if the directions tend to the boundary.
Pass to a subsequence of constant order or orders tending to infinity.
In both cases the limiting jets cannot all vanish.

* At fixed order, use [compactness at zero](ADS_COMPONENTS.md).
  When both slopes stay simple, all three zero jets would give
  zero initial data for \(G'''=GW\), contrary to interior positivity.
  When the first slope degenerates, the first unit-slope cap
  has exactly one positive jet. When the opposite slope degenerates,
  the first axis is the simple end of an exterior, of type C
  with two positive jets. In the simple-simple case the only
  possibilities with just one first jet positive are the exceptional
  profiles with \(L=0\) in the interior.
* At unbounded order use the
  [limiting cap alternatives](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
  The first cap is either a face cap tending to \(E_+\), the
  double end of direction \(d_*\), or a vertex cap followed by a
  connection from \(A_+\) to \(E_+\). The three jets cannot all
  vanish because \(G=0\) on the entire cap would force the
  Riccati variable to blow up in finite positive time.

We will rule out a sequence of bad directions and corresponding
orders approaching any of the specified boundary points. A bad
direction means two or more distinct points of that order, failure
of regular projection, or a critical point of \(K\). Existence on
every interior ray is already given by [the ray theorem](ADS_RAYS.md).
When considering a pair of solutions use a common subsequence for both.

## 2. The open edges

Near a chosen point of A or B denote the nonzero pair by \((a,b)\)
in the order \((g,p)\) or \((g,D)\). For C use \((p,D)\).
Write \(q=b/a\), \(s=(\text{remaining jet})/a\), so \(K=2a^3qs\).

At fixed \(n\) on A or B the opposite end must be C. The
[finite two-axis classification](SIMPLE_RAYS.md#6-counting-and-continuing-the-roots)
gives exactly one limiting root and an analytic graph \(a=a(q,K)\).
This includes the divided sheet at \(q=1\) on A. The change from
\((q,K)\) to \((q,s)\) is invertible at the edge, since
\(\partial_K s=1/(2a^3q)>0\) there. Thus there is local uniqueness,
regular projection, and \(\partial_s K>0\) at fixed \(q\) for all
nearby positive solutions. Compactness excludes additional roots
escaping the chart.

At unbounded order take any of the three edges, excluding \(d_*\).
The first cap must be of type \(E_+\). The
[face proof](TAIL_FACES.md) gives exactly one such cap at the
limiting ratio and a nonzero radial derivative of its stable test.
The [one-sided matching equation](TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
in \((a,q,K)\) has the form
\[
   F_n=\Phi+\exp(-(n+1)d_0(K))c_n,\qquad
   d_0=\pi\gamma/\omega>0,\qquad c_n\longrightarrow c_\infty>0.
\]
The convergence of the units is in \(C^1\) through \(K=0\), where
the decay rate stays strictly positive. Hence \(F_n\to\Phi\) in
\(C^1\). Substituting \(K=2a^3qs\) leaves the nonzero limiting
\(a\) derivative unchanged at \(s=0\). On a common small box that
derivative keeps strict sign, giving at most one root, with bounded
\(a_s\) there. In particular
\[
             \frac{\partial K}{\partial s}
                  =2qa^3(1+3s\,a_s/a)>0 .
\]
The exact-test coverage in the cited construction rules out
missing roots. This proves both assertions on the open edges.

## 3. All three vertices

Let \(\theta\) be the active jet, that is, the only one with
positive limit. Denote the other two jets, in a suitable order, by
\(a,b\). The possibilities at fixed \(n\) are particularly short.

| Active jet | First slope degenerates | Exceptional simple-simple limit |
|---|---|---|
| \(g\) | every \(n\), type 0 | none |
| \(p\) | \(n\ge1\), type 1 | \(n=0\), simple first warp zero |
| \(D\) | \(n\ge2\), type 2 | \(n=0\) or \(1\), quadratic first warp zero |

Indeed the [node transfer](ADS_ARCS.md#1-the-three-types-and-their-counts)
gives \(n=\alpha+\text{exterior order}\). At each allowed order
there is a [unique simple exterior](EXTERIOR_COUNT.md).
The exceptional profiles have warp orders \((1,2),(2,1)\) for
\(n=0\) and \((2,2)\) for \(n=1\), by
[the exceptional classification](ADS_COMPONENTS.md#4-the-two-exceptional-profiles).
Thus in each entry there is only one possible limiting configuration.

In an exceptional case the matching surface is analytic and
\(K=2\theta ab\) has a nondegenerate saddle at the limit by the
[local sector proof](ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles).
The quadratic term \(2\theta_*\,da\,db\) forces independence of
\(da,db\) on that surface. Thus \(a/\theta,b/\theta\) are local
coordinates too. Positivity selects the regular sector. Away from
the origin the positive hyperbolas are regular levels there.

In a degenerating case use the
[passage coordinates](ADS_PASSAGE.md#the-regular-shooting-variables)
\[
 c_a a\sqrt{\theta/\theta_*}=\epsilon(1+\rho)/2,\qquad
 c_b b\sqrt{\theta/\theta_*}=\epsilon(1-\rho)/2,\qquad
 K=\Omega^2\epsilon^2(1-\rho^2)
\]
for positive constants \(c_a,c_b,\Omega\). In particular prescribing
the shooting direction is **exactly** prescribing
\[
 \rho=\frac{c_a a-c_b b}{c_a a+c_b b},\qquad
 \sigma=\frac{c_a a+c_b b}{\theta}
              =\frac{\sqrt{\theta_*}\epsilon}{\theta^{3/2}}.       \tag{1}
\]
Even if one small factor is arbitrarily smaller than the other,
the estimates below hold uniformly for \(-1<\rho<1\).

The outgoing section coordinate \(z_{\rm out}\) is determined by
one equation. At fixed order this is the
[simple exterior equation](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
At growing orders it is the [vertex equation (12)](TAIL_ZERO.md#the-outgoing-analytic-equation),
using the [unique transverse connection](TAIL_CONNECTION.md).
In both cases the derivative in \(z_{\rm out}\) is bounded away
from zero on a common small interval about its limiting value.
For the latter case, substitute \(j=O(\epsilon)\),
\(h=O(\epsilon^\beta)\) from the passage into the analytic
section equation, with \(\beta>1\). These estimates also hold
after \(\partial_{z_{\rm out}},\partial_\rho,\epsilon\partial_\epsilon\).
The high-order term and its first derivatives are bounded by
\(C(n+1)e^{-c(n+1)}\), uniformly as \(\epsilon\to0\).
Thus the limiting equation has a simple zero, its two end signs
persist, and the nearby zero is unique for every small \(\epsilon\)
and every \(\rho\). Its \(\epsilon\partial_\epsilon\) derivative is bounded.
The finite-order argument is the same without the exponential term.

On the incoming section
\(z_{\rm in}=O(\epsilon^\nu)\), \(\nu=(\sqrt5-1)/2\), with the same
weighted derivatives by the
[mixed boundary estimate](ADS_PASSAGE.md#4-the-passage-estimate)
for \(U(0)=e^{\nu T}z_{\rm in}\). Here \(T=\log(s_0/(M\epsilon))\).
The incoming change from \(\theta\) to \(z_{\rm in}\) has nonzero
derivative through \(\epsilon=0\) by the
[half-line transversality calculation](ADS_PASSAGE.md#transversality-of-the-half-line-data).
Its inverse is analytic there with value \(\theta_*\) at
\(z_{\rm in}=\epsilon=0\) for every \(\rho\).
Consequently on the matched surface
\[
       \theta=\theta_*+O(\epsilon^\nu),\qquad
       \epsilon\partial_\epsilon\theta=O(\epsilon^\nu).
\]
By (1) at fixed \(\rho\) we get
\[
    \partial_{\log\epsilon}\log\sigma
       =1-\tfrac32\epsilon\partial_\epsilon\log\theta>0.
\]
This proves uniqueness and regular projection in the vertex chart.
Also \(\partial_\epsilon K>0\) at fixed \(\rho\). Coverage follows
at fixed order from the passage theorem and at unbounded order
from the three long-profile alternatives. In particular the
latter leave no other transition between the two equilibria.

## 4. Uniformity and attachment

For a given allowed boundary point the sequential exclusions
give a neighborhood working for all orders in part 1. For part 2,
failure of any neighborhood and cutoff would give bad directions
converging to the point with unbounded orders. Take a finite subcover
for a compact collection of points in part 2. The complement
on the boundary of the neighborhood in part 1 is compact and
contained in the open C edge, as claimed.

On any such unique ray the point belongs to the resonance component
because [that component meets every ray](ADS_RAYS.md). For a
non-affine point this also gives attachment after deleting Kerr.
Indeed the analytic solution set is locally path connected by
the local description in the ray theorem. A path
to the first affine point stays on one non-affine component until
that first contact. Finally, the strict ordering of the first hits
on a ray in [the nesting theorem](ADS_RAYS.md) and \(K=2gpD\)
give the strict ordering in part 1.

## 5. Size of the angular gaps along an edge

On any compact subarc of a single open edge missing \(d_*\), shrink
the neighborhood in §2. Let \(a_\infty(q,s)\) be the local root
of the stable test with \(K=2a^3qs\) substituted, and set
\(K_\infty=2a_\infty^3qs\). For \(s>0\) sufficiently small, write
\(K^{\rm ray}_n\) for the angular constant at the unique order-\(n\)
hit. Then, uniformly even as \(s\downarrow0\),
\[
 \frac{K_\infty-K^{\rm ray}_n}{K_\infty}
   =A(q,s)\exp(-(n+1)d_0(K_\infty))(1+o(1)),
 \qquad A=\frac{3c_\infty}{a_\infty\,\partial_a\widehat\Phi}>0.      \tag{2}
\]
Here \(\widehat\Phi\) is the substituted stable test and all
quantities on the right are evaluated at its root. In particular
the coefficient extends continuously and positively to the edge.
This estimate concerns fixed shooting directions. It does not give the
global maximum \(M_n\).

Indeed the mean value theorem in \(a\) applied to the substituted
\(F_n\) gives the displacement of \(a_n\) from \(a_\infty\),
with denominator \(\partial_a\widehat\Phi+o(1)\). Cubing their
ratio gives (2). The coefficient cannot vanish. It is positive by
ordering of the unique hits for consecutive high orders and
convergence to \(a_\infty\). The argument is uniform on finitely
many smaller boxes, with the exponential evaluated at the limiting
root, avoiding an error from replacing the exponent at a moving
root. The constants on overlaps agree by uniqueness of the limits.
