# Upper bound on the initial pressure at a possible contact

Consider regular stable half-lines with unit inward axis slope and
\(0<K<32/729\). Use the [raw coordinates](slope_contact.md)
\[
 g=G(0),\qquad P=G_x(0)+2g(1-g),\qquad
 D=K/(2gP),\qquad S=2(1-g)(P-g)-D.
\]
Write \(X=\partial_P+2(1-g)\partial_D\), varying the pressure at
fixed \((g,S)\). Take \(\Phi\) to be actual minus stable log-volume
velocity at a late cut.

**Computer-assisted theorem.** On both signs of \(S\), over the entire
positive angular range,
\[
              P\ge3/2 \quad\Longrightarrow\quad X\Phi>0.
\]
The same holds on three further ranges. Put
\(H=D+(109/256)g\). Each row suffices independently.

| Minimum \(H\) | Minimum \(P\) |
|---:|---:|
| \(1/4\) | \(1\) |
| \(1/2\) | \(3/4\) |
| \(1\) | \(1/2\) |

Consequently every simultaneous first- and second-derivative zero
would have \(P<3/2\), improving the earlier jet bound \(P<11/4\)
for that search. The theorem does not bound the pressure by \(3/2\)
on all stable solutions. The proof uses interval arithmetic outside Lean.

For each prescribed pair there is at most one solution in the union
of these four regions. Since \(H\) increases with \(P\),
this union cuts out a terminal interval
of the allowed slopes, and every zero there crosses upward by the
[common orientation](halfline_order.md). In particular, define
\(b=g+S/[2(1-g)]\). If \(0<g<1\) and \(b\ge3/2\),
then \(P>b\) by \(D>0\). Thus the
[signed count](slope_degree.md) gives the actual count over **all**
positive angular levels for these pairs. There is one solution when
\(g<\alpha(b/g)\), and zero otherwise, with the same zero-level
threshold \(\alpha\) as there. This covers every \(S\ge3\).
For \(b<3/2\), the theorem allows additional solutions outside this union.

## The region to enclose

By the [vertex and middle warp estimates](contact_interval.md),
the [axis bounds](slope_faces.md) and the
[volume estimate](halfline_order.md#5-a-region-of-existence-and-uniqueness),
a counterexample must satisfy
\[
 0<g\le1/2,\quad 1/2\le P\le11/4,\quad
 0<D\le4,\quad g+D\ge1/128,\quad g^2P<7/128.
\]
Set \(H=D+\beta g\), with \(\beta=109/256\).
The lower bound on \(g+D\) gives \(H\ge\beta/128>1/512\),
and \(H\le4+\beta/2<8\). Use twelve shells with
\[
 n=-2,\ldots,9,\qquad r=2^{-n-1},\qquad 2r\le H\le4r.
\]
For \(n\le0\) impose \(P\ge1/2\), for \(n=1\) impose
\(P\ge3/4\), for \(n=2\) impose \(P\ge1\), and for \(n\ge3\)
impose \(P\ge3/2\). At shared endpoints both boxes include the
endpoint and the lower pressure cutoff is covered by one of them.

Follow the first [sheared chart](contact_interval.md#2-small-initial-warp-with-one-small-axis-jet).
To reduce interval widths, use a separate shear \(a\) and tilt \(d\)
on each shell, with the input
\[
 s=P+dg+a(H-3r),\qquad t=\min(8r,1/4).
\]
The initial box is
\(
 [-1/2,11/2]\times[0,2t]\times[2r,4r]
\)
in \((s,g,H)\). It covers the required region because
\(g\le\min(4r/\beta,1/2)\le2t\), and
\[
 1/2-ar\le s\le11/4+2dt+ar,\qquad
 0\le ar\le1/2,\qquad 0\le2dt\le2.
\]
The last two bounds are checked on every shell using exact dyadics.
The coefficients and the split heuristic are chosen for speed.
No assumed estimate of the location or derivative of the stable
surface is used in a successful test.

## Validated tests

Reconstruct the initial jets as
\(P=s-dg-a(H-3r),\ D=H-\beta g\).
The [checker](interior_geometry.py) passes these polynomials to the
existing degree-28 axis expansion at \(x=5/16\), with the variation
\[
 512\,\delta(s,g,H)=(1+2a(1-g),0,2(1-g)),\qquad
 512\,\delta K=2g[D+2(1-g)P].
\]
Hence \(\delta=X/512\). The state exclusions, polynomial flow,
velocity restriction, bisection of \(m\) and three positive-end
tests are those of [the earlier checker](contact_interval.md#3-tests-and-arithmetic).
Only boxes with \(K<.041<K(3/8)\) can use a cone test.
Other boxes must be excluded or subdivided.

To reach a sign decision earlier the checker also uses the eleven
[incoming tests](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant), with
the same interval transformations to canonical variables as in
the positive-end tests. At any such cut set
\(u=3\log(G/m)+\log(L/(2-2m))\), \(z=3m-1\).
A stable nonconstant shot has \(u<0\). A positive lower bound
rules it out, and otherwise one can restrict \(u\) to nonpositive
values and enclose \(M=-u/z\) before testing the cone. The constant
case cannot occur at \(P\ge3/2\). The angular forcing for the
incoming tests is nonnegative because \(\delta K>0\) on physical
data. The proof of the cone bounds is inherited. Only their application
to the present state and variation boxes is new.

## Replay

Use Python 3.9+ and Clang C++20 with assertions enabled.

~~~sh
python3 -B research/detached/general/interior_geometry.py
~~~

Use `--tile 4` for a single shell or `--source` to inspect the full
translation unit. All twelve initial boxes must pass. Every binary
split verifies both center shifts exactly, and the replay checks
that the cell count is twice the number of accepted leaves minus one
per shell. The numerical limits on work and subdivision are failure
conditions.

| Shell \(n\) | Cells | Positive cones | Exclusions | Steps | Max depth |
|---:|---:|---:|---:|---:|---:|
| -2 | 497 | 0 | 249 | 518 | 22 |
| -1 | 28,659 | 0 | 14,330 | 97,407 | 24 |
| 0 | 42,877 | 0 | 21,439 | 243,501 | 24 |
| 1 | 19,777 | 0 | 9,889 | 133,702 | 22 |
| 2 | 16,539 | 0 | 8,270 | 207,112 | 22 |
| 3 | 8,583 | 0 | 4,292 | 90,214 | 23 |
| 4 | 148,463 | 27,949 | 46,283 | 7,083,667 | 31 |
| 5 | 149,075 | 36,586 | 37,952 | 6,920,465 | 29 |
| 6 | 65,077 | 12,692 | 19,847 | 3,032,615 | 28 |
| 7 | 33,551 | 7,725 | 9,051 | 1,618,515 | 28 |
| 8 | 18,815 | 3,189 | 6,219 | 896,818 | 28 |
| 9 | 2,707 | 298 | 1,056 | 91,854 | 27 |
| All | 534,620 | 88,439 | 178,877 | 20,416,388 | 31 |
