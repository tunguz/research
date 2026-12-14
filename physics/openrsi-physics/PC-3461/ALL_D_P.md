# The projected derivative on the open zero-\(P_0\) face

Use the jets at the regular axis in
[the small-direction reduction](ALL_D.md), writing \(P_0\) for
the axis jet called \(P\) there. The following is a statement
about the limiting stable caps at \(K=0\).

**Theorem.** On the open face \(P_0=0,\ g,D_0>0\), every level of
\[
                      M=4g^2(2g+D_0)
\]
is transverse to the analytic stable test wherever they meet.
Consequently the first row of the table in
[the reduction](ALL_D.md) cannot occur.

In fact \(M\) runs strictly monotonically from 0 to 8 on this face
in the direction from the \(D_0\)-vertex to the \(g\)-vertex.
The face is a regular arc by [the radial theorem](TAIL_FACES.md),
and the limiting values follow from bounded jets with \(g\to0\)
at one end and \((g,D_0)\to(1,0)\) at the other.

The proof uses a modified [face computation](all_d_p.py) and an
[additional test near the vertex](all_d_p_vertex.cpp).
It is computer-assisted and outside Lean.

## 1. The direction

The first row of the reduction gives the direction
\[
       \delta\log g=d,\quad \delta\log D_0=d-1,\qquad
                        d=\frac{D_0}{3(2g+D_0)} .
\]
It annihilates \(\log M\) and is nonzero. After multiplying by
a nonzero scalar in each sector, the tests in the coordinates
\(r,\theta\) of [the face proof](TAIL_FACES.md#1-the-finite-domain)
are as follows.

| Sector | \(r\) | \(\theta\) | \(\alpha=\delta r\) | \(\beta=\delta\theta\) |
|---|---|---|---|---|
| 2 | \(g\) | \(D_0/g\) | \(r/(6+3\theta)\) | \(-1\) |
| 3 | \(D_0\) | \(g/D_0\) | \(1\) | \(-\theta/(r(1-1/(3+6\theta)))\) |

Each sector has \(0<\theta\le1\). In sector 2 the direction
changes the vanishing jet at rate bounded away from zero as
\(\theta\to0\). This makes the relative variation of \(L\)
large near the vertex. We use an additional cone there, and then
remove the effect of moving the outgoing cut in time.

## 2. An additional cone at \(A_+\)

Use time \(t=\sqrt2\,s\), the state \(R,p,L,H\), and the exact
[eigenbasis at the vertex](TAIL_FACES.md#vertex). In particular
\[
 \begin{pmatrix}R\\p\\L\\H\end{pmatrix}
 =\begin{pmatrix}1\\1\\0\\1\end{pmatrix}
    +E\begin{pmatrix}u\\v\\w\\l\end{pmatrix},\qquad
 E=\begin{pmatrix}
 c&\nu&0&1/4\\
 3/2&2\nu-1&1&7/8\\
 0&0&0&1\\
 -c/(1+\nu)&1&1&-5/8
 \end{pmatrix},
 \quad \nu=(\sqrt5-1)/2,\quad c=3/(2(2+\nu)).
\]
Here \(l=L\), and \(c\) in this matrix is a coefficient distinct from
the projection. With \(x=(u,v,w,l)\), the system is
\(x'=\operatorname{diag}(\nu,-1-\nu,-1,1)x+F(x)\) with homogeneous
quadratic \(F\). Consider the smaller block
\[
 |u|\le1/32,\qquad |v|,|w|\le1/4096,\qquad 0<l\le a_l=1/2048
                                                                  \tag{1}
\]
and the cone
\[
   \delta l\ne0,\qquad
   |\delta u|\le|\delta l|,\qquad
                |\delta v|,|\delta w|\le|\delta l|/4.           \tag{2}
\]
We claim this test excludes a stable tangent.

### Local estimates

For any \(x\), let \((a,b,e,f)=Ex,\ Z=(b^2+bf+f^2)/3\).
From (1) of the face proof,
\[
       F(x)=E^{-1}(-a^2+ab-Z/2,\ ab-Z,\ ef,\ -af)^t .
\]
The function named local in the
[vertex checker](all_d_p_vertex.cpp) evaluates this expression
on the four unit vectors and their six pairwise sums.
Subtracting the two diagonal evaluations from each sum gives
the ordinary mixed coefficient. For a term \(b_{jk}x_jx_k\)
use the bounds
\[
 |b_{jk}|r_jr_k,\qquad |b_{jk}|(r_j h_k+h_j r_k)
\]
for the term and its variation divided by \(|\delta l|\),
respectively. Here \(r\) lists the radii in (1) and
\(h=(1,1/4,1/4,1)\). Write \(N_j,C_j\) for the sums for each
component, numbered \(u,v,w,l\).

The checker verifies
\(N_v<(1+\nu)/4096,\ N_w<1/4096\). Hence these two state
faces point inwards. For \(C_H=\sum |E_{4j}|h_j\), the last
variation \(\delta l'=H\delta l+l\delta H\) has growth
\[
 (\log|\delta l|)'\ge H-a_l C_H>.97 .
\]
Also \(\nu+C_u<.97,\ C_v,C_w<1/4\).
These bounds give strict inward pointing on every boundary
of (2), using the negative linear terms on \(v,w\).

Since \(H>.97\), there must be finite exit.
The larger [original block](TAIL_FACES.md#vertex) already
excludes either \(u\)-exit on a stable cap. At \(l=a_l\)
the checker splits \([-1/32,1/32]\) into 32 equal \(u\)-intervals.
On all 20 with \(u\ge-1/128\), stability is excluded by state
estimates alone. The driver uses weak mode and disables block
acceptance. Thus \(u<-1/128\) on a stable exit.

### Changing the time of evaluation

Normalize the variation at exit to \(\delta l=a_l\).
The vector field is tangent to the stable manifold. Subtracting
\(x'/H\) from the variation preserves tangency and gives
\(\widetilde\delta l=0\). Now
\[
 \begin{aligned}
 |\widetilde\delta u|&\ge (\nu/128-N_u)/H-a_l>.004,\\
 |\widetilde\delta v|&\le ((1+\nu)/4096+N_v)/H+a_l/4,\\
 |\widetilde\delta w|&\le (1/4096+N_w)/H+a_l/4 .
 \end{aligned}
\]
The last two upper bounds are both strictly less than a quarter
of the first lower bound. The interval check gives a lower bound
above .00415 and upper bounds below .000773 and .000375.

Thus at \(l=a_l\) it suffices to test the variations
\((1,\eta_1,\eta_2,0)\) with \(|\eta_j|\le1/4\) in the remaining
12 intervals. The [same finite propagation](TAIL_FACES.md#5-propagation-and-subdivision)
verifies every continuation by exclusion or the positive-end
test, with both vertex tests disabled. This proves the claim.
The original exit sections are checked again by the same executable.

## 3. Covering the two open sectors

The [generator](all_d_p.py) checks the hash of
[the underlying face solver](verify_tail_faces.cpp) and changes
its tangent initialization, frame selection and stopping tests.
The power series through the first cut and its tail bounds,
as well as the interior step and tail calculation, are unchanged.

The cover starts on \(r\in[0,1]\) in sector 2 and \(r\in[0,128]\)
in sector 3, sufficient by the first jet bounds of the face proof.
It uses closed subdivisions of \([0,1]\) at all multiples of
\(1/64\) and additionally \(2^{-j}\) for even \(8\le j\le28\).
This gives 150 initial boxes. On a trial where the lower bound
on \(r\) is at most the binary64 literal .001, only exclusion
tests are permitted. Other trials use the projected variation.

**Initial columns.** Let \(a,b\) now denote the midpoints of the
columns enclosing the partials with respect to \(r,\theta\)
computed over the input box. The original state errors already
include the two partial radii times the corresponding input radii.
Use \(\alpha_0,\beta_0\) for the centers of the coefficient
intervals of §1. Take first column \(\alpha_0 a+\beta_0 b\)
and second column \(a\) in sector 2 or \(b\) in sector 3.
For original displacements \(x,y\), the two new coefficients are
\[
              (-y,x+\alpha_0 y),\qquad (x,y-\beta_0 x)
\]
respectively. Use their absolute upper bounds for the radii.
For actual storage, the first column is the center of the
interval derivative \(\alpha\,\partial_r+\beta\,\partial_\theta\).
Charge its difference from \(\alpha_0 a+\beta_0 b\) times
the first radius to the state error and the full derivative radius
to the tangent error. The frame change still uses interval
inversion. Retaining the second direction longer before
orthogonalization helps when the two growing components near
the vertex have distinct rates. No condition on the quality of
the frame enters the proof.

**Relative estimate.** Only sector 3 needs the original vertex
test using \(\delta\log L\). The direct quotient suffices away
from zero. Near zero, as in the
[removable estimate](TAIL_FACES.md#removable-relative-estimates),
one uses \(L(r,0)=0\) and encloses \(L_\theta\) and
\(L_{r\theta}\) on an enlarged interval reaching zero.
When \(L_\theta\) there is bounded below by a positive number,
a bound is
\[
  |\delta\log L|\le
  \frac{\sup |L_{r\theta}|}{\inf L_\theta}+
  \frac{\sup |L_\theta|}{r(1-1/(3+6\theta))\inf L_\theta}.
\]
In the second numerator the original box suffices. The program
uses interval quotients for these terms. It may also keep the
direct bound for the first term when available. Failure to
bound this relative quantity disables that test. The new
angular cone only requires the absolute variation of \(L\).

Every accepted branch uses the original axis bounds, a finite
state exclusion, a positive-equilibrium test, an original vertex
test, or (1)–(2). The double-end test on the \(g=0\) face
is not used. All rejected steps require subdivision or failure.
The cover certified 629,830 axis boxes by initial or propagated
tests, with 44 original vertex tests and 170 angular tests.
It follows that no stable tangent as in §1 exists.

## Replay

The [arithmetic assumptions](TAIL_FACES.md#7-replay-and-rounding)
are unchanged. From the repository root run

```sh
python3 -B all_d_p.py 4
```

The optional argument sets the number of worker threads.
The command checks the additional cone and both sets of exits
before running the two-sector computation.
