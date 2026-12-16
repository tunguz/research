# Rigorous exclusion on eight order-zero slabs

Use the [ordered negative-Λ coordinates](README.md) with \(c=1\).
For every order-zero solution with **either** marked axis in the
following region, the solution is attached to Kerr and the angular
constant has no critical point there. Each row includes all
\(q_{\min}\le q<1\), all possible \(w=p+D\), and all possible
\(K=2gq(1-q)w^2>0\). The rows overlap at their endpoints.

| \(128g\) | \(128q_{\min}\) |
|---|---:|
| [2,8] | 86 |
| [8,16] | 80 |
| [16,24] | 72 |
| [24,32] | 56 |
| [32,40] | 48 |
| [40,48] | 32 |
| [48,56] | 24 |
| [56,64] | 16 |

The union has area \(4796/16384\) in the \((g,q)\) unit square.
This measures parameter coverage only. It says nothing about the
fraction of solutions or components inside it.

This is a computer-assisted argument outside Lean. It leaves
uncovered lower \(q\) and the two remaining ranges of \(g\).
The result concerns membership in a component with Kerr in its
closure. It gives no count of solutions at prescribed \(K\).

## Why two directions suffice here

Use the [analytic shot](../../UNIFORM_SHOT.md) \(F=I-1\).
The [interval verifier](zero_interval.cpp) checks every candidate in
the table. It proves \(d_0=D-2(1-g)(p-g)>0\) there at all matches
and \(dF\ne0\) in **each** of these directions.

1. The radial direction \(w\partial_w/16\), at fixed \(g,q\).
2. The fixed-\(K\) direction
   \((g-3/14)U+(q-4/11)V\) of the [directional test](README.md).

The second conclusion rules out angular critical points immediately.
For the first, suppose a detached component meets one row at fixed
\(g\). Its slice at this \(g\) is compact by
[fixed-warp properness](../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed).
In particular \(q\) attains a maximum **strictly below 1** on the
slice. This maximum still lies in the row. Since \(F_w\ne0\) there,
the implicit function theorem gives solutions on the same component
at the same \(g\) with larger \(q\), a contradiction. This argument
requires no global graph, parity count or lower bound on \(K\).
Reversal preserves both attachment and the submersion property as
explained in the [one-end argument](README.md#only-one-end-needs-to-pass-the-test).

There is one further consequence. Over this connected union the
number of completed order-zero matches at prescribed \((g,q)\)
is a **constant positive odd integer**. Indeed
[fixed-warp properness and parity](../../AXIS_PARITY.md)
apply to the projection onto \((g,q)\), equivalent to \((g,J)\).
All these matches are simple in \(w\). Local analytic continuation
and properness therefore make their finite number locally constant,
and the parity counts ordinary crossings here. This also describes
the matches by globally ordered graphs on the union, by sorting
their \(w\) values. The [single-ray proof](zero_interval_unique.md)
determines that integer to be one and shows strict angular decrease
along the projected direction.

## A right-end test well before the standard return section

Use the polynomial flow (6) of [the shooting proof](../../UNIFORM_SHOT.md)
in \(s\), \(dx/ds=\sqrt Q\). Write
\[
 (G,A,r,u,v)=(G,\sqrt Q\,G_x,Q_x/\sqrt Q,QG_{xx},-Q^{3/2}W).
\]
No amplitude division is used here. The equations are
\[
 G'=A,\quad A'=rA/2+u,\quad r'=6G-2-r^2/2,\quad
 u'=ru-Gv,\quad v'=10u-3rv/2 .
\]
At order zero with \(d_0>0\) one must have \(v>0\) throughout.
At \(r=-b\le-3\), \(r'<0\) persists to the right axis since \(G<1\).
Set \(t=b^{-2},\ C=6G-2,\ H=1-2Ct,\ a=-bA,\ d=b^2u,\ h=bv/u\).
In the right inward normalization equation (4) there gives
\[
 H G_t=a,\quad H a_t=Ca+d,\quad H d_t=(2C+Gh)d,\quad
 tH h_t=-10-3h+tCh-tGh^2,\qquad h(0)=-10/3 .
\]
Starting at zero, \(h\in[-6,-2]\) for \(t\le1/9\) and
\(h\in[-4,-3]\) for \(t\le1/16\). Substitution gives inward
pointing derivatives on each pair of barriers. At the lower barrier
\(-4\) the numerator is \(2+(8-40G)t>0\) since \(G<1\).
Thus \(d\) cannot vanish on either segment and \(u<0\). These are
necessary conditions on each solution even when a trial box contains
many singular shots.

**Tangent bound.** Suppose \(b\ge4,\ |a|<2,\ |d|<3\) at a cut.
At fixed \(b\), any variation tangent to a regular right cap satisfies
\[
 |\delta h|\le12 Z,\qquad
 Z=\max(|\delta G|,|\delta a|/8,|\delta d|/20).                 \tag{1}
\]
Here is a proof. On the remaining segment \(0<t\le t_0\le1/16\),
\(H\ge1/2,\ |2C+Gh|\le5\). Integrating back towards zero gives
\[
 |d|\le3e^{10/16}<6,\qquad |a|\le(2+12/16)e^{8/16}<4.54.
\]
The sharper first estimate \(3e^{10/16}<5.61\) gives
\((2+2(5.61)/16)e^{8/16}<4.5\) for the second.

Use \(y=-\log t\), increasing towards the right axis.
The coefficients of \(\delta h,\delta G\) in the variation of
\(h_y\) are respectively
\[
 \alpha=(3-tC+2tGh)/H,\qquad
 \beta=t(120+30h+h^2+4th^2)/H^2 .
\]
We have \(\alpha\ge5/2,\ 0\le\beta\le43t/H^2\).
For \(G\le1/2\) use \(H\ge7/8\), and for \(G\ge1/2\) use
\(\alpha\ge3\) from \(5C+2Gh\ge0\). Thus
\(\alpha-|\beta|/12>2\) throughout.

At \(|\delta h|=12 Z\), the upper right derivative of \(Z\)
is at most \(1.85 Z\). Indeed the three absolute row bounds
after division by the weights and by \(Z\) are at most
\[
 \frac{16+12(4.5)/4}{16},\qquad
 \frac{54+72+2(4\cdot8+20)}{16\cdot8},\qquad
 \frac{108+90+2(5\cdot20+6\cdot12)}{16\cdot20}.
\]
These follow by varying the three right-end equations and using
\(|\delta H|=12t|\delta G|\).
Consequently \(|\delta h|>12Z\) would persist forward and
\(|\delta h|\) would grow at least like \(e^{2y}\), contrary to
boundedness at a regular cap. This proves (1).

The code evolves a directional variation at fixed \(s\). Add
\(-\delta r/r'\) times the vector field to evaluate it at fixed
\(b\). The decisive strict inequality is
\[
                  b\,\delta v-h\,\delta u+12|u| Z<0 .
\]
It contradicts (1) since \(b\,\delta v-h\,\delta u=u\,\delta h\).
If \(dF\) vanished on this direction, the right jet obtained by
analytic inversion at \(r=-32\) would agree to first order in all
five coordinates. Indeed the first three independent data are
matched by the inverse construction and the remaining mode angle
would agree to first order. The regular right variation would then
agree at the tested section too by uniqueness of the variational
equations and transverse section crossings. This justifies using
the earlier cut without assuming a new analytic inverse there.

## Cover and arithmetic

The [upper order-zero bound](../../FINITE_PROGRESS.md) gives
\(K\le K_0<0.02777\). The [energy](../../FIXED_AXIS.md#2-locating-the-high-orders) and [jet estimates](../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
\(8g^2p\le1,\ g/2+3p/16+D/48\le1\) imply \(w\le48\).
The code covers the closed boxes in the table up to \(q=1\),
\(0\le w\le48\), discarding only violations of these necessary
bounds, \(0<G<1\), \(v>0\), or the terminal conditions.
Every remaining leaf must pass the tangent test. The input boxes
are dyadic. Recursive bisection takes place below depth 30, so all
midpoints are exactly representable. The two passes are independent.

**Start.** Use the [divided jet contraction](../../SHOT_EXAMPLES.md#initial-series)
to bound tails, multiplying the last two variables back by \(d_0\).
For clarity the following larger disks cover the new inputs.
On both disks use weights \((3/4,8,2,10)\) for
\((G,a,\tilde d,\tilde e)\) in the notation of that proof.
Take radius \(\rho=1/128\) in \(t\) for degree 12, \(1/256\) for
degree 22. Allow complex linear input perturbations in the tested
direction of radius \(1/32,1/256\), respectively. Use the straight complex line
in \((g,a_0,d_0)\) with the computed tangent. It has the required
first derivative regardless of higher derivatives of the substitution
from \((g,q,w)\). The initial checks in the code then give
\[
 |g|<.55,\qquad (|a_0|,|d_0|)<(1,2)\ \text{or}\ (7,52).
\]
For \(D_*=2,52\) respectively, \(|C|\le6.5\),
\(B=(1-13\rho)^{-1}\) bounds \(|1/H|\).
The numerator bounds and Lipschitz bounds are
\[
 M=(8,52+2D_*,33.5,20+195\rho),\quad
 L=(8,88+2D_*,59,20+330\rho).
\]
For \(\ell=(\rho,\rho,\rho,1/3)\), direct substitution gives
\((.55,1\text{ or }7,1,0)_i+\ell_i BM_i\) strictly below the weights,
and likewise \(\ell_i(B L_i+9\rho B^2 M_i)\). This proves the
holomorphic contraction. For the physical variables at \(t=1/1024\),
the largest tail bound is
\(10D_* (t/\rho)^{m+1}/(1-t/\rho)\), below \(2^{-34}\) for
\(m=12\) and \(2^{-32}\) for \(m=22\). Cauchy multiplies it
by 32 or 256 for the directional derivative.

**Flow.** The degree-14 Taylor method follows
[the existing interval scheme](../../TAIL_FACES.md#7-replay-and-rounding).
There are three immutable input columns, a tangent centre and five
moving error columns shared by state and tangent with separate radii.
Products retain the constant and linear terms with absolute bounds
for all remainders, including both terms of the product rule.
For the scaled step variable \(0\le z\le1\), let \(Y\) bound all
absolute coefficients and \(D\) the terms in the field from degree
14 onwards. For the field and tangent together let \(L,B\) denote
the absolute linear and bilinear parts. An accepted positive error
vector satisfies strictly, by outward widening,
\[
 e\ \ge\ \frac{\Delta s}{15}
 (D+Le+B(Y,e)+B(e,Y)+B(e,e)).
\]
This is the integral supersolution test with error \(z^{15} e\).
Terms through degree 13 cancel by Taylor recurrence. A first exit
is excluded by integration.

Reorthogonalization is numerical. If \(Q\) contains the proposed
new columns in scaled coordinates, the code bounds
\(d=\|Q^TQ-1\|_\infty<.1\). For old box plus fresh errors \(E\)
it bounds \(|Q^TE|\) by a vector \(r\) and uses the componentwise
radii \(r_i+2d\max r\), valid by the Neumann series. This is done
separately for state and tangent. Scale factors are powers of two.
The five-term signed dot products charge \(2^{-43}\) times the
absolute product sum, with an extra unit inside this allowance
when subtracting the identity. Other products and sums use the
[existing rounding budget](../../TAIL_FACES.md#7-replay-and-rounding)
with fewer than 200 signed operations along any coefficient path
before charging \(2^{-40}\) times its absolute majorant, and fewer
than 4096 positive operations before widening. The error weights
are guarded below \(10^{15}\). The elementary interval operations
and floating environment checks are reused directly.

The recorded radial pass finished with 1,620,014 leaves, including
453,761 tangent tests. The fixed-\(K\) pass finished with 1,876,812
leaves, including 575,691 tangent tests. These are counts of boxes.
A successful tangent test need not contain a solution.

From the problem root reproduce the [replay](zero_interval_replay.txt)
with assertions enabled.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread research/detached/zero_interval.cpp -o /tmp/pc3461-zero-interval
/tmp/pc3461-zero-interval 16
~~~
