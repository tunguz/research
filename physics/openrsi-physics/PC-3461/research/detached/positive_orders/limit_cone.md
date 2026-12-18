# An angular derivative test across the node

This is a two-ended test for non-affine profiles of order one with
positive initial \(W=G_{xxx}/G\). Use ordered axes, \(\Lambda=-1\),
\(c=1\), \(K>0\) and the same orientation at both cuts. Set
\[
 dx/ds=\sqrt Q,\qquad
 Y=(G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
In particular \(V\) changes from positive to negative. A cut is an
interior point and the subscripts \(L,R\) below denote two such points.
No upper bound on their separation is required.

## The test

Use the [bounds between the two cuts](positive_end.md). The following
sufficient conditions use positive \(A_L,U_L,V_L\) and \(V_R<0\).

| Form | \(b_L\) at least | \(G_L\) at least | \(A_L\) at most | \(U_L\) at most | \(b_R\) | \(G_R\) at least | \(V_R\) at least |
|---|---:|---:|---:|---:|---|---:|---:|
| [Baseline](limit_cone.hpp) | 2.4 | .60 | .17 | .14 | [2.6,2.83] | .90 | −1 |
| [Wide](limit_wide.hpp) | 2.4 | .78 | .17 | .148 | [2.4,2.83] | .82 | −2 |
| [Joint](limit_joint.hpp) | 2.35 | .64 | .17 | .16 | [2.5,2.83] | .86 | −1.9 |
| [Extended](limit_extended.hpp) | 2.35 | .65 | .17 | .14 | [2.35,2.83] | .82 | −2 |

The [relaxed left cut](positive_end.md#relaxed-left-cut)
for the extended form permits either sign of \(V_L\) and also
\(V_L=0\) if \(b_R\ge2.40,\ G_R\ge.85,\ U_R<0\).
Use the actual \(V_L\) in the matrix below. In this case the node
may occur at or before the left cut.

At each axis use the [incoming variation](../zero_slope_cone.md)
\[
 \chi\colon(\delta g,\delta p,\delta D)=(-g,2p,-D)/16
\]
in the corresponding unit inward normalization. At the cut compute
its variation \(Z\) of \(Y\) at fixed \(Q\). For a shot integrated
from the right end first convert the data to the common orientation.
Reversal acts on \(Y\) and its variation by
\(\operatorname{diag}(1,-1,-1,1,-1)\).

Put \(t=1/b,\ z=\max(0,-V)\). The matrices named in the table give
\[
 M=C_0+zC_1+(10t-19/5)C_2,\qquad
 \gamma=\begin{cases}14/25&\text{baseline},\\3/10&\text{wide},\\2/5&\text{joint or extended}.\end{cases}
\]
Set \(C_2=0\) for the baseline form. Use one row for the whole segment.
If the columns at the two cuts satisfy
\[
             Z_L^\top M_L Z_L>0,\qquad Z_R^\top M_R Z_R<0,       \tag{1}
\]
the angular differential of the
[divided shot](../../../UNIFORM_SHOT.md#3-the-shooting-function)
at fixed \(K\) is nonzero.

## Why the variation has to agree

If the whole fixed-\(K\) differential vanishes, the
[two-cap argument](positive_end.md#the-same-infinitesimal-field-from-both-ends)
gives a regular infinitesimal variation from \(\chi_L\) that fixes
both slopes. It induces a nonzero multiple of \(\chi_R\) at the
right cap. Comparison at fixed \(Q\) removes the effect of a moving
right endpoint and respects the change of normalization because the
slope variation vanishes. Thus the transport of \(Z_L\) to the
right cut must be a nonzero multiple of \(Z_R\).

## Propagating the quadratic form

For \(f=Y_s\) we have
\[
 f=(A,-bA/2+U,b^2/2+2-6G,-bU+GV,-10U+3bV/2).
\]
At a fixed elapsed \(s\), put \(l=\delta\log\sqrt Q\). Correct that
variation to fixed \(y=-\log Q\) by \(Z=\delta Y+2l f/b\).
Since \(y_s=b>0\) between the cuts, the corrected variation solves
\(Z_y=D Z\), where \(D=\partial_Y(f/b)\) is
[the fixed-\(Q\) matrix](../zero_slope_cone.md#3-comparing-at-fixed-q).
In particular
\[
 t_y=-t/2+(6G-2)t^3,\qquad
 z_y=\begin{cases}
 0& V>0,\\
 10tU+3z/2& V<0.
 \end{cases}
\]
The matrix \(M\) is continuous at the node. The exact check below
proves the strict matrix inequality on both sides,
\[
 D^\top M+MD+z_y C_1+10t_y C_2-\gamma M\succ0 .                 \tag{2}
\]
Hence \(e^{-\gamma y}Z^\top M Z\) increases for every nonzero
solution, including across the node by continuity. Its signs at the
two cuts must agree with (1) up to a strictly positive square factor
at the right cut. The decrease from positive to negative is impossible.

## Exact verification

The [rational checker](limit_cone.py) reads the integer matrices from
the C++ headers, using [rational symmetric elimination](../zero_slope_cone.py).
It tests the following regions supplied by the scalar estimates.
Throughout \(A\le.17\), \(G\le1\). Before the node \(A,U,V\ge0\).
After the node \(V=-z\le0\).

| Form | \(G\) at least | \(U\) at most | \(V\) at most | \(z\) at most | \(U\) at least | \(A\) at least |
|---|---:|---:|---:|---:|---|---|
| Baseline | .60 | .14 | .42 | 1 | \(-z/4\) | \(-5z/26\) |
| Wide | .78 | .16 | .47 | 2 | \(-5z/18\) | \(-.14z\) |
| Joint | .64 | .16 | .47 | 1.9 | \(-5z/18\) | \(-.14z\) |
| Extended | .65 | .17 | .50 | 2 | \(-2z/7\) | \(-.16z\) |

The joint form uses the [combined bounds](positive_end.md#combined-bounds)
and the extended form uses the [extended bounds](positive_end.md#extended-bounds).

For the baseline use \(100/283\le t\le5/13\), then divide
\([5/13,5/12]\) into four equal parts. On each of the latter
intervals with left end \(l\), use the additional bounds
\(A\ge0,\ G\le(l^{-2}+4)/12\). At the shared endpoint \(t=5/13\)
the preceding unrestricted panel is also available. For the wide
form use the single interval \([100/283,5/12]\). For the joint form
use \([100/283,2/5]\), then two equal parts of \([2/5,20/47]\),
with the same additional bounds on those last two parts as for
the baseline panels at large \(t\). For the extended form use the single
interval \([100/283,20/47]\).

On each panel (2) is separately affine in \(G,A,U\) and, before
the node, in \(V\). Use their vertices, retaining the dependence of
the two lower bounds on \(z\). After substitution the degree in
\(z\) is at most two. The degree in \(t\) is at most two for the
baseline and three for the other forms. Interpolation on the equally
spaced grid of the appropriate degrees gives the tensor Bernstein
coefficients exactly. Each value is a convex combination of these
coefficient matrices, so positive definiteness of all of them
suffices. The two one-sided formulae for \(z_y\) are checked
separately at \(V=0\).

Run from the project root with Python and assertions enabled.

~~~sh
python3 -B research/detached/positive_orders/limit_cone.py
~~~

The checker verifies 600 baseline, 160 wide, 480 joint and 160
extended inequalities. Incoming shots, cut coverage and the scalar
bounds on the matched segment require separate checks. These matrix inequalities and the
two-ended test have no Lean replay.
