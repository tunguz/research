# Positive angular widths at the two transverse faces

Use the [closed raw domain](slope_contact.md#4-a-closed-search-region-with-explicit-bounds)
for stable half-lines with \(Q_x(0)=1\), \(g=G(0)\),
\(P=G_x(0)+2g(1-g)\), \(S=-G_{xx}(0)\),
\(D=2(1-g)(P-g)-S\), and \(K=2gPD\). The derivative
\(X=\partial_P+2(1-g)\partial_D\) in raw jets varies only the
slope at fixed \(g,S\). The sign of \(\Phi\) is actual minus
stable log-volume velocity at a late cut.

**Computer-assisted theorem.** For every \(0<K<32/729\), either
sign of \(S\), and every regular stable half-line,
\[
             \min(P,D)\le1/512\quad\Longrightarrow\quad X\Phi>0 .
\]
More precise sufficient conditions follow. Each row allows either
of its two small-jet inequalities. All upper bounds are inclusive.

| Range of \(g\) | \(D\) at most | \(P\) at most |
|---|---:|---:|
| \(0<g\le1/256\) | \(1/256\) | \(1/256\) |
| \(1/256\le g\le1/32\) | \(1/512\) | \(1/512\) |
| \(1/32\le g\le1/8\) | \(1/128\) | \(1/512\) |
| \(1/8\le g\le1/4\) | \(1/64\) | \(1/512\) |
| \(1/4\le g\le1/2\) | \(1/16\) | \(1/256\) |
| \(1/2\le g<1\) | unrestricted | unrestricted |

This excludes the first derivative zero itself. In particular the
[simultaneous contact](slope_contact.md) cannot occur here. For
any fixed \(g,S\), the allowed slopes from the table form an initial
interval, since \(P,D\) are increasing with slope. Hence there is
at most one stable solution in that restriction, by the
[signed residual](halfline_order.md) and the constant solution
rule when \(S=0\).

## 1. The two charts

We can assume
\[
 1/256\le g\le1/2,\qquad \min(g+P,g+D)\ge1/128,\qquad
 P+D\ge1/4,\qquad g^2P<7/128 .
\]
Indeed the first row follows from the [vertex bounds](contact_interval.md),
the last from their [extension](contact_interval.md#5-extension-to-the-middle-of-the-warp-range),
which also covers smaller sums. The final volume inequality is from
[the volume test](halfline_order.md#5-a-region-of-existence-and-uniqueness).
We may further assume \(P\le11/4,\ D\le4\) from
[the jet bounds](slope_faces.md#1-four-estimates-for-positive-angular-constant).
Constant shots already have strict sign.

In chart 1 put \(M=P,\ H=D\). In chart 2 put \(M=D,\ H=P\).
Thus \(H\) denotes the small jet. Write \(U_1=11/4,\ U_2=4\).
Because \(H\le1/8\) and \(P+D\ge1/4\), one has \(M\ge1/8\).
For the warp shell \(g\in[2^{-n},2^{1-n}]\) let \(w\) be the
exponent giving \(0\le H\le2^{-w}\). Use
\[
 r=2^{-n-1},\qquad d=2^{-w-1},\qquad
 s=M+a g+b(H-d).
\]
The input box in chart \(j\) is
\[
 g\in[2r,4r],\quad H\in[0,2d],\quad
 s\in[1/8+2ar-bd, U_j+4ar+bd].
\]
It contains the entire target raw box by the affine change of variables.
The shear approximates the variation of the large jet over the
stable surface. Accuracy of that approximation affects only run time.
The [driver](interior_faces.py) lists \((w,a,b,x)\) for the seven
shells of each chart, where \(x\) is the short volume-coordinate cut.
The chart parameters and initial centers and radii are exact dyadics.

The raw solver uses the small-warp changes of
[the sheared calculation](contact_interval.md#2-small-initial-warp-with-one-small-axis-jet)
with its \(\beta=0\). With \(h=2(1-g)\), the variation \(X/512\)
in \((s,g,H)\) has components \((1+bh,0,h)/512\) in chart 1
and \((h+b,0,1)/512\) in chart 2. In both cases
\(\delta K=2g[D+hP]/512\). The positive normalization leaves the
orientation unchanged.

## 2. Finite tests

The state and tangent calculations are those in
[the raw interval tests](contact_interval.md#3-tests-and-arithmetic),
with the same energy conditioning, radial lower bound and positive
cones allowing variation of \(K\). The axis series and tangent
are evaluated at degree 28. If \(K\) is not enclosed below .041
the program can still reject a nonphysical trajectory or subdivide.
No positive lower bound on \(K\) is required.

Discard subboxes strictly outside the bounds on \(M\), \(g+H\)
or \(M+H\). Use in addition the initial inequality
\[
             (6g-4)Pg+P^2+2Dg\ge0,
\]
which is the axis log-volume derivative multiplied by \(Pg\)
by [the axis comparison](slope_upper.md#1-the-algebraic-exclusions).
The polynomial form is valid for enclosing boxes touching a vanishing
jet. An input with \(3g\ge1,\ 2(1-g)(P-g)-D>0\) already has
strict sign by [the positive curvature result](slope_upper.md).
All cuts use the earlier interval arithmetic and Taylor bounds.
The binary subdivision checks exact displacement in each coordinate
and accepts a parent only when both children succeed. A successful
exclusion can denote a region covered by a prior sign theorem.

## 3. Angular consequence

An additional scalar exclusion gives, for any nonconstant stable shot,
\[
             g\le1/32,\quad Y=\min(P,D)\le1/32
             \quad\Longrightarrow\quad M=\max(P,D)>3/4 .
\]
Use the [scalar jet verifier](../../../JET_SEPARATION.md#2-closed-scalar-covers)
with \(N=0\) on the two closed boxes below. The inputs are in
units of \(1/128\). The lower bounds on \(g,D\) are zero.
This test uses the order-16 axis germ at \(x=1/8\) and order-13
propagation for at most 48 steps per subbox.

| Maximum \(g\) | Minimum \(P\) | Maximum \(P\) | Maximum \(D\) | Nodes | Axis attempts | Trial steps | Depth |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 4 | 96 | 58,855 | 58,855 | 1,802,515 | 20 |
| 4 | 0 | 96 | 4 | 3,935 | 3,934 | 54,961 | 14 |

For any failure of the strict sign, the tube result and the vertex
bounds imply \(Y>\max(1/512,1/128-g)\) and \(P+D>1/4\).
Therefore
\[
 X\Phi\le0\quad\Longrightarrow\quad
 K>
 \begin{cases}
 (3/2)g\max(1/512,1/128-g),&0<g\le1/32,\\
 127/2^{22}, &1/32\le g<1/2 .
 \end{cases}
\]
Both bounds apply at \(g=1/32\). Indeed for \(g\le1/32\) and
\(Y\le1/32\), use the scalar exclusion and \(K=2gMY\).
Whenever \(Y>a>0\), expansion of \((P-a)(D-a)>0\) gives
\(PD>a(1/4-a)\). If \(Y>1/32\), choose \(a=1/32\) to
obtain \(PD>7/1024>(3/4)/128\). For \(g\ge1/32\), choose
\(a=1/512\) to obtain \(PD>127/2^{18}\).

In particular on \(g\ge1/512\) a failure requires \(K>9/2^{19}\).
The minimum of \(g(1/128-g)\) on \([1/512,3/512]\) is at the
endpoints, and \(g/512\) increases thereafter. More generally,
if a separate sign test covers all \(g\le b\), \(0<b\le1/512\),
then failures require \(K>(3/2)b(1/128-b)\) globally. This
follows from monotonicity of the quadratic on \([0,1/512]\).
The transverse tests alone give no uniform positive angular
threshold as \(g\) tends to zero.

## 4. An upper bound on the large jet \(D\)

The same scalar verifier gives a further exclusion independent
of the tangent. Every regular stable shot in the positive angular
range satisfies
\[
                  g\le1/2\qquad\Longrightarrow\qquad D<13/8 .
\]
For a constant shot \(D=2g(1-g)(1-2g)<1\). For a nonconstant
shot, use \(P\le11/4,\ D\le4\) as in §1. Keep the solver in §3
with \(N=0\) and change just the initial interval for \(D\).
In units of \(1/128\) the closed input box is
\[
         0\le128g\le64,\qquad 0\le128P\le352,\qquad
         208\le128D\le512 .
\]
The scalar tests exclude the entire box in 351,989 nodes.
There were 347,905 axis attempts, 7,826,105 trial steps, 171,939
finite exclusions and 4,056 algebraic cuts. Maximum depth was 31.
The generated C++ SHA-256 was

~~~text
070d07a230f214357a98d6ee2b7305efc6c02d101f397a2b43c6a3d4625497b9
~~~

## 5. Replay

From the PC-3461 root run

~~~sh
python3 -B research/detached/general/interior_faces.py --jobs 2
~~~

The scalar verifier in §3 uses the unchanged source digest in
[jet separation](../../../JET_SEPARATION.md). The two transverse
charts use one generated C++ translation unit. Use the option
`--source` to inspect it or `--tile 1 2` to replay just chart 1,
shell 2. Its SHA-256 in the reported runs was

~~~text
ee47d99c5157b0838828fe163c173448d91f2c0b6177b02301dfd68f079dbe19
~~~

| Chart | Shells | Nodes | Positive cones | Other exclusions | Flow tests | Depth |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 7 | 129,851 | 32,728 | 32,201 | 6,222,408 | 26 |
| 2 | 7 | 311,821 | 65,168 | 90,746 | 18,052,812 | 29 |

These are computer-assisted results outside Lean. They require
the [binary64 assumptions](../../../MIDDLE_FLOW.md#6-arithmetic-and-replay)
of the earlier interval solvers. This proof allows either sign
of \(S\) but does not cover every point of the compact domain.
