# A regular tangent enclosure at \(g=0\)

Use the [jet notation](FIFTEEN_SMALL_X.md) for ordered nonconstant
regular stable half-lines with unit inward slope. Write \(s=1024m\)
and \(S=t/t_D(m)\).

**Computer-assisted theorem.** The fixed-direction derivative
\(\Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\) is nonzero if
\[
       S\ge2,\qquad P\ge2/9,\qquad t\le1/8192
\]
and any one of these additional conditions holds.

* \(K\ge3/8192\).
* \(D\ge1/16\).
* \(P\le7/4,\ D\ge1/32\).
* \(P\le13/8,\ D\ge1/128\).
* \(P\le1/4,\ D\ge1/256\).

This covers every positive \(t\) under the other restrictions down to
the zero-volume face. The face \(g=0\) itself is only a box boundary.
No stationarity test on a singular or zero-volume shot is asserted.
The calculation is outside Lean.

## 1. Jet cover

Use \(K=2gPD=k(m),\ B=g^2P=A(m)t\) and
\(S=16m^6(1-m)^2/(PD^2)\). As \(t_D\) decreases and
\(2t_D(509/1024)>1/8192\), the hypotheses imply \(s>509\). Thus
\[
        0<K<.00146,\qquad
        B\le1/(8\cdot8192)<.000016,\qquad
        g<1/64,\qquad PD^2\le1/32,\qquad D\le3/8 .
\]
The bounds on \(g,D\) follow from \(P\ge2/9\).
The [previous jet estimate](TRIJET.md) gives \(P<11/4\).
Use the closed boxes
\[
    (P,g,D)\in[a,a+1]/8\times[0,1/64]\times J_j,
    \qquad 1\le a\le21,\quad 2\le j\le8 ,
\]
where \(J_2=[1/4,3/8]\) and \(J_j=[1,2]2^{-j}\) otherwise.
For \(j=5,6,7,8\) take \(a\) up to \(13,12,12,1\), respectively.
Retain a box if \(\max(2/9,a/8)\,2^{-2j}\le1/32\).

On two retained boxes, \((a,j)=(13,4),(15,4)\), replace the last
two factors by the finer cover
\[
         g\in[i,i+1]/1024,\qquad D\in[u,u+1]/128
\]
with \(0\le i<16,\ 2^{7-j}\le u<2^{8-j}\). Keep only
\((a/8)(i/1024)^2\le.000016\).
These are the rows marked _fine_ in the record. The remaining
coarse boxes are marked _base_.
Together they cover the hypotheses involving \(D\).

### Angular bound

For the hypothesis on \(K\), put \(H=9\).
In addition to the preceding boxes, cover
\[
       8192^2K^2\ge H,\qquad 4096PD^2\ge H .
\]
The second condition is necessary by \(K^2=4PBD^2\) and
\(B\le2^{-16}\). Since \(P<11/4\), this gives \(D>1/64\).
Thus it remains to check \(14\le a\le21\) for \(j=5\)
and \(13\le a\le21\) for \(j=6\).
Use the same finer cover, including its \(B\) test. Retain a row if
the upper endpoints of \(P,g,D\) permit both displayed inequalities.
Test both inequalities again on every subbox using interval arithmetic.
The corresponding rows are marked _angle_.

### Axis and transport

Evaluate the [adjoint axis series](FIFTEEN_SMALL_X.md#3-flow-and-adjoint-initialization)
with the same cut and degree rules for the coarse boxes. On the finer
boxes including the angular calculation use \(N=24\), with cut
\(x_*=5/16\) if \(a\le17\) and \(9/32\) otherwise.
Both cuts and their squares and cubes are exact in binary64.
On each subbox use 16 bisections
on \(509/1024\le m\le1/2\), the preceding upper bounds on \(K,B,t\)
and \(PD^2\le8r^6(1-r)^2\) with the resulting upper endpoint \(r\).
Retain \((6g-4)gP+P^2+2gD\ge0\). There is no lower bound on \(t\)
and neither affine direction cut is needed.

## 2. Tangent at positive shots

The [fixed-direction calculation](AXIS_ADJOINT.md#4-fixed-direction-variation)
gives, for the affine jet \(h_*=\widehat g\),
\[
 \begin{gathered}
 T_*=\frac{2g(1-h_*)}{D+2g(1-h_*)},\qquad
 \chi=\frac{2-T_*}{3+h_*(1-T_*)/(1-h_*)},\\
 \sigma=\chi+\frac1{3V}\log\left(\frac{P}{g+D/[2(1-h_*)]}\right).
 \end{gathered}
\]
The root \(h_*\in(0,1/2)\) is bracketed as before by bisection with
interval evaluation of \(2g(1-h_*)(B-h_*^3)-Dh_*^3\).
Since \(D>0\), these formulas do not divide by \(g\).
The slope slots remain
\(\dot g=g\sigma,\ \dot P=P(1-2\sigma),\ \dot D=D(\sigma-1)\)
with the same correction under a shear. The tangent is evaluated on
the physical positive shots. The enclosing box can touch \(g=0\).

The solver attempts initialization at \(\inf P>.003,\ \inf D>0\).
If \(\inf t>10^{-8}\), evaluate \(V=-\log t\) by interval arithmetic
and require \(\inf V>0\) before inverting. Otherwise set
\[
      t_+=\max(2^{-24},\min(\sup t,2^{-13})),\qquad
       1/V\in[0,1]/(-\log t_+).
\]
This contains the reciprocal for every target because
\(0<t\le t_+<1\). It is a value enclosure used in the tangent input,
so no derivative of this clipping operation is needed.
Failed positivity, convergence or enclosure checks require further
subdivision or failure of the tile.

## 3. The volume bound at a cut

The initial log deficit \(V\) can now be arbitrarily large.
In the [conditional pressure test](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
the initial upper allowance 10 is used solely when computing
\[
             u=3\log(G/m)+\log(L/L_0)
\]
at the positive-end test. The routine for each of these logarithms
requires \(\lvert(x-1)/(x+1)\rvert\le1/4\) on the interval of its
argument. Thus \(3/5\le x\le5/3\) whenever the routine succeeds,
and \(|u|\le4\log(5/3)<10\). The same allowance is therefore valid
at the cut without a bound on \(V\). All later reductions of the
allowance use the same conditional pressure argument as before.
In the transport checks only a lower bound on \(t\) is used,
where a nonpositive enclosing lower endpoint remains valid.

## 4. Consequences

Suppose a stationary shot has \(S\ge2,\ P\ge2/9,\ t\le1/8192\).
The angular calculation yields \(K<3/8192\).
The jet bounds in Section 1 and \(D<1/16\) give
\[
    K^2=4PBD^2<11/4096^2,\qquad
    S=16m^6(1-m)^2/(PD^2)>5.68.
\]
For the second inequality use monotonicity of \(m^6(1-m)^2\)
and \(m>509/1024\).

Furthermore \(h_*^3\le B\le2^{-16}\), so \(h_*<1/40\).
It follows that
\[
    cV=\tfrac13\log\frac{P}{g+D/[2(1-h_*)]}>1.
\]
Indeed take any applicable row below. The bound on \(g\) follows
from \(g^2P\le2^{-16}\). The bound on \(D\) follows from the theorem.
Each row gives \(p_0/(g_0+20D_0/39)>e^3\), checked using the
[rational series bound](TEN_BAND.md).

| Range | \(p_0\le P\) | \(g\le g_0\) | \(D<D_0\) |
|---|---|---|---|
| \(P\le1/4\) | \(2/9\) | \(1/120\) | \(1/256\) |
| \(1/4\le P\le11/8\) | \(1/4\) | \(1/128\) | \(1/128\) |
| \(P\ge11/8\) | \(11/8\) | \(1/300\) | \(1/8\) |

## 5. Replay

Use the [driver](axis_zero_g.py) with Python 3 and Clang C++20 under
the [same binary64 assumptions](EIGHTH_FLOW.md#5-replay-and-consequences).
It verifies the three parent source digests before generating the
new solvers. The first command audits bounds, mesh and the
[record](axis_zero_g_tiles.txt). The second replays a tile per
solver. The last two repeat the integrations and compare the output.

~~~sh
python3 -B axis_zero_g.py --audit axis_zero_g_tiles.txt
python3 -B axis_zero_g.py --sample axis_zero_g_tiles.txt
python3 -B axis_zero_g.py --jobs 6 --record fresh_axis_zero_g.txt
cmp fresh_axis_zero_g.txt axis_zero_g_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| All | 200 | 7,574,526 | 6,834,160 | 149,505,260 | 107,202 | 2,939,795 | 740,366 | 31 |

The record includes 77 coarse, 56 fine and 67 angular tiles.
