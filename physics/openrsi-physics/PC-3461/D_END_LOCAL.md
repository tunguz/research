# Bounds on the dominant jet \(D\)

Use the ordered regular nonconstant stable half-lines of unit inward
slope in the [volume proof](DOUBLE_WEDGE.md). At the initial axis
write \(g=G(0)\), \(P=P_i\), \(D=K/(2gP)\), and \(B=g^2P\).

**Computer-assisted theorem.** If
\[
  g\le 1/16,\qquad P\le3/64,\qquad
  B\le2^{-23},\qquad 32PD^2\le1,
\]
then \(1<D<13/8\). In particular \(P<1/32\). The computation
is outside Lean.

On a possible negative stationary shot with \(g\le1/16\), all four
conditions follow from [the two-sign separation](DOUBLE_WEDGE.md#2-separating-the-two-signs).
Indeed \(B=At<2^{-23}\) and \(PD^2=4A^2/S<1/32\), using
\(A=2m^3(1-m)<1/8\), \(t<2^{-20}\) and \(S>2\).

## Calculation

Start with the full closed box
\[
    (P,D,g)\in[0,3/64]\times[0,4]\times[0,1/16].
\]
The [volume exclusions](VOLUME_CUT.md) give \(D<4\).
Use the [scalar solver](JET_SEPARATION.md#2-closed-scalar-covers)
with upper volume \(1/8\). Keep all of its regular axis series,
finite Taylor steps, scalar and volume barriers, and arithmetic.
The only changes are the input box and the algebraic test
\[
  2^{23}B>1\quad\text{or}\quad 32PD^2>1
      \quad\text{or}\quad a<1024D<b .
\]
To invoke the last alternative the two strict comparisons must both
hold on the entire input subbox. With \(a=1024,\ b=1664\), every
successful leaf is thus either outside the hypotheses, already in
the desired range, or incompatible with stability at a finite cut.
An unresolved leaf causes failure. A second calculation with
\(a=768,\ b=2048\) gives the quicker bound \(3/4<D<2\).

| \(a\) | \(b\) | Nodes | Axis attempts | Trial steps | Flow exclusions | Input cuts | Depth |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 768 | 2048 | 21,397 | 18,082 | 453,432 | 7,384 | 3,315 | 24 |
| 1024 | 1664 | 227,509 | 214,065 | 6,782,616 | 100,311 | 13,444 | 28 |

## Replay

Run the [driver](d_end_local.py) with assertions enabled using
Python 3 and Clang C++20 under the [parent arithmetic assumptions](MIDDLE_FLOW.md#6-arithmetic-and-replay).
The [record](d_end_local_replay.txt) gives the generated C++ digest,
then \(1024g_{\max},b,1024P_{\max},128D_{\max},a\), the status and
the six counts for each row.

~~~sh
python3 -B d_end_local.py
~~~
