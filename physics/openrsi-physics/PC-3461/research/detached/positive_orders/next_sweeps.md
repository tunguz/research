# Two choices of axis for the last positive order-one levels

Consider non-affine positive-sign order-one profiles, with ordered axes,
\(\Lambda=-1,\ c=1\) and \(0<K\le 1/1024\). Use the
[divided shot and normalized axes](README.md#1-choosing-the-end-by-the-interior-mode-zero).
At either end let
\[
    g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
    w=p+D,\quad q=D/w,\quad \lambda=D-2(1-g)(p-g).
\]
Since \(\lambda<0\) at both ends, \(0<g<1/2\) and \(0<q<2/3\).
The following statements concern **different choices of axis**.

1. Choose the [central flux orientation](axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
   Every such profile satisfies \(128g<1\) and \(128q>1\).
   Further, unless
   \[
                       44<128q<58,
   \]
   the angular projection is regular at the profile.
2. Choose the end with \(\lambda G_x\ge0\) at the unique interior
   zero of \(W\), so that the chosen inward \(G_x\) there is nonpositive.
   Angular projection is regular unless
   \[
                       128g<4,\qquad 128q<1.
   \]

In particular any candidate for angular criticality has **distinct**
selected ends. All the bounds for the flux choice and both
inequalities for the node choice are necessary at their respective
ends. The [comparison between the two ends](sections.md) rules out a
critical point with one end in each rectangle.

## Flux orientation

Use the three [flux selection properties](axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum),
in particular \(q>(1-q)g^3\) initially. At each interior sample
compute \(H_0=GP\) and \(S=(H_0)_s\) by the
[reconstruction identities](negative.md#1-which-end-to-shoot-from).
Exclude \(H_0\le0\) and exclude simultaneous strict signs
\[
            2(GH_0)^2>K,\qquad rH_0>S,\qquad GS+AH_0>0.
\]
Use the [high rising exclusion](axis_warp.md#high-rising-profiles-at-the-selected-end)
when \(G\ge7/8,\ 0<r\le3,\ A\ge0\).

For the first square \(0\le128g,128q\le1\) the following sharper
exclusion saves subdivisions. There cannot be a point where
\[
          G\ge 95/128,\qquad r>0,\qquad
          r^2\le12G-4,\qquad A\ge0 .
\]
Indeed \(T=12G-4-r^2\) satisfies \(T_s=12A-rT\).
Thus \(T\ge0\) and \(r_s=T/2\ge0\) persist until the first zero
of \(A\), allowing the starting point. The right axis forces
such a zero because \(r\to-\infty\). There let
\(v=(\log P)_s\) and \(J=K/(GP^2)\).
The same energy argument gives
\[
    0<6G+P/G+J-4=rv-v^2\le r^2/4\le3G-1.
\]
Hence \(0<v<r\) and \(J<3(1-G)<2G^3\). These are precisely
the three forbidden strict signs above.

## Node orientation

Replace **all** flux selection tests by
[the original node test](README.md#1-choosing-the-end-by-the-interior-mode-zero).
With divided variables \(u=QG_{xx}/\lambda\),
\(v=-Q^{3/2}W/\lambda\), whenever \(u<0\) and \(v\ge0\) the
product \(\lambda G_x\) decreases up to the node. A sample with
these signs and \(\lambda A<0\) therefore rules out this orientation.

## Common analytic and interval checks

The [unrestricted positive right-cap bound](next_cap.md) allows the
test
\[
    |b\,\delta v-h\,\delta u|>
       12|u|\max\{|\delta G|,|b\delta A|/12,
              |b^2(\lambda\delta u+u\delta\lambda)|/30\}
\]
at any regular return with \(b=-r\ge4\) and
\(h=bv/u\in[-4,-3]\). All variations here are at fixed \(b\)
and begin in the [original fixed-angular direction](README.md#2-the-test-at-a-return).
At a match the strict inequality implies
\(dF|_{\ker dK}\ne0\), hence submersion of the angular projection.
All other exclusions, including the mode sign flags, are unchanged.

The [verifier](one.cpp) uses the same
[initial series, middle integration, rounding guards and dyadic subdivision](README.md#3-interval-cover-and-arithmetic)
as the previous positive sweep. It accepts the closed angular
interval \([0,1/1024]\) for exclusion. The mathematical claims use
\(K>0\). Every initial square has 56 closed intervals in the
tilted \(w\) coordinate, except the first square in the flux
sweep. There use zero tilt and replace five intervals of width one half
on \([3/2,4]\) by 160 intervals of width \(1/64\), giving 211
initial intervals. The finest possible denominator of a bisected
center in this coordinate is then \(2^{50}\) at depth 43, still
exact in binary64.

The [flux record](next_flux.txt) covers 5,490 squares, namely every
square in the \(64\times86\) grid except the fourteen with
\(0\le128g\le1,\ 44\le128q\le58\). It has 307,595 initial
boxes, 3,450,639 leaves, 149,269 strict tangent checks and
248,732,040 sampled states at maximum depth 30. **No tangent check**
occurs on the first square or any square with \(128g\ge1\).
Consequently those boxes exclude matches outright. Shared
boundaries are included in the tested boxes, so all the residual
inequalities above are strict.

The [node record](next_node.txt) covers 5,500 squares, leaving
\(0\le 128g\le 4,\ 0\le128q\le1\). Its 308,000 initial boxes produced
4,104,934 leaves including 678,744 strict tangent checks, with
334,424,099 sampled states and maximum depth 30.

## Replay

Run from the project root with Python, SymPy and Clang.

~~~sh
python3 -B research/detached/positive_orders/next_verify.py --jobs 8
~~~

Use <code>--panel flux</code> or <code>--panel node</code> to
select one orientation. The <code>--records-only</code> option
checks constants, the symbolic cap derivative, coverage and
aggregate counts while skipping adaptive interval integration.
Neither these sweeps nor the cap estimate have a Lean replay.
