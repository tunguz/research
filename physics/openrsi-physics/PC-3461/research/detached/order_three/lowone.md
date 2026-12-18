# Lower angular range, row one through column 82

Take a non-affine order-three match with \(0<K\le1/256\),
\(\Lambda=-1,\ c=1\), ordered axes and arbitrary endpoint slope ratio.
Apply [central flux](reversal.md#flux-selected-axis) to select
the end and normalize \(Q_x(0)=1\). Put
\[
  g=G(0),\quad p=P(0),\quad w=p+K/(2gp),\quad q=1-p/w .
\]
By [the strip theorem](flux.md#order-three-bounds-for-the-entire-lower-band),
\[
  K/g=2q(1-q)w^2,\quad
  11/16<w<15/16,\qquad 26<128q<124.
\]
We use the [one-end derivative criterion](../README.md#only-one-end-needs-to-pass-the-test)
for regularity of the projection to \(K\).

## Row one

Here \(i,j\) index closed unit squares in \(128g,128q\).
The [saved records](lowone.txt) treat \(i=1\) and columns in
\(28\le j\le82\). For either inward sign, the one-end
criterion holds at every match in the closed rectangle
\[
 1\le128g\le2,\qquad 28\le128q\le83 .
\]

The interval integrations passed **all 55 squares**, with
17,700,206 terminal boxes including 4,019,374 strict tests,
2,367,302,246 sampled states and maximum depth 31.
A fresh build reproduced all counters on columns 28, 61 and 65.

The [verifier](lowone.py) repeats the [weighted subdivision](band.md#second-row)
with the same edge solver and the same record format. Here the limits
for a panel at scale \(m\) are \(a=m,\ b=2m\),
\(c=jm,\ d=(j+1)m\). Each fine square has its own trial tilt,
clipped to 128 in each component. The maximum shift is \(1/m\),
so the original 56 intervals in the tilted coordinate suffice.
Bisection and the interval tests use the full closed bounds
\(0\le K\le1/256\). The conclusion concerns only \(K>0\).

## Positive inward sign

There is an additional conclusion for **all** positive inward
matches in this angular range. It also applies when the derivative
criterion already holds. At the selected end either
\(128g<1\), or
\[
  43<128q<85,\qquad
  K/g>442255/2097152,\qquad
  1\le128g<1048576/442255<19/8.
\]
Consequently
\[
  0<K\le\frac{442255}{268435456}\quad\Longrightarrow\quad
  128g<1 .
\]
The threshold exceeds \(1/607\).

To prove this, positive inward \(W\) means
\(G_{xx}(0)<0\). By the [axis formula](flux.md#distinguishing-the-signs)
\[
 q<q_0(g,w)=\frac{2(1-g)}{3-2g}\left(1-\frac{g}{w}\right)
 <\frac23 .
\]
Write \(f(t)=2t(1-t)(11/16)^2\). Concavity and the strip bounds
give \(K/g>\min(f(26/128),f(2/3))>1/8\), hence \(128g<4\).
If \(128g\ge3\), the four [edge exclusions](bottom.txt) on row
three in columns 26–29 force \(128q>30\). Then
\(K/g>\min(f(30/128),f(2/3))>1/6\), contradicting \(K\le1/256\).
Thus \(128g<3\).

Assume now that \(128g\ge1\). The [earlier exclusions](tiny.txt)
and columns 28–42 of row one here exclude the full rectangle
\(1\le128g\le3,\ 26\le128q\le43\). Every square used for this
exclusion, as well as the four on row three above, has **zero**
terminal derivative tests. All of their leaves actually rule out
matches. Therefore \(128q>43\). The other end of the interval follows
by monotonicity of \(q_0\), since
\[
  128q_0(1/128,15/16)=241808/2865<85.
\]
Now \(K/g>f(43/128)=f(85/128)=442255/2097152\).
Combining this with \(K\le1/256\) gives the claimed upper bound on
\(128g\). The lower bound \(128g\ge1\) requires
\(K>442255/268435456\), proving the threshold.

## Replay

From PC-3461, use the [standard arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic).
The first command checks the indices, counters and rational bounds.
The second compiles the shared solver and repeats the integrations.
The [flux driver](flux.md#reproduction) replays the earlier exclusions
and the strip bounds.

~~~sh
python3 -B research/detached/order_three/lowone.py --records-only
python3 -B research/detached/order_three/lowone.py --jobs 8
~~~

These are computer-assisted estimates outside Lean.
