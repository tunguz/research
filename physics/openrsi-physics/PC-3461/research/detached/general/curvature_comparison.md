# A negative density on a selected profile and two cap estimates

Consider the [single derivative](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
on any regular non-affine profile. In the unit left volume coordinate
\(x\) vary \(G_x(0)\) at speed one, fixing \(G(0),G_{xx}(0)\).
Write
\[
 q=\sqrt Q,\quad dx=q\,ds,\quad r=Q_x/q,\quad W=G_{xxx}/G,
 \qquad Z=q^{7/2}W,\quad s\in(0,T).
\]
All variations except those explicitly at fixed \(x\) are at fixed \(s\).
Use
\[
 X=\delta r,\quad H=\delta G,\quad B=H-rX/4,\qquad
 V=35G/2-5/2-35r^2/16 .
\]
Thus \(Z''+VZ=0\) and \(\delta V=35B/2\), where primes now denote
\(s\) derivatives. Put \(p=P(0),\ D=K/(2G(0)p)\). The
[residue identity](pencil_sign.md#1-exact-integral-with-a-moving-singular-endpoint)
in the two logarithmic jet directions, combined with weights
\(1/p,2(1-G(0))/D\), gives
\[
          -W_R\mathcal D=\frac{35pD}{2k}\int_0^T BZ^2\,ds.           \tag{1}
\]
Here \(k=-Q_x\) at the right end. The right mode and the right
response in \(\mathcal D\) are measured in their own unit inward slope.

## Statement

**Pointwise positivity fails with strict endpoint selection.** The
equal-slope order-four match at \(K=3/125\) in
[the switch calculation](equal_switch.md#4-an-interval-test-at-a-switch-of-order-four)
strictly satisfies \(g_L|W_L|>g_R|W_R|\). At the common volume
coordinate \(7/32\) on \([-1,1]\), its normalized incoming
derivative satisfies \(-5<B<-4\), with \(Z\ne0\). Therefore
the actual integrand in (1) is negative on an open interval.
The switch calculation proves **both** pure jet signs there,
so the full integral in (1) is strictly positive. This rules out
one possible proof of the single-derivative criterion.

Let \(s_+,s_-\) denote the unique crossings of \(r=8,-8\) respectively.

* On \(0<s\le s_+\), **every** such incoming tangent satisfies
  \(B>x/10\).
* At \(s_-\) use the variables
  \[
      a=qG_x,\quad b=q^2G_{xx},\quad w=q^3 W,\qquad
      A=\delta a,\quad E=\delta b,\quad C=\delta w.
  \]
  If \(X>0\) and, with \(\rho=8\),
  \[
   \frac{|H|}{\rho X}\le\frac1{12},\quad
   \frac{|A|}{\rho^2 X}\le\frac1{16},\quad
   \frac{|E|}{\rho^3 X}\le\frac1{12},\quad
   \frac{|C|}{\rho^4 X}\le\frac18,                                 \tag{2}
  \]
  then \(B\ge |r| X/6>0\) for \(s_-\le s<T\). This includes
  variations which are singular at the returning axis.
* On \([s_+,s_-]\) solve from \(i=j=l=0\) the three scalar equations
  \[
              i'=B+2Vj,\qquad j'=Vl-i,\qquad l'=-2j .              \tag{3}
  \]
  If \(l>0,\ il-j^2\ge0\) at \(s_-\) and (2) holds there with
  \(X>0\), then \(W_R\mathcal D<0\) regardless of order.

These estimates need no endpoint selection. To apply them to
connectivity it suffices to check the terminal inequalities in the
orientation \(g_L|W_L|\ge g_R|W_R|\). **Whether they always hold in
that orientation is open.** They are sufficient conditions and their
failure alone would give no counterexample.

## Bounds at either axis

Use the unit inward \(x\) on the end being estimated. Write
\(d=1/40,\ c=39/40,\ C_0=21/20,\ R_0=11/10\).
Since \(0<G<1,\ Q_{xx}=6G-2\), on \(0<x\le d\)
\[
             cx\le Q\le C_0x,\qquad 1-2x\le Q_x\le R_0 .
\]
These intervals exist since \(Q\ge x(1-x)\). Inward \(Q_x/q\)
at \(d\) is below 8. In the common increasing orientation,
\(r'=6G-2-r^2/2<0\) whenever \(|r|\ge8\), proving the crossing
assertions and localizing both cap intervals to \(x\le d\).

From the [jet bounds](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
we have \(|G_x(0)|<6,\ |Y(0)|<50\) with \(Y=G_{xx}\). Then
\[
      |Y|<60,\qquad |W|<250,\qquad |G_x|<8
\]
throughout this interval. Indeed while \(|Y|\le60\),
\((Q^3W)_x=-10Q^2Y\) implies \(|W|\le 10C_0^2\,60/(3c^3)<250\).
Integrate \(Y_x=GW\) to close the bound on \(Y\), then integrate
once more for \(G_x\).

## Initial comparison

On the left, temporarily vary at fixed volume \(x\), writing
\(h=\delta_x G,\ u=\delta_x Q,\ v=\delta_x W\). Initially
\(h(0)=0,\ h_x(0)=1,\ h_{xx}(0)=0,\ u(0)=u_x(0)=v(0)=0\).
We have
\[
 u_{xx}=6h,\qquad h_{xxx}=hW+Gv,\qquad
 Q^3 v=-3Q^2 uW-10\int_0^x(2QuY+Q^2 h_{xx})\,dx .
\]
Bootstrap \(|h|\le Mx,\ |h_{xx}|\le200x^2\) with \(M=11/10\).
These hold initially since \(h_{xxx}(0)=0\) and the last identity,
using \(u=O(x^3)\), gives \(v=O(x^2)\), hence
\(h_{xx}=W(0)x^2/2+O(x^3)\).
We obtain \(|u|\le Mx^3\) and
\[
 |v|\le\left(\frac{3M\,250}{c}
       +\frac{10(2C_0 M\,60+C_0^2\,200)}{5c^3}\right)x^2
       <1700x^2 .
\]
Consequently \(|h_{xx}|\le(250M/2+1700d/3)x^2<200x^2\).
Twice integrating gives \(|h/x-1|\le200d^2/12<1/50\),
closing the bootstrap.

The proper-distance coordinate variation is
\[
 f=\delta_s x=\frac q2\int_0^x u Q^{-3/2}dx,\qquad
 0\le f\le M\sqrt{C_0}x^3/(5c^{3/2})<x^3/4 .
\]
Indeed \(h>0\) gives \(u\ge0\). With \(R=Q_x\),
\[
 H=h+fG_x,\qquad X=(u_x+fQ_{xx})/q-R(u+Rf)/(2q^3).
\]
Use \(u_x\le3(51/50)x^2\), \(Q_{xx}\le4\) and discard the
nonnegative contribution from \(u+Rf\) in \(B\). We get
\[
 \frac Bx\ge\frac{49}{50}-2d^2-
      \frac{R_0}{4c}\big(3\cdot51/50+d\big)>\frac1{10}.
\]

## Invariant inequalities at the moving return

Return to common increasing proper distance and write \(\rho=-r\).
Under unit inward normalization on the right \(a,w\) reverse
sign, while \(b\) is unchanged. In that normalization \(q\le R_0/\rho\).
Thus the base bounds give
\[
  |a|\le9/\rho,\qquad |b|\le73/\rho^2,\qquad |w|\le333/\rho^3 .
\]
In the common orientation the last three base equations are
\(a'=ra/2+b,\ b'=rb+Gw,\ w'=-3rw/2-10b\). Linearizing gives
\[
\begin{aligned}
 X'&=\rho X+6H, & H'&=A,\\
 A'&=-\rho A/2+aX/2+E,\\
 E'&=-\rho E+bX+GC+wH,\\
 C'&=3\rho C/2-3wX/2-10E .
\end{aligned}
\]
Use (2) with the **variable** \(\rho\ge8\) and let the respective
upper bounds be \(h_0,a_0,b_0,w_0\). While these inequalities hold,
\(X'\ge\rho X/2>0\), and
\[
  (\rho^j X)'\ge m_j\rho^{j+1}X,\qquad
  m_j=1-6h_0+j(1/2-4/64)
\]
since \(\rho'\ge\rho^2/2-4\).
On the four bounding faces the strict inward inequalities are
\[
\begin{aligned}
 a_0 &<m_1h_0,\\
 b_0+9/(2\cdot8^4)&<(m_2+1/2)a_0,\\
 w_0+(333h_0+73)/8^6&<(m_3+1)b_0,\\
 10b_0/8^2+999/(2\cdot8^8)&<(m_4-3/2)w_0.
\end{aligned}
\]
Each follows by rational arithmetic. The closed bounds therefore
persist on every remaining compact subinterval. Now
\(B=H+\rho X/4\ge\rho X/6\).

## Comparison across all phases on the middle interval

Let \(M=\left(\begin{smallmatrix}i&j\\j&l\end{smallmatrix}\right)\)
and \(z=(y,y')^\mathsf T\) for **any** real solution of \(y''+Vy=0\).
Differentiating with (3) gives
\[
            (z^\mathsf T M z)'=B y^2,\qquad (\det M)'=B l .
\]
Thus the stated terminal inequalities ensure the middle integral
is nonnegative even if \(B\) changes sign. The actual solution \(Z\)
is nonzero near the initial cap. The strict initial contribution and
the return comparison finish (1). One may accumulate the determinant
by the second identity to avoid subtracting near-equal products.
The test on \(M\) can also be imposed separately on successive
intervals with zero initial data on each. Only the intervals on
which \(B\) takes negative values need any comparison.

## Interval proof of the negative density

The [script](curvature_comparison.py) replays the two-ended contraction
and node count in [equal_switch.py](equal_switch.py), then compares
\(g_i k_i^3|W(x_i)|\) on the contracted box. Here \(k_i\) and
\(W(x_i)\) refer to common coordinates. On this box start the
left series with data \((g,u,k,e)\) where \(u=G_x(-1)\),
\(e=W(-1)\) and \(k=Q_x(-1)\). The gradient column for \(u\)
fixes \(G(-1),G_{xx}(-1)=-3ke/10\) and \(k\). Divide the final
column by \(k\) to obtain the unit inward variation because
the initial unit-coordinate derivative is \(ku\).

Use the degree-84 [Taylor majorants](../../../verify_odd_peaks.py)
for values and derivatives. Follow the left steps to the midpoint
and continue seven steps of \(1/32\) to the test point. The
coordinate conversion from fixed volume to fixed proper distance
uses the same formulas for \(f,H,X\) as in the initial comparison,
now with
\[
 f=q\int_{-1}^x\frac{\partial_u Q}{2Q^{3/2}}\,dx .
\]
On each step use 64 equal subintervals of its unit parameter
\(z\). Bound the polynomial ranges by interval Horner evaluation
and add the absolute Taylor tail bound for \(Q\), divided by
the jet scale for its derivative. On the first step factor \(z\)
from \(Q\) and \(z^3\) from \(\partial_u Q\). The omitted terms
all have higher powers, so the same absolute tail bounds apply
to the quotients throughout \(0\le z\le1\). Check strict
positivity of the denominator after factoring. Integrate the
remaining weight \(z^{3/2}\) exactly on each first-step
subinterval. Every later subinterval uses its ordinary length.

The resulting enclosures give
\[
      -5<B<-4,\qquad W>193,\qquad q>0.16
\]
with the last two in the common coordinate. This test uses
python-flint in addition to SymPy.

~~~sh
python3 -B research/detached/general/curvature_comparison.py --negative-patch
~~~

## Verification and diagnostics

Run from the repository root with SymPy and assertions enabled.

~~~sh
python3 -B research/detached/general/curvature_comparison.py
~~~

The script verifies the rational estimates, the rescaled evolution,
and the two quadratic form identities. The proofs are outside Lean.
With NumPy and SciPy, append **--numerical** to run a separate
floating-point diagnostic on 256 evenly indexed census records.
It selects the orientation by \(g|W|\) and uses the positive multiple
\(p\,\delta\) for the incoming field. The numbers of probes at
orders zero through five were \(24,38,43,48,56,47\).
All terminal tests passed. The largest ratio to a bound in (2)
was \(0.02562\) rounded, and the smallest \((il-j^2)/(il)\)
was about \(0.0001596\). The determinants by the two formulas
agreed to relative error below \(10^{-7}\).

In 76 of these 256 probes \(pB\) fell below \(-10^{-6}\) at
a sampled point. A separate order-five probe with \(K=0.0003\),
\(g=0.125,\ p\approx0.00113618\) also had sampled \(pB<-10^{-6}\)
where \(V<0\), and passed both tests. These diagnostics suggest
using an integral comparison in place of pointwise positivity.
They have no interval error enclosures and cannot settle the
remaining terminal inequalities.
