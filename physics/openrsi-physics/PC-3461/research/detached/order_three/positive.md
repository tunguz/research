# Order three with positive inward mode

Use ordered axes, \(\Lambda=-1,c=1\), free endpoint slope ratio, and
\(K>0\). Write \(W=G_{xxx}/G\). A positive profile of order three
has three simple interior zeros of \(W\), with positive **inward**
values at both axes. Set
\[
 m=18/59,\qquad K_3=8m^3(1-m)^2(1-2m).
\]

**Computer-assisted theorem.** For \(5/128\le K<K_3\) the positive
order-three fiber is one open arc, ending at the two Kerr profiles
at the same level. There are no positive order-three profiles for
\(K\ge K_3\). Every positive profile in the stated band belongs to
the same signed path component. This result is outside Lean.

The calculation uses three solver modes called BASE, CENTER and FAST.
The record label UPPER uses the FAST tests with a larger lower
angular cutoff. Every assertion about the FAST tests below includes
UPPER.

## Axis choice and parameter domain

For the [divided shot](../../../UNIFORM_SHOT.md) the equation is
\(F=I-4=0\). We verify that \(dF\) is nonzero on \(\ker dK\)
in at least one presentation of every positive match in the new band.
By [analytic reversal](../README.md#only-one-end-needs-to-pass-the-test)
the conclusion about the angular projection then holds in both
presentations. We can always choose the end selected by
[the central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum),
since the inward sign is unchanged by reversal at this odd order.

Use \(Q_x(0)=1\) and set
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\quad K=2gq(1-q)w^2.
\]
By the [axis equations](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets),
\[
 \lambda=G_{xx}(0)=D-2(1-g)(p-g)=-3W(0)/10<0 .
\]
Thus \(p>g\), and \(D<2p\) implies \(q<2/3\). Since
\(8g^2p\le1\), we have \(g<1/2\). The other
[jet bound](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
\(g/2+3p/16+D/48\le1\) gives \(0<w<48\). The selected end
satisfies \(q>(1-q)g^3\).

With \(dx/ds=\sqrt Q\), use
\[
 A=\sqrt Q G_x,\quad r=Q_x/\sqrt Q,\quad
 U=QG_{xx}=\lambda u,\qquad V=Q^{3/2}W=-\lambda v.
\]
On the regular interior
\[
 \begin{aligned}
 0<G<1,\quad 0<H_0=GP&=G(2G(1-G)+rA+U)-A^2,\\
 S=(H_0)_s&=2G(A+rU)+G^2V-AU .
 \end{aligned}
\]
We apply the [selected-end exclusions](../positive_orders/next_sweeps.md#flux-orientation)
at each sample. In particular \(rH_0-S>0\) and \(GS+AH_0>0\)
exclude \(2(GH_0)^2>K\). The CENTER and FAST calculations also use
\(8GH_0\le1\). FAST uses [the sharper flux bound](reversal.md#a-restriction-at-every-interior-sample)
with
\[
    m_v=\min\{1,\max(2/3,(16+\max(r,0)^2)/32)\}.
\]
With the same two strict signs, \(2(GH_0)^2>K m_v^2\) is impossible.
We also reject \(G\ge2/3,\ r>0,\ r^2\le32G-16\),
using the stricter threshold .667 for \(G\).

## Phase enclosures

Here
\[
 u_s=ru-Gv,\qquad v_s=10u-3rv/2,\qquad r_s=6G-2-r^2/2.
\]
The right inward curvature has the same sign as the left one.
The signs of \(v\) start positive and alternate, and the signs
of \(u\) at the three zeros are \(-,+,-\). On each open interval
between nodes or axes, \((u/Q)_x=GW/\lambda\) has constant strict
sign. Hence the full list of sectors for \((u,v)\) is
\[
       (++),(-+),(--),(+-),(++),(-+),(--),(+-).
\]
Every crossing of a coordinate axis is in the direction of increasing
angle for \((\sqrt{10}u,v)\). The two entries cannot vanish together.
The code advances a lower bound on the sector index, starting at
zero and skipping only indices incompatible with an observed strict
sign. A zero is compatible with both adjacent signs.

We also bound the lifted angle above, measured in **quarter turns**.
The initial regular cap through \(r=32\) lies in the initial sector
by the [cap barriers](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
applied in reverse, so the first upper bound is one. With
\(x_1=\sqrt{10}\,u,\ x_2=v\), the angular velocity in radians is
\[
 \frac{\sqrt{10}(x_1^2+Gx_2^2)-5rx_1x_2/2}{x_1^2+x_2^2}
 \le\sqrt{10}+5|r|/4.
\]
Whenever \(|r|\ge3\) we have \(r_s<0\), so on a step from
\(s_0\) to \(s_1\), the endpoint values give
\[
 |r|\le M=\max(3,r(s_0),-r(s_1)).
\]
Add \((s_1-s_0)(3.2+1.25M)/1.57\) to the upper bound with
outward arithmetic. We may cap the sum at eight, since an
order-three match stays in the listed sectors. Starting at the top
possible sector, discard those incompatible with strict sample
signs. On discarding sector \(j\), replace the upper bound by
\(j\), retaining the lower boundary. This is valid even when
the bound is an integer and when the angle decreases inside a
sector. If the upper bound falls below the lower one the match
is impossible. At \(r\le-3\), regularity forces the final sector
and an upper bound below seven is impossible.

## Testing the regular return

In each initial square set \(g_c,q_c\) to its center. With arbitrary
binary constants \(a_0,d_0\), integrate the direction
\[
 \delta g=a_0 g(1-g),\qquad \delta q=d_0 q(1-q),\qquad
 \delta w=-\tfrac12w\{a_0(1-g)+d_0(1-2q)\}.
\]
It gives \(\delta K=0\). BASE uses
\((a_0,d_0)=(g_c-18/59,q_c-23/82)/4\), with the homogeneous
\(g,q\) as targets. CENTER and FAST replace the center by
the center of the current descendant box and the target by
\((.305956,.282195)\), suggested by fitting trial angular values
near the peak. The estimate of the peak is used only to choose a
direction. The choice may vary between boxes.

At the right cap \(b=-r\ge3\) require \(u>0,v<0\) and
\(-6\le bv/u\le-2\), sharpened to \([-4,-3]\) at \(b\ge4\).
BASE uses [the cap variation inequality](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
with the size guards on \(bA,b^2U\). CENTER and FAST use
[the unrestricted inequality for negative inward curvature](../positive_orders/next_cap.md).
The latter applies since the right inward mode is positive.
Its proof uses the single terminal cap alone and the jet bounds at
that axis. For either test, derivatives are converted to fixed \(b\)
by adding \(\delta r/(b^2/2+2-6G)\) times the elapsed-time field.
A strict violation contradicts a regular variation at the right
end. If \(\delta F=0\), the inverse right jet at the standard
return would supply exactly such a variation by
[variational uniqueness](../positive_orders/README.md#2-the-test-at-a-return).
Thus a strict violation certifies the required angular derivative.

## Earlier terminal sections

When the lower sector index reaches seven and \(u>0\), one has
\(U,V<0\) from the cut to the right cap. All modes can then apply
the three negative rows of the
[decreasing-warp test](../order_two/continuation.md#comparison-while-the-warp-decreases).
The earlier zeros play no role, since all persistence and variation
arguments there are confined to this last sector.

FAST also uses a slight extension that allows \(A\) to be positive
at the cut. Use each row \((b_0,g_*,d,a,p_+,L,H,C,c_G,c_A,c_U)\)
of the table in [positive.cpp](positive.cpp) in the following test.
Require
\[
 b\ge b_0,\quad -a\le A\le p_+,\quad -d\le U<0,\qquad
 G+2\max(0,A)/b_0<g_* .
\]
Then \(G\le g_*\) and \(B=b_s=b^2/2+2-6G\ge6b^2/C>0\)
persist. Indeed until the first possible contact \(G=g_*\) the
bound on \(B\) holds by the constants. Since
\(A_s=-bA/2+U\) and \(U<0\), the positive part of \(A\)
decays at least as fast as \(e^{-b_0s/2}\) measuring \(s\)
from the cut. Its integral is too small to reach contact.

Write \(j=V/U,\ h=bj\) and \(m_*=g_*/b_0^2\).
The barriers for \(h\) and the terminal limit \(10/3\) then give
\(L<h<H\) by the same scalar comparison. Thus \(m_*H<1\)
makes \(|U|\) decreasing. The bound \(2d\le b_0 a\) keeps
\(A\ge-a\). In the [fixed-section inequalities](../order_two/continuation.md#fixed-section-variations)
take
\[
 D_*=\max\{a/2,d/b_0+p_+/2\},
 \qquad T=\max\{5H/2-10,10-5L/2+m_*L^2\}.
\]
Indeed \(-d/b_0-p_+/2\le A_s/b\le a/2\) and
\(6A/(bB)\le Cp_+/b_0^3\). With
\[
 Z=\max\{c_G|\delta G|,c_A|\delta A|,c_U|\delta U|\},
\]
the corresponding upper rates on the boundary \(|\delta j|=Z>0\)
for active terms of \(Z\), and the lower rate for \(|\delta j|\),
in units of \(bZ\) for the derivative \(B\,d/db\), are
\[
\begin{aligned}
 R_G&=Cp_+/b_0^3+c_G/(b_0c_A),\\
 R_A&=-1/2+Cc_A D_*/(c_G b_0^2)+c_A/(b_0c_U),\\
 R_U&=-1+m_*H+c_UdC/(c_Gb_0^2)+c_Udg_*/b_0,\\
 R_j&=5/2-2m_*H-(H^2+CT)/(b_0^3c_G).
\end{aligned}
\]
Each of the nine rows has \(R_j>\max(0,R_G,R_A,R_U)\).
As in the earlier comparison, \(|\delta j|>Z\) persists and
forces growth towards the axis, contradicting the regular cap
limit \(\delta j\to0\). The solver rejects a match if
\(bv+[L,H]u\) misses zero. It certifies a derivative if
\[
          |b\delta v+h\delta u|>b|u|Z
\]
uniformly on \(h\in[L,H]\). Here
\(\delta U=\lambda\delta u+u\delta\lambda\).
[positive.py](positive.py) differentiates the field divided by \(B\)
to check the fixed-section variational matrix. It verifies the exact
inequalities directly from the C++ table, including the conversion
of the strict decimal guards.

## Proof by subdivision

Use the [same normalized Taylor series and interval arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic),
with initializer degree 12 or 22 and step numerator .42. Cover
\(0\le128g\le64,\ 0\le128q\le86\) by 5,504 closed unit squares.
Use trial rank bisection targeting the boundary between ranks three
and four to choose slopes \(s_1,t_1\) for the change of variable
\[
        w=z+s_1(g-g_c)+t_1(q-q_c).
\]
The slopes have absolute value at most 128, so this correction is
at most one. Each square uses the usual 56 starting intervals for
\(-1\le z\le49\) and hence covers \(0<w<48\). Uncertified
trial values affect only the coordinate choice.

In addition to direct enclosure, CENTER and FAST use the mean
value bound for \(K\) about the center of the tilted box. The
derivatives in \(g,q,z\) respectively are
\[
 2q(1-q)w(w+2s_1g),\quad
 2gw[(1-2q)w+2t_1q(1-q)],\quad
 4gq(1-q)w.
\]
Multiply each interval derivative by the corresponding centered
interval and add to the value at the center. An empty intersection
with the angular band excludes that box.

For a box of radii \(r_g,r_q,r_z\) bisect at the largest of
\((1+|s_1|)r_g,(1+|t_1|)r_q,12r_z\) whenever no terminal test
has succeeded. Both endpoints are retained and exactness of splits
is checked. Each successful run resolves every leaf within depth 43.
No count of interval decisions measures the number of solutions.

## Coverage and transport


The [record](positive.txt) contains 352 panels. For each panel the
columns are the mode, PASS, the lower and upper grid indices for
\(128g\) and \(128q\), the numbers of roots, splits, input exclusions,
escapes, node or flux exclusions, cap exclusions and strict tangents,
the maximum depth and the number of sampled states. The input
intervals are closed, so neighboring panels share edges. The
grid has \(5{,}504\cdot56=308{,}224\) roots. The number of terminal
boxes equals roots plus splits.

| Mode | Panels | Squares | Terminal boxes | Strict tangents | Sampled states | Maximum depth |
|---|---:|---:|---:|---:|---:|---:|
| BASE | 251 | 3,888 | 11,342,483 | 2,831,745 | 984,827,144 | 30 |
| CENTER | 1 | 16 | 479,170 | 237,680 | 42,650,077 | 30 |
| FAST | 34 | 544 | 442,157 | 63,808 | 33,457,856 | 19 |
| UPPER | 66 | 1,056 | 1,732,779 | 452,733 | 143,568,078 | 21 |
| Total | 352 | 5,504 | 13,996,589 | 3,585,966 | 1,204,503,155 | 30 |

The first three modes start at \(1/32\), and UPPER starts at \(5/128\).
All end at the nearest binary64 number \(k_+\) to \(0.0427648\).
The proven common band overlaps the [upper disk](../../../THREE_WIDE.md)
since with \(\varepsilon=11/696200\) we have
\[
 5/128<K_3(1-\varepsilon)<K_3 e^{-\varepsilon}
        <K_3/(1+\varepsilon)<k_+<K_3 .
\]
That result gives the single positive arc on the overlap and the
absence of positive profiles at or above \(K_3\).

For an arbitrary closed angular interval inside \([5/128,K_3)\),
complete the positive part by adjoining its two affine marks at
each level. This space is [compact](../../../COMPACTNESS.md)
and the [local chart at either mark](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
has coordinates \(K,\lambda\). At a non-affine profile the
certified derivative gives smoothness and submersion to \(K\),
as explained above. Take a smooth lift of the unit vector in \(K\)
tangent to the affine mark curves, using a partition of unity.
Compactness gives transport between any two levels of this closed
interval, preserving the marks. Taking one level in the overlap
transports the completed interval fiber to every lower level in
the band. Removing the marks gives one open arc. Flow to a common
level and connect within that arc to obtain signed path connectivity.

## Reproduction

From the project root, use Python with assertions enabled, SymPy,
python-flint and Clang with binary64 arithmetic.

    python3 -B research/detached/order_three/positive.py --records-only
    python3 -B research/detached/order_three/positive.py --jobs 8

The first command verifies rational inequalities, overlap, panel
coverage and accounting. The second additionally compiles the
[interval solver](positive.cpp), reintegrates every panel and
compares every integer field. The record alone does not certify
the inequalities inside the interval integration.
