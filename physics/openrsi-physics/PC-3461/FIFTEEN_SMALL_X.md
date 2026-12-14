# Jet calculation through \(15z\) and at lower volume

Take ordered nonconstant regular stable half-lines with unit inward
slope. Use [the preceding notation](THIRTEEN_SMALL_X.md) and introduce
\(S\) as the volume ratio to the double end, as in the
[earlier tube calculation](TUBE.md).
\[
\begin{gathered}
 1/3<m<1/2,\quad s=1024m,\quad z=3m-1,\quad
 A(m)=2m^3(1-m),\qquad K=k(m)=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 X=\sqrt{2m(1-m)/P},\qquad
 B=g^2P,\quad t=B/A,\quad V=-\log t,\\
 t_D(m)=(1-2m)^2(1-m)/(2m^3),\qquad S=t/t_D(m),\\
 U=\log B,\quad h=-\tfrac12\log P,\qquad c=\log(\widehat g/g)/V.
\end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(K,B\).

**Computer-assisted theorem.** The projected derivative
\[
                 \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero on the union of the following regions.

| \(s\) | \(P\) | Volume and double-end conditions |
|---|---|---|
| \(\ge504\) | \(\ge2/9\) | \(V\le15z\) or \(t\ge1/1800\) |
| \(\ge505\) | \(\ge2/9\) | \(t\ge1/2048\) |
| \(\ge504\) | \(\ge1/2\) | \(t\ge1/2048\) |
| \(\ge500\) | \(\ge2/9\) | \(S\ge2,\ t\ge1/8192\) |
| \(\le508\) | \(\ge1\) | All \(t\) |

In the fourth row the lower bound on \(t\) is automatic when
\(s\le509\), since \(t_D\) decreases and
\(2t_D(509/1024)>1/8192\). It is also automatic if \(V\le18z\)
since \(e^9<8192\). These are exclusions in the full limiting
section, without any accessibility assumption. The proofs are
outside Lean.

## 1. Reduction

The [previous results](THIRTEEN_SMALL_X.md) cover \(P\ge1\) through
\(s=500\) at every volume. For \(s\ge500\) and \(P\ge2/9\) they
also cover \(V\le14z\) or \(t\ge1/768\). Thus assume \(s\ge500\),
\(V\ge14z\) and \(P\ge2/9\). Write \(m_j=j/1024\).
Use four closed grids. The angular endpoint \(s=512\) is only a
bounding face.

| Grid | \(s\) | \(t\) | Other restrictions |
|---|---|---|---|
| join | \([503,504]\) | \([2t_D(m_{504}),1/768]\) | \(S\ge2\) |
| axis | \([504,512]\) | \([1/2048,.00127]\) | \(t\ge1/1800\) if \(s<505,\ P<1/2\) |
| low | \([506,512]\) | \([1/8192,1/2048]\) | \(S\ge2\) |
| floor | \([500,508]\) | \([24K^2,1/768]\) | \(P\ge1\), and \(t\le1/2048\) if \(s>504\) |

For the first three rows of the theorem, \(V\ge14z,\ s\ge504\)
imply \(t\le e^{-14z(m_{504})}<.001269\). In the case \(V\le15z\),
\[
          e^{15/2}<2048,\qquad e^{15z(m_{505})}<1800 .
\]
Consequently \(t\) exceeds both required lower bounds wherever
each is used.

For the fourth row, assume \(S\ge2\). At \(s\le503\) this forces
\(t\ge2t_D(m_{503})>1/768\). The join grid connects this range to
the axis grid at \(s=504\). The extra axis restriction below
\(s=505\) is automatic since \(2t_D(m_{505})>1/1800\). Also,
\(t\le1/2048\) implies \(s>506\), by \(2t_D(m_{506})>1/2048\).
The low grid therefore suffices at the lower volumes in this row.

For the last row, use the [strict volume bound](NINTH_FLOW.md)
\[
               t>24K^2\quad\Longleftrightarrow\quad 96APD^2<1.
\]
For \(s\ge504\) the third row already covers \(t\ge1/2048\)
at \(P\ge1\). This leaves the floor grid.

## 2. Exact input bounds

Since \(K^2=4APD^2t\),
\[
               S\ge2\quad\Longleftrightarrow\quad
                      PD^2\le8m^6(1-m)^2 .
\]
The right side increases to \(1/32\). Together with \(P\ge2/9\)
this gives \(D\le3/8\) on join and low. On axis use
\(X\le3/2,\ D\le(3/4)(1-2m)/\sqrt t\). For all three grids use
\(g=mX\sqrt t\le(3/4)\sqrt t\). On floor, \(g^2\le B\),
\(96A(m_{500})D^2<1\) and \(t>24k(m_{508})^2>.0000901\).
The following closed bounds suffice.

| Grid | \(K\) | \(B\) | \(g_{\max}\) | \(D_{\max}\) |
|---|---|---|---|---|
| join | \([.00384,.00432]\) | \([.000125,.000158]\) | \(2/64\) | \(3/8\) |
| axis | \([0,.003845]\) | \([.000058,.00016]\) | \(2/64\) | \(5/8\) |
| low | \([0,.00290]\) | \([.000014,.000062]\) | \(2/64\) | \(3/8\) |
| floor | \([.00193,.00572]\) | \([.00001,.00016]\) | \(1/64\) | \(3/8\) |

Use the [same interval cover](THIRTEEN_SMALL_X.md#2-jet-cover-and-interval-test)
with \(I_j=[j,j+1]\). Screen the closed boxes
\[
             (P,g,D)\in I_a/8\times I_i/64\times I_j/8 .
\]
Here \(a\) ranges from 1 through 21, starting at 8 for floor,
since \(P<11/4\) by [the jet bound](TRIJET.md). Take \(i,j\)
from zero up to but excluding the respective numerators in the
last two columns. Intersect \(P\) with \(P\ge2/9\).
On each unit panel \([l,r]=I_n/1024\) of the angular bracket
use \(k(r)\le K\le k(l)\) and these bounds on \(B\).

| Grid | Lower | Upper |
|---|---|---|
| join | \(2A(l)t_D(r)\) | \(A(r)/768\) |
| axis | \(A(l)/2048\) | \(A(r)/E_-(7z(l))^2\) |
| low | \(A(l)/8192\) | \(A(r)/2048\) |
| floor | \(24A(l)k(r)^2\) | \(A(r)/768\) for \(n<504\), otherwise \(A(r)/2048\) |

The panel \(n=503\) includes the full floor face \(s=504\).
The [rational exponential bounds](TEN_BAND.md) \(E_\pm\) apply
at half the desired argument, with both endpoints squared.
Retain a box if any panel has nonempty intervals permitting
all three overlaps
\[
               B=g^2P,\qquad K=2gPD,\qquad K^2=4PBD^2 .
\]
On join and low require \(\inf P\,(\inf D)^2\le8r^6(1-r)^2\).
On floor require \(96A(l)\inf P\,(\inf D)^2<1\).
The [driver](fifteen_small_x.py) checks these inequalities
and all numerical margins by rational arithmetic.

On low, refine the two retained boxes \((a,i,j)=(15,0,0),(16,0,0)\).
Use \(I_i/1024\) for \(g\) and \(I_j/128\) for \(D\), with
\(0\le i,j<16\). The requirement \(.000014\le g^2P\le.000062\)
leaves \(2\le i\le5\). Thus 128 finer boxes replace two of the 43
retained boxes. Their indices cannot coincide with those of any
unrefined box.

## 3. Flow and adjoint initialization

Apply the [solver through \(14z\)](THIRTEEN_SMALL_X.md#5-separate-extension-through-14z)
with the new ranges. Refine \(m\) by bisection in each angular
bracket. In tests conditional on \(s<505\) or \(s>504\)
use the full refined interval to check the strict inequality.
Test \(S\ge2\) on join and low using the refined upper endpoint
in \(8m^6(1-m)^2\). The threshold before trying the logarithm
is \(\inf t>.00025\) on join and axis, \(\inf t>.00005\)
on low and floor. Otherwise a surviving box needs subdivision.
Since \(t>.00009>81/2^{32}>2^{-48}\), the same two affine
tests are valid. The upper bound 10 on the log volume deficit
suffices since \(.00009 e^{10}>1\).

For join and axis use the physical series unchanged. On low and
floor use the [adjoint formula](AXIS_ADJOINT.md) with scale \(r=1\).
In both versions use the same three pairs \((N,x_*)\) as before,
namely \((20,3/8)\) at \(a\le9\), \((24,5/16)\) at \(10\le a\le14\)
and \((24,1/4)\) at \(a\ge15\), with one exception. On the 128
refined boxes use \((24,5/16)\). The adjoint calculation replaces
only the final part of the starting routine. The shear of \(P\),
input tangent, propagation and cone tests are unchanged.

In detail, use \(W=G'''/G\), \(b=G^2L\) in the physical coordinate
\(x\). Start \(b'''=-Wb\) with the
[factored data](AXIS_ADJOINT.md#1-the-adjoint-equation) in \(gP,gD,PD\).
Write \(b=\sum b_n(x/x_*)^n\) and similarly for \(W\).
The [initialization code](adjoint_start.cpp) uses
\[
 b_{n+3}=-\frac{x_*^3\sum_{j=0}^n W_j b_{n-j}}
                   {(n+1)(n+2)(n+3)}\qquad(0\le n\le N).
\]
The same quadratic input models and product rule propagate the
fixed-direction variation. Use the submultiplicative norm
\(\sup|f|+2^{-12}\sup|\delta f|\).
For the retained norm sums \(S_b,S_W\) and the previous bound
\(R_W\) for the omitted tail of \(W\), form
\[
 \begin{aligned}
 M_W&=S_W+R_W,\\
 E&=R_WS_b+
       \sum_{\substack{0\le i\le N,\ 0\le j\le N+3\\i+j>N}}
                    \|W_i\|\|b_j\|,\\
 d_*&=(N+2)(N+3)(N+4)-x_*^3M_W .
 \end{aligned}
\]
Require \(d_*>0\) and apply the
[adjoint remainder bounds](AXIS_ADJOINT.md#6-taylor-coefficients-and-explicit-remainder)
\[
        R_b=x_*^3 E/d_*,
        \qquad R_{b'}=x_*^2(E+M_W R_b)/((N+2)(N+3)).
\]
Add each bound to the value radius and 4096 times that bound
to the derivative radius. At the cut use
\[
 C=\sqrt{Q/2},\qquad L=b/G^2,\qquad J=2gPDG/b^2,\qquad
 p=C(G'/G+b'/b),\qquad H=C(b'/b-2G'/G).
\]
The reciprocal and square root operations retain the earlier
strict positivity checks.

The new signed sums contain at most 28 terms or 25 convolution
pairs. Counting the two coefficient updates for each quadratic
pair still gives fewer than 200 rounded operations along a signed
path before the \(2^{-44}\) error charge. The nonnegative residual
sum has at most \(25\cdot28\) products. The sums for \(M_W,E\)
therefore have fewer than 4096 rounded operations along a path
before the \(1+2^{-38}\) widening with the inherited additive
underflow guard. The final denominator and remainder operations
use interval arithmetic. No clipped state is differentiated.

## 4. Replay

Use Python 3 with assertions and Clang C++20 under the
[previous binary64 assumptions](EIGHTH_FLOW.md#5-replay-and-consequences).
The driver checks the three parent source digests and the digest of
the inserted adjoint code before generating the 13 C++ sources.
The first command checks bounds and the [record](fifteen_small_x_tiles.txt).
The second replays a tile per solver. The final two rerun all
integrations and compare the log.

~~~sh
python3 -B fifteen_small_x.py --audit fifteen_small_x_tiles.txt
python3 -B fifteen_small_x.py --sample fifteen_small_x_tiles.txt
python3 -B fifteen_small_x.py --jobs 6 --record fresh_fifteen_small_x.txt
cmp fresh_fifteen_small_x.txt fifteen_small_x_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| join | 30 | 97,436 | 73,955 | 1,625,073 | 2,236 | 23,684 | 22,813 | 26 |
| axis | 68 | 4,686,850 | 4,051,574 | 89,204,347 | 121,710 | 1,606,783 | 614,966 | 30 |
| low | 169 | 9,627,113 | 8,446,624 | 188,730,789 | 215,652 | 3,442,109 | 1,155,880 | 36 |
| floor | 32 | 1,178,108 | 966,253 | 22,065,685 | 30,866 | 361,459 | 196,745 | 29 |
| Total | 299 | 15,589,507 | 13,538,406 | 301,625,894 | 370,464 | 5,434,035 | 1,990,404 | 36 |
