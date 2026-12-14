# Separation of the low-volume jets

Use the regular nonconstant stable shots with ordered axes and unit
inward slope in [the ratio proof](RATIO_FLOW.md). Let
\[
\begin{gathered}
 1/3<m<1/2,\quad \eta=1-2m,\quad
 K=8m^3(1-m)^2\eta=2gPD,\qquad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i,\quad D=D_0,\quad
 t=g^2P/A,\quad t_D=\eta^2(1-m)/(2m^3),\quad S=t/t_D,\quad V=-\log t.
\end{gathered}
\]

**Computer-assisted separation.** If \(t\le1/768\), \(S\ge8\)
and \(g\le1/2\), exactly one row applies.
\[
\begin{array}{c|c|c|c}
 &\text{jet bounds}&\text{direction}&\text{variation}\\ \hline
 D & P<\min(1/16,1/S),\quad D>1/4
    & 3Vc<-\log 2 & -\dot D>D/3\\
 P & P>3/4,\quad D<1/\sqrt{12S},\quad g<1/64
    & 3Vc>\log 6 & -\dot P>P\log(3/2)/V
\end{array}                                                     \tag{1}
\]
In the second row \(P>1\) if \(S\ge16\). Thus \(X=\sqrt{2m(1-m)/P}\)
is either above \(8/3\) or below \(\sqrt{2/3}\).
The dot denotes the fixed-\(K,c\) variation with \(\dot U=1\),
\(U=\log(g^2P)\). The conditions on \(g,t\) are automatic for
remaining stationary shots when \(K\ge 2^{-44}\), by
[the ratio theorem](RATIO_FLOW.md) and
[the negative ray cut](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions).
There is no lower bound on \(K\) for (1) itself.

Three vertex neighborhoods also have explicit estimates, with
**no** restriction on \(g,t,S\) beyond stability.
\[
\begin{aligned}
 g,D\le1/128 &\ \Longrightarrow\ P>3/2,\\
 g,P\le1/128 &\ \Longrightarrow\ D>3/4,\\
 P\le1/128,\ D\le1/16 &\ \Longrightarrow\ g>3/4 .
\end{aligned}                                                    \tag{2}
\]
These inequalities and the estimates below restrict the possible
shots and their input tangents. They do not imply transversality at
the far end. The interval part is outside Lean.

## 1. A scalar barrier with no inverse volume

At every positive inward coordinate \(x\) a stable shot satisfies
\[
             GQ_x+QG_x+2G\sqrt{QG}>0.                           \tag{3}
\]
In [physical time](MIDDLE_FLOW.md#2-what-is-propagated) write
\(C=\sqrt{Q/2}\), \(dx/dT=C\), \(R=Q_x/(4C)\),
\(a=(\log G)'=(p-H)/3\), \(\rho=R+a/2\), with primes in \(T\).
The flow and energy identity give
\[
 a'=G-1+L/2-Ra,\quad R'=(3G-1)/2-R^2,\quad
 Z=p^2-3pa+3a^2,\qquad
 6G=4-L-J+4Rp-2Z.
\]
Putting \(u=\rho/\sqrt G\) gives
\[
 \sqrt G\,u'=G/2-\rho^2+Rp-Z/2-J/4 .
\]
For \(\rho\le0\), since \(p\ge0\),
\[
 Rp-Z/2=\rho p-(p-a)^2/2-a^2\le0.
\]
As \(J>0\), one has \(u'<0\) throughout \(u\le-1/\sqrt2\).
A trajectory there cannot approach the positive equilibrium,
where \(u>0\). Multiplying \(u>-1/\sqrt2\) by the positive
factors gives (3).

The check uses only \(h=GQ_x+QG_x<0\) and \(h^2>4G^3Q\) as
sufficient conditions for exclusion. No interval needs to divide
by \(G\) or by volume. The weaker test \(Q_x<0,\ Q_x^2>8Q\)
is also sufficient by \(R\ge-1\).

## 2. Closed scalar covers

Direct substitution gives
\[
                 PD^2=16m^6(1-m)^2/S<1/(16S).                  \tag{4}
\]
The strict inequality uses monotonicity of \(m^3(1-m)\) up to \(1/2\).
Also \(t\le1/768\) implies \(6144g^2P\le1\).
Each of the following closed boxes has no stable shot, imposing
\(6144g^2P\le1,\ 16NPD^2\le1\) only for rows with \(N>0\).
The integer entries give bounds in units of \(1/128\).
The lower ends for \(g,D\) are zero.

| \(128g_{\max}\) | \(128P_{\min}\) | \(128P_{\max}\) | \(128D_{\max}\) | \(N\) | Nodes | Axis attempts | Trial steps | Depth |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0 | 8 | 32 | 8 | 10,017 | 9,594 | 120,788 | 17 |
| 64 | 8 | 96 | 48 | 8 | 45,851 | 43,312 | 612,721 | 23 |
| 64 | 96 | 128 | 32 | 16 | 11,795 | 11,109 | 243,137 | 20 |
| 1 | 0 | 192 | 1 | 0 | 16,313 | 16,310 | 384,806 | 18 |
| 1 | 0 | 1 | 96 | 0 | 2,125 | 2,125 | 51,737 | 13 |
| 96 | 0 | 1 | 8 | 0 | 3,325 | 3,322 | 50,471 | 18 |

For example at \(P\ge1/16,\ S\ge8\), (4) gives
\(D<1/\sqrt8<3/8\), so the second row forces \(P>3/4\).
The third then gives the stronger bound when \(S\ge16\).
At \(P<1/16\) the first forces \(D>1/4\).
The other jet bounds in (1) follow from (4) and the bound on \(g^2P\).
The final three rows give (2) directly.

Run the [verifier](verify_jet_separation.py) in this directory.

~~~sh
python3 -B verify_jet_separation.py
~~~

The generated C++ digest in the replay was
~~~text
3535dd4d1721d84f7e4981487d8aadb2931c662c7359e368b9762212c9d1224c
~~~
The verifier pins the [scalar parent](ninth_flow.py), index 8,
and uses the [same binary64 assumptions](MIDDLE_FLOW.md#6-arithmetic-and-replay).
It uses the [polynomial flow](FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
from \(x=1/8\), Taylor order 16 at the axis and 13 in finite
propagation, with at most 48 steps before subdivision.
For all six rows it selects the constant \(1/8\) as an upper
bound for \(A\). The inherited cuts are the axis jet inequality
\(g/2+3P/16+D/48\le1\), \(g^2P\le1/8\), \(K\le32/729\)
(with a relaxed upper bound .043896), and the finite tests
\(0<G<1,\ Q>0,\ 0<B(x)<1/8,\ B_x(x)\ge0\).
The extra cuts are the two conditional ones above the table and
the two scalar tests in §1. An enclosure with lower bound on
\(G\) below zero can continue because neither the polynomial
system nor any finite exclusion divides by \(G\). The argument
only needs to retain the regular stable subset. Every accepted
leaf violates a necessary inequality. Failure of continuation or
inconclusive tests require subdivision, and the driver fails if
the depth or work limit leaves any unresolved box.

## 3. Quantitative normalization of the tangent

Write \(v=\widehat g\) for the affine jet. By the
[jet identities](ALL_D.md#1-the-projection-in-jet-coordinates),
\[
\begin{gathered}
 T=\frac{2(1-v)g}{D+2(1-v)g}=\frac{v^3}{g^2P},\quad
 \chi=\frac{2-T}{3+v(1-T)/(1-v)},\qquad
 3Vc=\log\frac P{g+D/[2(1-v)]},\\
 \sigma=\chi+c,\qquad
 (\dot{\log g},\dot{\log P},\dot{\log D})=(\sigma,1-2\sigma,\sigma-1).
\end{gathered}                                                     \tag{5}
\]
Here \(v<1/18\) by \(v^3<1/6144\), and \(V>\tfrac{13}2\).
In the \(D\) row of (1), \(D>4P\), whence \(3Vc<-\log2\)
and \(\sigma<2/3\). Normalizing to \(\Delta D=-D\) gives
\(|\Delta r|\le2r,\ |\Delta\lambda|\le3/4\) for \(r=g+P\),
\(\lambda=g/r\) as in [the axis chart](AXIS_ADJOINT.md#5-quantitative-signs-of-the-dominant-jet-variations).

In the \(P\) row put \(r=g+D,\ \lambda=g/r\) and
\(\alpha=\lambda+(1-\lambda)/(2(1-v))\le1\).
Since \(r<1/64+1/\sqrt{96}<1/8\), (5) gives \(3Vc>\log6\).
For \(\Gamma=1/(2\sigma-1)\), \(\Delta=\Gamma\,\dot{\ }\),
the stronger tangent bounds are
\[
 \begin{aligned}
 &2\sigma-1>\log(3/2)/V,\qquad \Delta P=-P,\\
 &0\le\Delta\lambda\le5,\qquad
 |\Delta r|\le\frac r2\left(1+\max\left\{\frac{65}3,
                   \frac52\log\frac8{3r^2}\right\}\right).       \tag{6}
 \end{aligned}
\]
In fact \(\Delta\lambda=\Gamma\lambda(1-\lambda)\),
\(\Delta r=r[1/2+\Gamma(\lambda-1/2)]\). The bound on the right
increases on \(0<r<1/8\) and tends to zero at zero.

To verify (6), \(T\le2\lambda/(1+\lambda)\). For \(\lambda\le1/4\)
this gives \(\chi\ge(8/5)/(3+1/17)=34/65\). Thus
\(2\sigma-1\ge3/65+2c>\log(3/2)/V\), and
\(\Delta\lambda\le(65/3)(3/16)<5\). For \(\lambda\ge1/4\),
\[
 \chi-1/3\ge \frac{25}{78}(1-T)\ge\frac{25}{156}(1-\lambda),
 \quad
 3V(c-1/6)=\log\frac{\lambda P^{3/2}}{\alpha\sqrt A}
          >\log(\lambda/\alpha)+\tfrac32\log(3/2).
\]
Use \(\log(\lambda/\alpha)\ge-b(1-\lambda)\) with \(b=2\)
on \([1/4,1/2]\) by concavity of \(\log\lambda\), and \(b=18/17\)
on \([1/2,1]\) by \(\log(1+y)\le y\) and \(1/(2(1-v))\le9/17\).
It follows that
\[
 2\sigma-1>\frac{\log(3/2)}{V}+
           \left(\frac{25}{78}-\frac{2b}{3V}\right)(1-\lambda).
\]
The coefficient exceeds \(1/10\) on the first interval and \(1/5\)
on the second, giving \(\Delta\lambda\le5\) on both. Finally
\(V\le\log(8/(3r^2))\) for \(\lambda\ge1/4\) and
\(\log(3/2)>2/5\), proving (6).

## 4. Uniform approach to the face, including a growing range of ratios

Take \(125/256\le m<1/2\), \(S\ge1,\ t\le1/768\).
There is no hypothesis on \(g\) in this section. Then
\[
 \begin{aligned}
 \frac{11}{200S}<PD^2<\frac1{16S},\quad
 & \frac{g}{D}=\frac{\eta S}{4m^3}<\frac{11}5\eta S,\\
 0<\frac13\log(2P/D)-Vc &<2\eta S,\qquad
 0<2/3-\chi<2\eta S.                                      \tag{7}
 \end{aligned}
\]
Indeed the first bounds follow by direct substitution and (4).
Next \(T\le2g/D\) and \(v^3=T\eta^2(1-m)^2 S\) imply
\[
 v\le\left(\frac{(1-m)^2}{2m^3}\right)^{1/3}\eta S^{2/3}
          <\frac{21}{20}\eta S^{2/3}.
\]
For \(w=v/(1-v)\), this gives \(w<9\eta S/8\) since \(v<1/18\).
The first error in (7) is \(\log(1+w+2g/D)/3\). The second is
at most \(T/3+2w/9\) by (5), proving both estimates.

Thus for bounded \(S\) all limiting jets lie on the open \(g=0\)
face. In fact \(D<4,\ P<11/4\) and the first inequality of (7)
bound both positive jets away from zero. On a convergent sequence
with \(m\to1/2,\ S\to S_0\), the limiting jets satisfy
\(PD^2=1/(16S_0)\). The fixed-direction tangent has the uniform
expansion
\[
 (\dot{\log P},\dot{\log D})
 =(-1/3,-1/3)+(-2,1)\frac{\log(2P/D)}{3V}
            +O(\eta S).
\]
The correction and the explicit errors in (7) apply before the
limit. The [open-face theorem](TAIL_FACES.md) concerns the limit.

The same jet bounds give \(1/(640S)<2P/D<40\sqrt S\) by (7), so
\[
 \frac23-\frac{\log(640S)}{3V}-2\eta S(1+1/V)
         <\sigma<\frac23+\frac{\log(40\sqrt S)}{3V}.             \tag{8}
\]
For example, throughout the wedge
\[
         0<\eta\le 2^{-48},\qquad 1\le S\le\eta^{-1/2}
\]
both \(g<1/2\) and \(t<1/768\) are automatic, and
\[
         65/128<\sigma<3/4,\qquad
           -\dot P>P/64,\qquad -\dot D>D/4 .
\]
Indeed with \(b=\log_2(1/\eta)\ge48\),
\(V/\log 2=\log_2(2m^3/(1-m))+2b-\log_2 S>3b/2-3/2\).
Use \(\log_2 640<19/2,\ \log_2 40<11/2\).
The two logarithmic errors in (8) are bounded by
\((b+19)/(9b-9)\) and \((b/2+11)/(9b-9)\), respectively.
Both decrease with \(b\), and the remaining error is below
\(4\cdot 2^{-24}\). Also \(g<9\eta S\) by the bound on \(D\).

More generally, for \(0\le a<2/3\) and \(1\le S\le\eta^{-a}\),
(8) implies that \(\sigma\) stays uniformly inside \((1/2,3/4)\)
for sufficiently small \(\eta\) depending on \(a\). The two limiting
error bounds are \(a/[3(2-a)]\) and \(a/[6(2-a)]\), respectively.
The tangent tends uniformly to the radial one if
\(\log S=o(\log(1/\eta))\). Neither the signs nor this radial
approximation alone can exclude a tangency on a degenerating
vertex passage.

## 5. Isolation within \(1/128\) at all three vertices

Sharper bounds hold when **each** indicated minor jet is at most
\(2^{-20}\), again without cuts on \(K,t,S\).
\[
 \begin{aligned}
 g,D\le2^{-20}&\ \Longrightarrow\quad 1299/512<P<1303/512,\\
 g,P\le2^{-20}&\ \Longrightarrow\quad 789/512<D<793/512,\\
 P,D\le2^{-20}&\ \Longrightarrow\quad 127/128<g<1 .
 \end{aligned}                                                   \tag{9}
\]
In particular the same bounds apply when the sum of the two
minor jets is at most \(2^{-20}\). Each limiting vertex jet of a
sequence of such shots lies in the corresponding closed interval.

### A scalar polynomial system in physical time

When \(Q\) becomes large the unscaled scalar coordinates are poorly
conditioned. Instead put \(w=\sqrt Q,\ dx/d\tau=w\), and define
\[
       r=Q_x/w,\quad f=wG_x,\quad y=QG_{xx},\quad s=wQG_{xxx}/G .
\]
In this subsection \(r\) is a flow variable. The first slot \(q\)
of the six-component box is the constant one. Differentiation of
the [scalar equations](FLOOR.md#2-a-polynomial-flow-from-the-first-cut)
gives, in \(\tau\),
\[
 \begin{aligned}
 q'&=0,& r'&=6qG-2q-r^2/2,& G'&=qf,\\
 f'&=qy+rf/2,& y'&=Gs+ry,& s'&=-3rs/2-10qy .
 \end{aligned}
\]
For example \(w'=Q_x/2=rw/2\), and \(s=w(QG_{xxx}/G)\),
which gives the factor \(-3/2\) in the last equation.
Unlike the time used in §2, \(\tau\) extends to infinity along
the stable shot since \(Q\le x+2x^2\).

With \(q=1\) this lets the code reuse the finite tests in §2.
Indeed \(G r+q f=(GQ_x+QG_x)/w\). The two tests in §1 become
\(G r+q f<0,\ (G r+q f)^2>4G^3q\) and \(r<0,\ r^2>8q\),
respectively. The [volume expressions](FLOOR.md#3-three-tests-at-interior-cuts)
evaluated with slots \((q,r,G,f,y,s)\) give \(B\) and \(w B_x\)
by substitution. Both scaling factors preserve signs.

### Replay

~~~sh
python3 -B verify_jet_vertices.py
~~~

The [vertex verifier](verify_jet_vertices.py) pins the generated
C++ digest in §2. It changes only the main boxes and the following
parts of the finite calculation.

* At \(x=1/8\) apply the above transformation to the interval center
  evaluation and to the interval evaluation with three partials over
  the entire input box. Thus the mean-value and frame arguments are
  unchanged. A square root or quotient without a positive denominator
  bound requires subdivision.
* Use the displayed quadratic system with step \(3/16\), at most 128
  steps per trial. In the degree 13 Taylor calculation replace each
  product by convolution as usual. In the positive tail majorant
  use each of the nine displayed quadratic terms with its absolute
  coefficient, plus the inherited absolute linear term \(2q\).
  There are at most two product convolutions in an output component,
  each with at most 13 products at any one order. The signed and
  nonnegative accumulation lengths remain inside the
  [same rounding budgets](MIDDLE_FLOW.md#6-arithmetic-and-replay).

The terminal counts below exclude the entire complement of (9)
in \(0<g<1,\ 0<P<11/4,\ 0<D<4\) for each indicated pair of
minor jets. The interval endpoints in the second column are in
units of \(1/512\). The generated C++ digest was

~~~text
4ce0812635473417d7be4740e919d7fe80e6a0d84cb37506e3f0febff8101c8b
~~~

| Jet | Excluded closed interval | Nodes | Axis attempts | Trial steps | Depth |
|---|---|---:|---:|---:|---:|
| \(P\) | 0–1299 | 48,973 | 48,966 | 2,391,972 | 26 |
| \(P\) | 1303–1408 | 17 | 17 | 232 | 6 |
| \(D\) | 0–789 | 791 | 791 | 27,051 | 15 |
| \(D\) | 793–2048 | 59 | 59 | 867 | 11 |
| \(g\) | 0–508 | 3,035 | 3,032 | 86,982 | 17 |

## 6. A uniform negative direction bound when \(P\le2/9\)

For all regular nonconstant stable shots, with no additional
restriction on \(g\) or \(K\),
\[
 \boxed{\quad P\le2/9,\quad S\ge2,\quad t\le1/65536
    \quad\Longrightarrow\quad
    P<3/64,\quad g+D/2>8P,\quad cV<-\log 2<-2/3 .\quad}       \tag{10}
\]
In particular \(X>16/(3\sqrt3)>3\). This improves the separation
in (1) on this part of the negative side. The bound on \(cV\)
also applies for \(2\le S<8\).

Use the scalar cover of §2 on
\[
 0\le g\le1,\qquad 0\le P\le1/4,\qquad 0\le D\le4.
\]
Restrict to \(9P\le2,\ 32PD^2\le1,\ 524288g^2P\le1\), necessary
by (4) and \(A\le1/8\). The additional set to be excluded is the
union of \(2g+D\le16P\) and \(64P\ge3\) inside this restriction.
Consequently a box meeting the three necessary inequalities can be
discarded without propagation only if it satisfies both strict
opposite inequalities or violates an inherited necessary condition.
All leaves pass these cuts or the finite scalar exclusions. This
proves both jet inequalities in (10). From (5),
\[
       3Vc=\log\frac{P}{g+D/[2(1-v)]}
             <\log\frac{P}{g+D/2}<-\log8 .
\]
Finally \(\log2=2\operatorname{atanh}(1/3)>2/3\).

The [same replay](verify_jet_separation.py) now runs this calculation
after the six boxes of §2. Only the conditional algebraic tests and
input box change. The last row gave 43,337 nodes, 37,155 axis attempts,
1,024,070 trial steps, 15,494 finite exclusions and 6,175 algebraic
cuts, with maximum depth 31. The generated C++ digest for this row was

~~~text
8ccf187fe1ab87fb98a4bedcab960dfdcf03366f6264d0ff92aa39557cb3da19
~~~
