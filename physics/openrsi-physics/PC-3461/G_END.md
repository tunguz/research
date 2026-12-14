# Excluding the last corner at the dominant \(g\) vertex

Use the regular, ordered, nonconstant stable half-lines of unit
inward slope in [the previous negative-direction proof](G_VERTEX.md).
Write \(P=P_i,\ D=K/(2gP),\ r=P+D,\ \lambda=P/r\).
Keep \(0<K<32/729\) and the direction \(c=\log(\widehat g/g)/V\)
at \(V=-\log t,\ t=g^2P/A,\ A=2m^3(1-m)\).

**Computer-assisted theorem.** For every angular constant in this
range and every \(c\le-1/3\), there is exactly one limiting shot and
it is simple at fixed \(K,c\). In fact the entire third row of the
[previous localization](G_VERTEX.md) is excluded. Every remaining
negative stationary shot must satisfy
\[
 \boxed{\quad g<1/8,\qquad 3V(c+1/3)>\log 11.\quad}
\]
This uses the full stable section, including any shots on components
missed by continuation. It is a limiting theorem outside Lean.

It suffices to exclude stationary shots when
\[
 g>1023/1024,\qquad r<2^{-40},\qquad P<2^{-1536},
 \qquad -171/512<c<-1/3.                                      \tag{1}
\]
The other two rows of the previous localization already have
\(3V(c+1/3)>\log 11\). Once there is no stationary shot on the
indicated ray, [properness and the count at large negative direction](TUBE.md#6-from-the-derivative-to-connectivity)
give the assertion.

Write \(\Theta=\widehat g^3/(g^2P)\),
\(\chi=d\log\widehat g/dU\) at fixed \(K\), and \(d=\chi-1/3\).
From the [axis identities](ALL_D.md#1-the-projection-in-jet-coordinates),
\[
 0\le d\le D/(3g),\qquad 3V(c+1/3)=\log(\Theta A/g^3).
\]
At fixed \(K\) the direction tested for stationarity is
\[
  \dot U=1,\qquad
  (\dot{\log g},\dot{\log P},\dot{\log D})
        =(\sigma,1-2\sigma,\sigma-1),\qquad \sigma=d+c+1/3.  \tag{2}
\]
The two terms in \(\sigma\) can nearly cancel. The proof separates
\(P\le r^2\), where a second cone handles this cancellation, from
\(P>r^2\), where the long approach to the vertex clarifies the
variation.

## 1. The shared incoming calculation

Use the physical time \(T\), variables \(R,G,a,L,p,J\), and
\(H=p-3a\) of [the vertex passage](VERTEX_FLOW.md#2-entry-in-six-physical-variables).
Primes denote \(T\)-derivatives. In particular
\[
 \begin{aligned}
 R'&=(3G-1)/2-R^2,&G'&=Ga,&a'&=G-1+L/2-Ra,\\
 L'&=LH,&p'&=Rp-p^2+3pa-3a^2,&J'&=-(p+H)J.
 \end{aligned}                                                \tag{3}
\]
Use exactly the [earlier \(A_+\) coordinates and block](VERTEX_FLOW.md#3-passage-and-the-cone)
in \((u,v,w,L,J)\). The signed cone we need is
\[
 Y=-\Delta u>0,\quad |\Delta v|,|\Delta w|\le Y/16,\quad
 |\Delta J|\le Y/512,\quad
 (256L)^{1/4}|\Delta\log L|\le2Y.                            \tag{4}
\]
The earlier invariance proof preserves the sign as well.
A stable shot entering the block must exit through \(L=1/256\).
There \(G\ge1-1/16-.004>.93\) as everywhere in the block.
The [earlier exit records](vertex_flow_tiles.txt) exclude every panel
of this face by state tests alone except index 2. Consequently
\[
                 -6/128\le u\le-5/128                       \tag{5}
\]
on a stable exit.

For the incoming calculation take the auxiliary tangent \(F\)
at fixed \(U,K\) with
\[
     F(\log g,\log P,\log D)=(-1,2,-1).
\]
It has \(F\lambda=3\lambda(1-\lambda)\) and
\(|F\log r|\le2\). The [new driver](g_end.py) uses the
[third-vertex series](G_VERTEX.md#1-two-tests-at-the-third-vertex)
with exactly these bounds. On the entire box
\[
 1023/1024\le g\le1,\qquad 0\le r\le 2^{-40},\qquad
 0\le\lambda\le1
\]
it excludes stability or certifies entry with \(L\le1/512\)
and tangent \(F\) in (4). Only positive data are asserted to be
actual shots. The calculation uses all 16 closed sixteenths of
\(\lambda\), each with the full \(g,r\) intervals.

On a stable shot it also certifies
\[
       G>.93 \ \text{from the axis to exit},\qquad
       T_{\rm in}<29.                                         \tag{6}
\]
Here are details of the path test. Through the axis cut at
\(\xi=3/16\), the program subtracts an upper bound on the sum of
the absolute nonconstant coefficients and tail of \(G\) from the
lower endpoint of \(g\), requiring the result to exceed .94.
The coefficients are scaled to the cut. Upward widening of the
nonnegative sum is the same as for the axis tails. Since
\(Q_{\xi\xi}=6G-2>-2\) and the axis has unit slope,
\(Q\ge\xi-\xi^2\). Integrating \(dT/d\xi=\sqrt{2/Q}\) gives
\(T<2\) at this cut. There are at most 215 steps of length
at most \(1/8\). At the start of each step in an accepted path,
\(R>.5,\ G>.97,\ a>-.05\). While \(G>.93\), \(R\) cannot
decrease through zero, and \(a'\ge-1\) whenever \(a\le0\).
Hence \(a\ge-.175\) and \(G\ge .97-.175/8>.93\) throughout
each step. This verifies (6) by continuation and the block bound.

## 2. The second cone when \(P\le r^2\)

Put \(Z_0(\log g,\log P,\log D)=(d,1-2d,d-1)\).
Equation (2) is the positive combination
\[
           Z_0+(-c-1/3)F .
\]
Integrate \(Z_0/r\) as the second tangent. On this region
\(\lambda\le r\), and the input bounds follow directly from
\[
 \frac{Z_0g}{r}=\frac{gd}{r}\in[0,1/3],\qquad
 \frac{Z_0\lambda}{r}=\frac{\lambda(1-\lambda)(2-3d)}r\in[0,2],
 \qquad \frac{Z_0r}{r}=-1+d+(2-3d)\lambda\in[-1,-1+3r].
\]
The volume solver uses \([0,3/8],[0,2],[-1-2^{-35},-1+2^{-35}]\),
respectively, with \(0\le\lambda\le2^{-40}\) and the same \(g,r\)
box as in §1. Here the test uses the physical tangent \(\Delta L\)
directly. No bound on \(\Delta\log L\) enters acceptance. On every
surviving path it certifies entry into the block with
\(L\le1/512,\ J\le1/65536\) and
\[
 B_0=-\Delta L>0,\qquad
 |\Delta u|\le B_0,\quad
 |\Delta v|,|\Delta w|\le B_0/4,\quad |\Delta J|\le B_0/64.  \tag{7}
\]
Both entries lead to the same exit. Indeed the increasing volume
\(G^3L\) is at most \(1/512\) at either entry and at least
\(.93^3/256>1/512\) at either exit. Both entries precede the
first exit, and \(L\) increases strictly inside the block.

To see invariance of (7), subtract the diagonal linear terms of
the \(u,v,w\) equations as in the [original proof](VERTEX_FLOW.md#3-passage-and-the-cone).
Put \(\nu=(\sqrt5-1)/2\). The [exact calculation](g_end_check.py)
bounds changes of \(H,p\) and of the three remainders in units of
\(B_0\), respectively, by
\[
              1.48,\quad 2.69,\quad .056,\quad .061,\quad .022 .
\]
These are sums of absolute monomials in the first partials on the
full block times the five cone widths in (7). Thus
\(B_0'/B_0\ge .97-1.48/256>.96\). At the \(u\) boundary
the absolute growth divided by \(B_0\) is at most
\(\nu+.056<.96\). At the \(v,w\) boundaries the diagonal rates
\(-1-\nu,-1\) dominate the remainders. On the \(J\) boundary
the outward rate divided by \(B_0\) is at most
\(-1.87/64+4.17/65536<0\), using \(J'<0\).
All inequalities preserve the sign of \(\Delta L\).

At exit scale the second vector by a positive factor to give
\(\Delta L=-1/256\). Add the physical vector field divided by
\(H\), obtaining \(\widetilde\Delta L=0\). This changes the
vector by a tangent to the stable manifold. By (5) and the
[block bounds](VERTEX_FLOW.md#3-passage-and-the-cone),
\[
 \begin{aligned}
 -\widetilde\Delta u&\ge(5\nu/128-.0008)/1.03-1/256>.018,\\
 |\widetilde\Delta v|&\le((1+\nu)/512+.0012)/.97+1/1024,\\
 |\widetilde\Delta w|&\le(1/512+.0004)/.97+1/1024,\\
 |\widetilde\Delta J|&\le2.13/(65536\cdot .97)+1/(256\cdot64).
 \end{aligned}
\]
Consequently both the adjusted vector and the vector from (4)
lie in the common cone
\[
 Y=-\Delta u>0,\qquad |\Delta v|,|\Delta w|\le3Y/8,\quad
 |\Delta J|\le Y/64,\quad |\Delta L|\le Y/128 .              \tag{8}
\]
The new exit test covers the whole panel (5) with (8), using
the original [exit integration](VERTEX_FLOW.md#4-the-exits-and-verification)
with only the tangent radii enlarged. It excludes stability or
proves transversality for every such tangent. The solver reverses
the sign to normalize \(\Delta u=1\).

The two tangents are transported from the same base trajectory.
Choosing different cut times changes them at the shared section
only by multiples of the physical flow. Positive combinations of
the two rays still satisfy (8), so adding back any such multiples
preserves transversality of (2).

## 3. Long approach when \(P>r^2\)

Put \(\rho=-\log r,\ \tau=\rho/8\). By (1),
\(r<2^{-768},\ \rho>520,\ \tau>65\). Also \(V<2\rho\), since
\(g^2/A>1\). From \(\Theta A/g^3<1/7\) and \(d\le r/(3g)\),
\[
       -\sigma>\frac{\log7}{6\rho}-\frac r{3g}>
                   \frac1{4\rho}.
\]
Multiply (2) by \(a_*=-1/\sigma\). Thus
\[
 \Delta(\log g,\log P,\log D)=(-1,2+a_*,-1-a_*),
             \qquad 0<a_*<4\rho.                             \tag{9}
\]
We prove (4) for this tangent at time \(\tau\). All variations
in the rest of the proof are at fixed physical time from the axis.

### Bounds on the unvaried trajectory

Until the exit of §1 set
\[
 X=1-G,\quad B=-a,\quad Y_0=\coth T-R,\quad
 M=L/r,\quad S=Lp/(r\sinh T).
\]
From (3) and the [regular series](NEGATIVE_JETS.md#4-enclosures-at-and-beyond-the-axis)
we have
\[
 \begin{aligned}
 X'&=GB,& B'&=X-L/2-RB,&Y_0'&=3X/2-(R+\coth T)Y_0,\\
 M'&=S\sinh T+3BM,& S'&=-Y_0S-3B^2 M/\sinh T,\\
 B(0)&=Y_0(0)=0,& M(0)&=\lambda/g,&
 S(0)&=\frac{\lambda(6g+P/g-4)+2(1-\lambda)}{4g}.
 \end{aligned}                                                \tag{10}
\]
In particular \(S\ge0\) by \(p\ge0\), and
\(.94<R\le\coth T\) by the Riccati equation and (6).

One has \(0\le B\le X\). For the lower bound put \(D_1=L/2-X\).
While \(G>.93\), the quadrant \(a\ge0,\ D_1\ge0\) is forward
invariant because \(a'=D_1-Ra\) and
\(D_1'=Lp/2+a(G-3L/2)\) with \(L\le1/(8G^3)\).
There \(G\) cannot decrease and so cannot tend to \(m<1/2\).
If \(a>0\) on any open interval beginning at a zero or at the
axis, \(a'>0\) somewhere in that interval, hence \(D_1>0\)
there. This is impossible for a stable shot. At \(B=X\) one
has \(B'-X'=X(1-R-G)-L/2<0\), proving the upper bound.

Equation (10) gives \(0\le S\le S(0)<1\) and \(M\le2e^T\)
by comparison, since \(B\le.07\). Thus the exit with \(L=1/256\)
occurs no earlier than \(\rho-\log512>\rho/2\). In particular
\(\tau\) is inside the block by (6). To bound the state back to
the axis, put \(F_0=X+B/2\). For \(T\ge1\),
\(R\le\coth1<1.32\), hence
\[
       F_0'=X/2+(G-R/2)B-L/4
                       \ge F_0/2-r e^T/2 .
\]
Integrate backwards from \(\rho/2\), where \(F_0\le.105\).
On \(1\le T\le\tau\),
\[
 X\le .105 e^{-(\rho/2-T)/2}+r e^{T/2+\rho/4}
          < \epsilon:=e^{-\rho/6}<10^{-37}.
\]
Since \(X\) is increasing weakly, this holds down to zero. Then
\(B\le\epsilon\min(T,1)\) and \(Y_0\le\epsilon\) by (10).

For \(0<T\le\tau\), use \(e^T\min(T,1)/\sinh T<3\).
Thus \(0\le-S'\le\epsilon+18\epsilon^2\), and (10) gives
\[
 |S-1/2|\le(4+2\tau)\epsilon<10^{-25},\qquad
 |M-\lambda-(\cosh T-1)/2|<10^{-22}\cosh T .
\]
The second bound integrates \(M'\) using \(M\le2e^T\).
Consequently on \(15\le T\le\tau\),
\[
 M\ge e^T/5,\quad |p-1|<10^{-5},\quad
 |R-1|<10^{-10},\quad J\le100e^{-2T}.                      \tag{11}
\]
Indeed \(p=S\sinh T/M\) and
\(J=2g\lambda(1-\lambda)/(G^3M^2)\).

### Variation through time \(\tau\)

Use \(x=\Delta X,\ b=\Delta B,\ y=\Delta Y_0\), and
\(l=\Delta L/r,\ s=\Delta(Lp)/(r\sinh T)\), dividing **after**
varying. These variables satisfy
\[
 \begin{aligned}
 x'&=Gb-Bx,& b'&=x-rl/2-Rb+By,& y'&=3x/2-2Ry,\\
 l'&=s\sinh T+3Bl+3bM,&
 s'&=-Y_0s-yS-(3B^2l+6BbM)/\sinh T.
 \end{aligned}                                               \tag{12}
\]
At zero \(x=g,\ b=y=0,\ |l|\le6\rho,\ |s|\le20\rho\).
Indeed (9) gives \(|\Delta P|,|\Delta D|\le5\rho r\).
Use \(L(0)=P/g\), then differentiate
\(rS(0)=[P(6g+P/g-4)+2D]/(4g)\) before dividing by \(r\).
The latter estimate uses \(|6g+P/g-4|<3\).

The following bounds hold through \(\tau\).
\[
 .99<x\le e^T,\quad 0\le b,y\le x,\quad
 |l|\le1000\rho e^{2T},\qquad |s|\le100\rho e^T.             \tag{13}
\]
For the continuation check, the bounds on \(b,y\) give
\(ge^{-\epsilon T}\le x\le e^T\). The proposed bound on
\(l\) gives \(r|l|/x\le\epsilon\). Thus both lower boundaries
of \(b,y\) point inward, and at \(b=x\) or \(y=x\) respectively
the excess derivatives divided by \(x\) are bounded above by
\[
     1-R-G+2B+\epsilon/2<0,\qquad 3/2-2R+B<0.
\]
The axis singularity causes no initial sign issue. The regular
solutions of the \(b,y\) equations with zero initial values
have positive integrating factors proportional to \(T,T^2\)
near zero, and positive forcings there.
On the \(s\) boundary the outward derivative is at most
\((1+18\epsilon+9000\rho\epsilon^2)e^T<2e^T\).
On the \(l\) boundary it is at most
\((50\rho+3000\epsilon\rho+6)e^{2T}\).
These prove (13).

Write \(\beta=b/x,\ \gamma=y/x,\ f=x'/x=G\beta-B\) and
\(q=3/(2(2+\nu))\). From (12),
\(\beta'=1-rl/(2x)-(R+f)\beta+B\gamma\).
By (11)–(13), for \(T\ge15\) up to \(\tau\),
\[
 |\beta'-(1-\beta-\beta^2)|<10^{-8},\qquad
 \gamma'=3/2-(2R+f)\gamma.
\]
The difference \(\beta-\nu\) has damping coefficient
\(1+\nu+\beta>1.5\), so \(|\beta-\nu|<10^{-6}\) from time 28.
From then \(2R+f>2\) and
\(|(2R+f)q-3/2|<2\cdot10^{-6}\). Thus
\(|\gamma-q|<10^{-5}\) from time 36.

Finally put \(\pi=\Delta p/x\). Differentiating (3),
\[
    \pi'=(R-2p-3B-f)\pi-p\gamma-(3p+6B)\beta.
\]
At time 15, \(\pi=(s\sinh T-pl)/(Mx)\) has absolute value
at most \(10^4\rho e^{15}\). Through time 36 this bound persists
since the coefficient of \(\pi\) is below \(-.99\) and the forcing
has magnitude below 5. Thereafter the coefficient is below
\(-1.6\). Using \(q+3\nu=3(1+\nu)/2\), the equation for
\(\pi+3/2\) has forcing of magnitude below .0002. Thus at \(\tau\)
\[
 |\pi+3/2|\le(10^4\rho e^{15}+2)e^{-1.6(\tau-36)}
                +.0002/1.6<.001 .
\]

By (11) and (13), \(|\Delta\log L|=|l|/M\le5000\rho e^\tau\).
Hence
\[
 (256L)^{1/4}|\Delta\log L|\le25000\rho e^{-3\rho/32}<10^{-10},
 \qquad
 |\Delta J|/x\le100(4+11000\rho)e^{-\tau}<10^{-10}.
\]
The second inequality uses \(J=K/(G^3L^2)\) with \(K\) fixed.
Thus the four components of \(\Delta(R,p,L,H)/x\) differ by
less than .002 each from
\[
               (-q,-3/2,0,-3/2+3\nu).
\]
This is the negative first column of the block basis. The inverse
has absolute row sums below 3, so \(-\Delta u>.994x\) and
\(|\Delta v|,|\Delta w|<.006x\). This proves (4). Its exit test
excludes stationarity, completing the second case.

## 4. Verification

Use Python 3 with assertions, SymPy and Clang C++20 under the
[arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The new integrations retain the axis, physical and rounding
enclosures from [the third-vertex grids](G_VERTEX.md#1-two-tests-at-the-third-vertex)
and [the original exit calculation](VERTEX_FLOW.md#4-the-exits-and-verification).
All new axis velocity bounds are dyadic. The only extra series
sum for the state is the absolute sum of the 30 nonconstant
coefficients and tail, widened by the existing positive-sum rule.
The derivative matrices and both state and tangent frame changes
are unchanged. Any undecided trial requires subdivision. Reaching
a depth or work limit fails the panel.

The [algebra checker](g_end_check.py) checks the volume cone, the
time shift, tangent decomposition, regularized equations, numerical
margins and saved grid counts. It also checks
the index of the sole possible exit panel in the earlier record.
Use the [earlier replay](VERTEX_FLOW.md#4-the-exits-and-verification)
to regenerate that record. The final two commands below repeat all
new interval integrations and compare the [saved rows](g_end_tiles.txt).

~~~sh
python3 -B g_end_check.py
python3 -B g_end.py --sample g_end_tiles.txt
python3 -B g_end.py --jobs 3 --record fresh_end.txt
cmp fresh_end.txt g_end_tiles.txt
~~~

| Solver | Tiles | Nodes | Cone | Exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| incoming | 16 | 49,886 | 16,857 | 8,094 | 4,574,562 | 15 |
| volume | 1 | 39 | 8 | 12 | 3,813 | 7 |
| exit | 1 | 10,111 | 3,619 | 1,437 | 824,023 | 17 |

Rows give the zero-based solver index, executable arguments, then
the five columns from nodes to depth. The counts include rejected
trials and exclude the earlier calculations.
