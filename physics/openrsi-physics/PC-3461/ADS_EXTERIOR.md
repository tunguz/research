# Complete stable-cap test over an explicit near-extremal interval

Use the proper coordinate \(s\) given by \(x_s=\sqrt Q\), normalize
\(Q(0)=0,\ Q_x(0)=1\), and suppose a regular cap tends to \(E_+\).
Put \(d_0=(11/64)^2\) and
\[
 d=\gamma=\sqrt{3m-1},\quad z=d^2,\qquad
 1/3<m<1/2,\quad K=m^3[2(1-m)]^2\,2(1-2m).
\]

**Theorem.** If \(0<\gamma\le d_0\), every such cap has
\[
       -u_i<10\gamma^2,\qquad |e_i|<\tfrac74\gamma^{3/2}
\]
at the regular axis, and the analytic stable test has nonzero
gradient at fixed \(K\). Here \(u,e\) are the physical variables
of [the canonical test](ADS_CANONICAL.md).

The new point is the absence of an initial smallness assumption.
We prove the input bounds of [the inner theorem](ADS_INNER.md)
by following the solution **backwards** from its positive end.
Only the short interval \(0\le x\le1/4\) needs an additional
[finite check](verify_ads_exterior.cpp). The check starts at
the regular axis and avoids any long integration. The inner theorem
then gives both strict inequalities and transversality.

## 1. Backwards estimates

Use [the canonical equations](ADS_CANONICAL.md#1-coordinates-and-criterion)
in \(dt=d\,e^\chi ds\), with primes denoting \(t\)-derivatives.
We recall the notation
\[
 \begin{gathered}
 L=P/G,\quad J=K/(G^3L^2),\quad L_0=2(1-m),\quad
 u=\log\frac{G^3 L}{m^3 L_0},\quad
 e=-\tfrac12\log\frac{P}{mL_0}+a u/3,\\
 a=3m/(4-2m),\qquad b=a^2/6+1/8,\qquad
 \rho=1/2-a/3,\qquad \chi=ae-bu,\\
 U=u/z,\quad E=e/z,\quad M=-U,\quad p=U',\quad Z=dE',
 \quad R=(\log(e^\chi\sqrt Q))',\quad r=d R,\\
 n=-X=M-\tfrac34 z E^2,\qquad
 Y=p+\tfrac32 d E(Z+rE/2),\qquad
 D=e^{-2\chi}(6G+L+J-4)/z^2 .
 \end{gathered}
\]
Here \(n\) is a continuous variable, unrelated to the nodal count.
We have \(M,p\ge0,\ M'=-p\). If either vanishes at a finite
positive time the cap is homogeneous in \(G,L\), by monotonicity
of \(p/(e^\chi\sqrt Q)\), the equations, and the limit. We can
assume \(M,p>0\) throughout.

Starting at large time, continue backwards while
\[
           M\le10,\qquad |e|\le0.055,\qquad r\le1.7.
\]
We claim that throughout this region
\[
         M<8.85,\quad |e|<0.0075,\quad
         Y<4.65,\quad p<7.1.                              \tag{1}
\]
Use (2), (3), (5), (6) and the estimates for \(H_0\) in
[the inner proof](ADS_INNER.md), with \(\lambda=1\). These
differential estimates are pointwise and use no bound on the
initial data beyond the indicated ranges of the variables. In
particular \(R'=D_U/2-R^2\le1-R^2\), hence \(R\ge-1\) by
forward continuation to \(R=1\). We have
\[
 \begin{aligned}
 &p'=D-Rp,\qquad 2Rp=D+3Z^2,\\
 &2RY=D+3(Z+rE/2)^2+\tfrac34 r^2 E^2,\qquad
 n'=-Y+\tfrac34 zR E^2,\\
 &D\ge-2M+8.65 E^2,\qquad
 D\ge-2M+0.36 M^2+8.6E^2\ge-2.8+8.6E^2,\\
 &\left|Y'+n-\eta n^2/4+\tfrac34 zR^2E^2\right|
    \le z\left(0.04|n|^3+0.14M^2|E|+2.9|E|^3\right),\\
 &\eta=6m(1-m)/(2-m),\qquad |\eta/4-1/5|\le0.0005.        \tag{2}
 \end{aligned}
\]
For the second lower bound on \(D\), use
\(0.55 zM^2|E|\le0.005M^2+0.05 E^2\) in Taylor's formula.
For the equation for \(Y\), expand \(D_0(X)\) to degree two,
using \(|D_{UUU}|\le0.47z\). We check \(X\le2\) before
using it. The corrected energy also gives
\[
            |p-Y|\le0.148d(2RY+2.8).                      \tag{3}
\]

### The part with \(R\le4\)

Once this condition holds it holds for all later times. There
\(p<6M\). Indeed if \(p\ge6M\), then \(p'\ge-2M-4p\)
gives a lower bound \((6.5e^{-4v}-0.5)M\) at time \(v\)
after that cut, using the initial value of \(M\) on the right.
Its integral up to \(v=1/2\) exceeds \(M\). Consequently
\(E^2\le50M/8.65,\ 0.996M<n\le M\).

Set \(A=1.045\). We prove
\[
        n<7.5A,\qquad Y<n\sqrt{A-2n/15}.                  \tag{4}
\]
This holds sufficiently late by (7) and the bound on \(W\) in
[the canonical test](ADS_CANONICAL.md#3-forward-bounds-and-weights).
On the upper boundary \(Y\le1.04 n,\ Y<3.09\), so by the
corrected energy \(E^2\le1.2 n,\ |E|\le1.85\). Thus (2) gives
\[
              |Y'+n-n^2/5|<0.027 n .
\]
For example the coefficient is bounded by
\[
 0.0005\cdot8+0.000873(0.04\cdot8^2+
   0.14\cdot1.005^2\cdot8\cdot1.85+2.9\cdot1.2\cdot1.85+
   0.75\cdot16\cdot1.2).
\]
The derivative of \(Y^2-An^2+2n^3/15\), divided by \(2Y\),
on this boundary is
\[
      Y'+An-n^2/5-\tfrac34 z R E^2(An-n^2/5)/Y .
\]
The last term has absolute value below \(0.007 n\).
Use \(Y\ge0.49 n\) for \(n\le6\). For \(n\ge6\) we have
\(D\ge8.6E^2\) and \(D>0\), so \(R>0,\ Y>0\) and
\(E^2/Y\le2R/8.6\). This also precludes reaching \(7.5A\)
while satisfying the second bound of (4). The derivative is
strictly positive at the boundary, which proves (4) backwards.
In particular \(M<7.88,\ Y<3.09\). Now (3) and the energy
give the remaining strict bounds in (1).

### The part with \(R\ge4\)

Begin at the crossing \(R=4\), writing \(M_4,Y_4,n_4\) for the
values there. Use reverse time \(v\), so \(dR/dv\ge R^2-1\).
Bootstrap also \(Y\le5\). Then
\[
 d|E|\le\sqrt{(17d+2.8z)/8.6}<0.245,\qquad -0.05\le n\le10.
\]
In particular \(|e|<0.0075\). By (2),
\[
       \frac{dY}{dv}\le
       1.4+(0.083d+0.088r^2)(2RY+2.8).                    \tag{5}
\]
Indeed \(n-0.1995n^2+0.04 z|n|^3+0.14 zM^2|E|\le1.4\).
Use \(2.9z|E|^3\le2.9\cdot0.245d E^2\) for the cubic term.

The total reverse time is at most
\(\operatorname{arctanh}(1/4)<0.256\). We have
\(dv\le(16/15)dR/R^2\) and
\(d\log(1.7/(4d))<0.08\), by monotonicity for \(d\le0.03\).
Thus the integral of the coefficient of \(Y\) in (5) is bounded by
\[
  (16/15)(0.166\cdot0.08+0.088\cdot1.7^2)<0.286 .
\]
The inhomogeneous integral is at most
\[
 1.4\cdot0.256+2.8\cdot0.03
       (0.083\cdot0.256+0.088\cdot(16/15)\cdot1.7)<0.374 .
\]
It follows that \(Y\le(\max(Y_4,0)+0.374)e^{0.286}<4.65\).
This closes the bootstrap. Also \(p<7.1\) by (3). For any
positive upper bound \(B\) on \(Y\) on this segment, (3) gives
\[
 M\le M_4+(0.256+0.296\cdot(16/15)\cdot0.08)B+
                         0.42\cdot0.03\cdot0.256 .
\]
Take \(B=4.65\) if \(M_4\le7.5\). Otherwise \(n_4>7.47\)
and (4) gives \(Y_4<1.8\), so we can take \(B=2.9\).
Both give \(M<8.85\), finishing (1).

## 2. Returning to a fixed volume cut

By continuation, (1) holds back to a crossing of \(r=1.7\),
since \(r\to+\infty\) at the regular axis. On this whole
segment
\[
 \begin{gathered}
  -0.00774<u\le0,\quad |\chi|<0.0035,\quad
     0\le u_s=e^\chi d^3p<0.00019,\quad |e_s|=e^\chi z|Z|<0.015,\\
 \widehat r=\frac{Q_x}{2\sqrt Q}+\chi_s=e^\chi r .
 \end{gathered}                                               \tag{6}
\]
For the angular derivative use \(3Z^2\le2Rp+2.8\) and (1).
At the crossing \(x=x_c\), (6) gives
\(Q_x/(2\sqrt Q)>1.68\). Since \(G\le1\) by the maximum test
and \(Q_{xx}=6G-2\), for \(0\le j\le x_c\)
\[
        0\le Q(x_c-j)\le Q(x_c)-j Q_x(x_c)+2j^2 .
\]
It follows by taking the smaller root that
\(x_c\le0.39\sqrt{Q(x_c)}\). As \(Q(x_c)\le x_c+2x_c^2\)
this implies \(x_c<0.22\).

In particular (1), (6) hold at \(x=1/4\), which the cap reaches
because of its positive limit in the \(R\) coordinate. There
\(Q\ge3/16,\ Q_x\ge1/2,\ \widehat r>0\), and
\[
   |G-1/3|<0.004,\qquad |G_x|<0.045                         \tag{7}
\]
by \(G=m e^{\rho u+e}\). Multiply the corrected energy by
\(d^4 e^{2\chi}\) to get the additional necessary test
\[
  6G+L+J-4+
      3(e_s+\widehat r e/2)^2+\tfrac34\widehat r^2 e^2
                \le0.000241\,\widehat r.                    \tag{8}
\]
Indeed \(2 d^3 e^\chi Y\le 9.3d_0^3 e^{0.0035}<0.000241\).

## 3. The regular jets and the finite check

Write the regular jets as \(g=G(0),\ P_0=P(0),\
D_g=K/(2gP_0)\). Set
\[
       v=P_0-2g(1-g),\qquad \ell=D_g-2(1-g)(P_0-g).
\]
These equal \(G_x(0),G_{xx}(0)\) respectively. By the scalar
estimate in [the face proof, section 1](TAIL_FACES.md#1-the-finite-domain)
we have \(g/2+3P_0/16+D_g/48\le1\) and at \(x=1/4\)
\[
 G=g+v/4+c\ell,\quad G_x=v+w\ell,\qquad
 1/48\le c\le1/32,\qquad 0.119\le w\le1/4.
\]
For \(w\) integrate the bound \(1-10x/3-5x^2\) there.
If \(\ell\ge0\), then by (7)
\(v\le0.045,\ P_0\le0.545,\ \ell\le0.545/0.119<4.59\).
Hence \(0.17<g<0.47\) and \(D_g<5.69\).
If \(\ell<0\), then \(\ell\ge-2P_0\), giving
\(P_0\le0.09+4g(1-g)\le1.09\) and \(D_g\le2.18\).
In this case \(g\le0.338+0.125+2.18/32<0.54\), and
\(0.329<g+P_0/4\le2g+0.0225\).
In either case \(P_0=K/(2g D_g)>1/256\) since \(K>0.043\).

The program covers the closed box
\[
 [1/8,5/8]\times[1/256,321/256]\times[0,d_0^2]
              \quad\text{in }(g,P_0,z).
\]
It uses \(K=(32/729)(1-\epsilon)\), where
\(\epsilon=z^2(15+7z-9z^2-3z^3+2z^4)/4\).
A box passes by direct inclusion in
\[
          -u_i<0.00872,\qquad |e_i|<0.00888
\]
or by a contradiction. Contradictions are \(u_i>0\), violation
of the preceding jet or scalar estimates, or failure of a necessary
test at \(x=1/4\). At this cut use (6), \(|e|<0.0075\),
\(e^u-1\ge-0.00774\), and (8). For the residual in (8) use
\[
 6G+L+J-4=
 \frac{6\alpha^2(1+\beta)^2+6\beta^2+4\beta^3-2\epsilon}
      {3(1+\alpha)(1+\beta)^2},\qquad
 \alpha=3G-1,\qquad\beta=9GL/4-1 .
\]

### Scalar series

Here are implementation details for the short transfer. Use
the scalar series of [the face computation](TAIL_FACES.md)
with the scale equal to 1 and without parameter derivatives.
With \(h=1/4,\ X=x/h\) expand \(G,\ Q/x,\ Y_*,\ W_*\)
in powers of \(X\), writing coefficients \(g_j,q_j,y_j,w_j\).
The last two fields are normalized by
\(G_{xx}=\ell Y_*,\ G_{xxx}=\ell G W_*\). For \(\ell=0\)
use the same regular linear system with \(Y_*(0)=1\).
The recursions are
\[
 \begin{aligned}
 &g_0=g,\quad g_1=hv,\quad q_0=y_0=1,\quad q_1=h(3g-1),\\
 &j y_j=h\sum_{i=0}^{j-1}g_i w_{j-1-i}\qquad (j>0),\\
 &g_{j+2}=\frac{h^2\ell y_j}{(j+1)(j+2)},\qquad
 q_{j+2}=\frac{6h g_{j+1}}{(j+2)(j+3)},\\
 &(j+3)w_j=-10y_j-\sum_{i=1}^j(j+3+2i)q_i w_{j-i}.
 \end{aligned}
\]
With \(N=16\), take terms through index \(N\) for \(Y_*,W_*\),
through \(N+2\) for \(G\) and \(N+3\) for \(Q/x\).
To see the tail test, let \(G_s^*,W_s^*\) be sums of the
absolute known coefficients, and put
\[
 Q_s^*=\sum_{i=1}^{N+3}(1+2i/(N+4))|q_i|.
\]
The sums \(B_1,B_2\) called `Rem1`, `Rem2` in the code use
known pairs \(|g_i w_j|\) for \(i+j\ge N\), and
\((1+2i/(N+4))|q_i w_j|\) for \(i+j\ge N+1,\ i\ge1\),
respectively. The tested absolute tail bounds \(Y_t,W_t,G_t,Q_t\)
satisfy
\[
 \begin{aligned}
 Y_t&\ge\frac{h}{N+1}
       (B_1+G_s^*W_t+G_t(W_s^*+W_t)),\\
 G_t&\ge\frac{h^2|\ell| Y_t}{(N+2)(N+3)},\qquad
 Q_t\ge\frac{6hG_t}{(N+4)(N+5)},\\
 W_t&\ge B_2+\frac{10 Y_t}{N+4}+Q_s^* W_t+3Q_t(W_s^*+W_t).
 \end{aligned}
\]
These majorize the recursions by induction on partial tail sums,
using \(1+2i/(j+3)\le3\) in the last recursion. This proves
convergence up to \(X=1\) and equality with the analytic regular
solution. The factors \(N+3,N+5\) on the bounds for the two
derivative sums follow by canceling the index against one of the
two denominators in the \(g,q\) recursions.

For extraction put \(R_*=Q_x/(2\sqrt{2Q})\),
\(V_*=\sqrt{Q/2}\,G_x/G\),
\(B_*=QY_* /(2G)\), \(C_*=Q\sqrt{2Q}\,W_*/4\).
The program uses
\[
 \begin{aligned}
 L&=2-2G+2\ell B_*+4R_*V_*-2V_*^2,\\
 N_*&=2\ell(C_*+(4R_*-V_*)B_*)-2(L-1)V_*,\\
 u_s&=\sqrt2(3V_*+N_*/L),\qquad e_s=\sqrt2 V_*-\rho u_s .
 \end{aligned}
\]
The first line is the regular equation for \(G\), and
\(N_*=L_s/\sqrt2\) follows by differentiating it.

### Replay

```sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off \
    -fno-fast-math -frounding-math verify_ads_exterior.cpp -o /tmp/ads-exterior
/tmp/ads-exterior
```

The additional check takes under one CPU second here, visiting
83085 boxes with 7515 direct inclusions. Each failed test or
arithmetic exception requires both exact dyadic subboxes to pass.
Use the same binary64 arithmetic assumptions as
[the inner check](ADS_INNER.md#6-arithmetic-and-replay).
Each elementary midpoint and radius operation uses the same
`I` formulas and margins. The longer positive sums for a tail
comparison have fewer than 512 dependent rounded factors on
an expanded term, well inside the relative \(2^{-38}\) allowance.
Candidate generation is immaterial since each inequality is
verified after rounding out. For \(|a|\le1/8\) evaluate
\(\log(1+a)\) through degree 12 with error bounded by
\((1/8)^{13}/(13(1-1/8))<2^{-41}\).
No transcendental library call is needed. The decimal input
margins are relaxed strictly, for example using \([0.117,0.251]\)
for the factor \(w\). Since the inner thresholds are larger than
the direct inclusion bounds, this proves the theorem.
