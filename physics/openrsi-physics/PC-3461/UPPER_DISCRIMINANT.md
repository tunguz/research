# A region with zero discriminant contribution at every angle

Let \(A\) be the upper constant solution and write \(\mathcal U=\log(G^2P)\),
\(h=-\frac12\log P,\ \mathcal U_A=\log(2m^3(1-m))\), where
\(1/3<m<1/2,\ K=8m^3(1-m)^2(1-2m)\). Use the regular stable
half-lines of [the compactness theorem](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines),
including any that might lie on a separate component.

**Theorem.** For every \(0<K<32/729\), throughout
\[
            0<\mathcal U_A-\mathcal U_i\le (3m-1)/1296,             \tag{1}
\]
there is exactly one regular stable shot per sign at each prescribed
axis value \(\mathcal U_i\). Each is on the arc from \(A\) and has
\(\Phi_{h_i}\ne0\). Thus all [original local orders](CIRCLE_BOUND.md)
\(b_*\) in (1) are zero. The same holds for the projection
\[
        J=\frac{\mathcal U_A-\mathcal U_i}
                  {|h_{\rm aff}(\mathcal U_i)-h_i|}
\]
of [the two-end test](D_TURNS.md). Neither assertion needs an
assumption on how many other arcs or singular points there are
at lower axis volumes. The exclusion is uniform in the scaled
deficit. The absolute width shrinks at the upper angular limit.

The proof uses a weighted oscillator estimate for the whole shot,
including variations with zero initial angular error. It is outside
Lean. To replay the numerical inequalities with rational intervals,
run `python3 verify_upper_discriminant.py` with SymPy installed. The
[checker](verify_upper_discriminant.py) uses the interval class from
[the canonical checks](verify_ads_canonical.py).

## 1. From the volume deficit to a bound on the axis jet

Set \(z=d^2=3m-1\) and \(\eta=(\mathcal U_A-\mathcal U_i)/z\),
so \(0<\sqrt\eta\le1/36\). Use unit initial slope and volume
coordinate \(x\). Write \(D_*=6G+P/G+K/(GP^2)-4\),
\(v=\mathcal U_x\), \(V=z\eta\), \(b_i=D_*(0)=v(0)>0\).
By [the log equations](ADS_JACOBI.md#1-reduction-at-fixed-u),
\[
 v_x=-v^2/4-3h_x^2,\qquad (Qv)_x=D_*,\qquad (Qh_x)_x=-D_{*,h}/6,
 \qquad Q_{xx}=6G-2 .
\]
In particular \(0<v\le b_i,\ \int_0^\infty v\,dx=V\), and
\(x(1-x)\le Q\le x(1+2x)\) since \(0<G<1\).

In the log coordinates \(D_*+4\) is a sum of three positive
exponentials, with exponents relative to the center given by
\((u/2+y,-u/2-3y,-u/2+3y)\) for
\(u=\mathcal U-\mathcal U_A,\ y=h-h_A\). The tangent plane at the
center gives \(D_*\ge2zu\ge-2zV\). At fixed \(u\), between the
angular minimum and a given point, convexity gives
\(0<D_{*,hh}=9(D_*+4)-48G\le9(D_*^{\rm point}+4)\).
Integrating the derivative of \(D_{*,h}^2\) on that segment yields
\[
 D_{*,h}^2\le18(D_*+4)(D_*+2zV).
\]
Integrate the angular equation, using Cauchy–Schwarz on the two
square roots. The mean of \(D_*\) up to \(x\) is \(Qv/x\).
Consequently for \(0<x<1\)
\[
  -v_x\le b_i^2/4+\frac{3((1+2x)b_i+4)((1+2x)b_i+2zV)}
                                  {2(1-x)^2}.
\]
Up to \(x_0=.08/(1+b_i)\) this is at most
\(9(1+b_i)(b_i+V)\). Integrating twice gives
\(V\ge x_0(.64 b_i-.36V)\), whence \(b_i\le21V\).

For \(0\le x\le.2\), \(D_*=Q_xv+Qv_x\le1.8 b_i<.019\).
The same bound holds on each intervening angular segment used above.
Writing \(r=G/m\) and retaining the first exponential remainder gives
\[
 .019+V\ge 6m(r-1-\log r)\ge (r-1)^2/\max(1,r).
\]
The last estimate follows by integrating \(1-1/r\) from \(1\).
Thus \(.85<r<1.16,\ .28<G<.58\). Now \(D_{*,hh}<23\),
\(x(1-.16x)\le Q\le x(1+.74x)\). Repeating the same integral bound,
\[
 -v_x\le b_i^2/4+(23/6)\,1.148(b_i+V)/.968^2\le4.8(b_i+V).
\]
Integrating to \(x=.2\) gives
\[
                         0<b_i\le11 V .                          \tag{2}
\]

## 2. Angular control on the whole half-line

Use the [canonical coordinates and time](ADS_CANONICAL.md#1-coordinates-and-criterion)
\[
 a=3m/(4-2m),\quad b=a^2/6+1/8,\quad e=y+a u/3,\quad
 \chi=a e-bu,\quad U=u/z,\quad M=-U,\quad E=e/z,
 \quad D=e^{-2\chi}D_*/z^2 .
\]
In time \(dt=d e^\chi dx/\sqrt Q\) put \(q=e^\chi\sqrt Q\),
\(R=q'/q,\ p=U',\ Z=dE'\). Then
\[
 R'=F-R^2,\quad F=D_U/2,\quad p'=Rp-3Z^2,\quad
 Z'=-RZ-D_E/(6d),\qquad 2Rp=D+3Z^2 .
\]
Here \(0\le M\le\eta,\ \int p=\eta,\ p\ge0\);
\(p_i=Z_i=0,\ R=1/t+O(t)\) at the axis. The other end has
\(R\to1\), with \(M,p,E,Z\) decaying exponentially.

At the center \(D=D_E=D_{UE}=0,\ D_U=2,\ D_{EE}=6\Omega^2\),
\(\Omega^2=6-8m\ge2\). On \(-.001\le u\le0,\ |e|\le.04\) we use
\[
 0\le D_{UU}\le1.1,\quad 9.4\le D_{EE}\le23,\qquad
 (|D_{UUE}|,|D_{UEE}|,|D_{EEE}|)\le z(1.1,5.1,73).               \tag{3}
\]
The checker uses 48 equal parts in \(z\in[0,1/2]\) and four in \(e\).
In the exponential sum of [the canonical proof](ADS_CANONICAL.md#2-the-slow-equations)
the arguments are \(c_\nu u+f_\nu e\). The powers of \(z\)
cancel before interval evaluation. The exponential bounds are
\(1+x\le e^x\le1/(1-x)\) for \(x<1\).

In particular \(D(-M,0)\le-2M+.55M^2,\ |D_E(-M,0)|\le.55zM^2\).
At either \(e=\pm.04,\ u=-V\), (3) implies
\[
 D_*\ge .96(4.7e^2-2zV-.55 V^2 |e|)>11V .
\]
At \(e=0\) it is negative. Convexity of \(D_*\) and (2) place the
initial data strictly inside the box. On the box,
\[
                D\le -1.99 M+11.5 E^2 .
\]
In particular \(|E_i|>.4\sqrt\eta\).

Let \(\mathcal A=Z^2+(D(U,E)-D(U,0))/3\). Then
\[
 \mathcal A_i\le4.2\eta/z,\quad
 \mathcal A\ge Z^2+1.55 E^2-.01M^2,\qquad
 \mathcal A'=-2RZ^2+(D_U(U,E)-D_U(U,0))p/3.
\]
The first bound uses \(e^{-2\chi_i}\le1/.96\), the second uses
(3) and completion of the square. Up to a first exit from
\(|dE|\le1.66\sqrt\eta\), one stays in the box and
\[
 |D_U(U,E)-D_U(U,0)|\le z(1.1 M |E|+2.55 E^2),\qquad
                              .99\le F\le1.01.
\]
Thus \(R\ge.99\) by comparison, and \(\mathcal A'\le3\eta p\).
The initial bounds already give strict inclusion. Since
\(\mathcal A\le4.2\eta/z+3\eta^2\), the lower bound on \(\mathcal A\)
prevents an exit. All these estimates hold up to infinity.

## 3. A weighted identity

Define
\[
 k(t)=q(t)^{-1}\int_0^t q(v)\,dv,\quad w=kR,\qquad
              \|f\|^2=\int_0^\infty k f^2\,dt .
\]
We have \(k'=1-w,\ 0<k\le1.02\) for \(t>0\), and
\(w'=R(1-2w)+kF,\ w(0)=1/2\). Hence \(w\ge1/2\), by integrating
\((q^2(w-1/2))'=q^2kF\). In particular \(w'\le kF\).
Integrating \((p/q)'=-3Z^2/q\) from infinity and changing the order
of integration gives \(3\|Z\|^2=\eta\). Also
\[
 \int_0^\infty k E D_E/6
   =\|Z\|^2+d\int_0^\infty (1-2w)EZ
   =\|Z\|^2+z\int_0^\infty w' E^2 .
\]
Indeed multiply \(d(EZ)'=Z^2-E D_E/6-dR E Z\) by \(k\) and
integrate by parts twice. The second axis boundary term vanishes
because \(w(0)=1/2\).

Using (3) and \(D+3Z^2\ge0\) gives
\[
 \begin{aligned}
 (9.4/6-1.01z)\|E\|^2 &\le \eta/3+.55z\eta\|M\|\|E\|/6,\\
 \|M\|^2 &\le \eta(6\|E\|^2+1.51\eta/3).
 \end{aligned}
\]
If \(\|E\|\ge.565\sqrt\eta\), the second inequality gives
\(\|M\|/\|E\|\le1.56\sqrt\eta/.565\), contradicting the first.
It follows that
\[
         \|E\|\le .565\sqrt\eta,\quad \|M\|\le1.56\eta,\quad
                              \|Z\|\le.58\sqrt\eta .              \tag{4}
\]

## 4. Tangent directions

Take any axis variation in the kernel of the differential of the
stable test \(\Phi\) at fixed \(K\). Its propagated variations decay
at infinity, by tangency to the stable graph on the incoming section.
This holds even if the axis differential vanishes. Fixing canonical
time instead of the section adds only a flow direction. Write
\[
 \delta E_i=\alpha E_i,\quad X=\delta U,\quad P_1=\delta p,\quad
 Y=\delta R,\quad B=\delta E-\alpha E,\quad C=\delta Z-\alpha Z.
\]
Then \(B_i=C_i=0,\ Y=O(t)\) at the axis and
\[
 \begin{aligned}
 Y'+2RY&=(D_{UU}X+D_{UE}(\alpha E+B))/2,\\
 P_1'-R P_1&=pY-6Z(\alpha Z+C),\\
 d B'&= C,\qquad C'=-RC-\Omega^2 B/d+f,\\
 f&=-YZ-\frac{D_{EU} X+(D_{EE}-6\Omega^2)B+
                             \alpha(D_{EE}E-D_E)}{6d}.
 \end{aligned}
\]
The oscillator energy satisfies
\((C^2+\Omega^2B^2)'=-2RC^2+2Cf\le f^2/(2R)\).
Since \(1/R\le2k\), this gives
\[
 \|B\|_\infty\le.71\|f\|,\quad
 \int_0^\infty RC^2\le\int_0^\infty f^2/R\le2\|f\|^2,\quad
 \|C\|\le1.44\|f\|.
\]
The middle inequality uses the integrated energy identity and
Cauchy–Schwarz.

Set \(L=\|X\|_\infty/\eta,\ Y_0=\|Y\|_\infty,\ T=\|f\|/\sqrt\eta\).
The following simultaneous bounds use only (3), (4) and the pointwise
estimates above.
\[
 \begin{aligned}
 \|X+2\alpha M\|_\infty/\eta &\le 1.02Y_0+5.05T,\\
 Y_0 &\le \eta(.28L+3.7|\alpha|+1.4T),\\
 T &\le .58Y_0+.37\eta L+\sqrt\eta(3.6T+5.8|\alpha|).
                                                               \tag{5}
 \end{aligned}
\]
For the first inequality integrate the equation for \(P_1-2\alpha p\)
backwards, dividing by \(q\), then integrate once more. The resulting
kernel from any \(t\) to \(v\ge t\) is
\(\int_t^v q/q(v)\le k(v)\). This bounds the numerator by
\(1.02\eta Y_0+6\|Z\|\|C\|\).
For the second use the forward kernel of \(Y'+2RY\), of integral
at most \(1/1.98\), and \(|D_{UE}|\le z(1.1M+5.1|E|)\).
For the last, use
\[
 \begin{aligned}
 |D_{EE}-6\Omega^2|&\le z(5.1 M+73|E|),\\
 |D_{EE}E-D_E|&\le z(.55M^2+36.5E^2)
 \end{aligned}
\]
in the weighted norm of \(f\), with
\(\|E^2\|\le1.66\sqrt\eta\,\|E\|/d,\ \|M^2\|\le\eta\|M\|\).
The factor \(z/d=d\) keeps the coefficients bounded as \(d\to0\).

The triple \((2.96,.004,.187)\) strictly dominates the right sides
for \((L,Y_0,T)\) at \(|\alpha|=1\), using \(L\le2|\alpha|+1.02Y_0+5.05T\).
If the largest ratio to those three constants were positive and at
least \(|\alpha|\), substitution would strictly decrease that ratio.
Thus for \(\alpha=0\) the axis variation is zero. Every nonzero
tangent can therefore be scaled to \(\alpha=1\), in which case
\[
               |X_i+2\eta|<.96\eta,\qquad |X_i|<2.96\eta .      \tag{6}
\]
In particular no nonzero variation at fixed axis volume can be
tangent. This proves \(\Phi_{h_i}\ne0\).

## 5. The second projection and the number of shots

On the affine curve write
\[
 \mathcal U=\log \mathcal B(g),\quad
 \mathcal B(g)=\tfrac12(g^3+\sqrt{g^6+Kg^3/(1-g)}),\qquad
 h_{\rm aff}(\mathcal U)=\log g-\mathcal U/2 .
\]
On \(g\le m\le1/2\), \(|h_{\rm aff}''|\le2\). Indeed in \(v=\log g\),
\(\log \mathcal B=3v+\log(1+\exp l)-\log 2\) where
\(l=\frac12\log(1+K e^{-3v}/(1-e^v))\).
Here \(|l'|\le1.5,\ |l''|\le(9/4+2)/2\). The first derivative of
\(\log\mathcal B\) is at least \(1.5\), and its second has absolute
value below \(3\). Inversion gives the bound claimed.

The signed reciprocal of \(J\) is
\[
 c=\frac{h_{\rm aff}(\mathcal U_i)-h_i}{z\eta}
   =H(\eta)-E_i/\eta,\qquad
 H(\eta)=-\int_0^1 h_{\rm aff}'(\mathcal U_A-sz\eta)\,ds-a/3 .
\]
Thus \(|H'|\le z\). A tangent with \(\alpha=1,\ \delta c=0\)
would require
\[
 |X_i+\eta|\le \eta^2 |H'|\,|X_i|/|E_i|<.001\eta
\]
since \(\delta\eta=-X_i\). This contradicts (6).
The only affine stable shot is \(A\), so the chosen reciprocal
is nonzero on (1). Each projection has degree one in local
preparation in the complementary coordinate, giving both zero
orders.

Finally the axis test at \(A\) has nonzero derivative along the
affine curve by [the resonance calculation](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber).
Thus there is a single smooth analytic arc through \(A\), crossing
the affine curve. Every other regular stable shot has \(\eta>0\)
by strict monotonicity. Hence the analytic function \(\eta\)
on this arc has a strict minimum there and exactly one nearby
preimage on each side for small positive values. There are no
other preimages for such values by compactness. Indeed the extra
compactification point has
\[
 \mathcal U_A-\mathcal U_D=\log\frac{2m^3}{(1-2m)^2(1-m)}
                      > 2(3m-1)
\]
by differentiation from \(m=1/3\). The compactness theorem and
\(\Phi_{h_i}\ne0\) now make the projection proper and locally
invertible over (1), with neighborhoods taken relative to the
interval at its upper limit in \(\eta\). Thus each sign continues
exactly once throughout (1). This finishes the evaluation in that
region. It leaves the central part of the stable locus to test.

