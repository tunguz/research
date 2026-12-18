# A uniform derivative bound for the finite-length correction

The [interior transfer](../../../EFFECTIVE_TRANSFER.md) and
[outgoing graph](../../../EFFECTIVE_ENDS.md) give the small finite-length
correction with derivatives in the incoming variables at fixed angular
constant. The [fixed-curvature direction](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
also changes the angular constant. Here we include this derivative
without a loss as \(K\downarrow0\). The estimate concerns the incoming
**cut**. Its use at the initial axis requires estimates on the axis map.

## 1. Result and explicit threshold at a cut

Use
\[
 0<K<32/729,\quad K=8m^3(1-m)^2(1-2m),\quad
 \chi=3m-1=\gamma^2,\quad 1/3<m<1/2,\quad
 M=10^{220}\chi^{-5},\quad k=\omega/\gamma,\quad
 \omega^2=(40-35\chi)/12 .
\]
The transfer time is \(t=\gamma s\) with \(s\) proper distance. Use
[the transfer coordinates](../../../EFFECTIVE_TRANSFER.md#1-data-and-estimates)
including the moving homogeneous root in the definitions. To distinguish
the metric coefficient and the initial pressure jet from the scaled
log-volume velocity, denote the latter by \(P_c\):
\[
 u=\chi^{-1}\log(G^2P_{\rm warp}/(2m^3(1-m))),\quad P_c=u',
 \quad R=2(\log\sqrt Q)',\quad Y=R-R_c,\qquad
 \xi=S_{\rm tr}^{-1}\chi^{-1}(QG_{xx}/G,Q^{3/2}G_{xxx}/G).
\]
Here primes are \(t\)-derivatives and \(S_{\rm tr}\) is the matrix \(S\)
of the transfer proof. Take \(R_c=2\) or \(2\tanh t\). Set
\(Y(0)=Y_i,\ \xi(0)=z e_\theta,\ e_\theta=(\cos\theta,-\sin\theta)\),
with \(|Y_i|,|z|\le10^{-25}\). The divided direction is used at zero.
Use \(P_s\) for the bounded half-line velocity at time zero, and
\(P_T\) for the velocity at zero after imposing the regular outgoing
axis equation and the lifted angle at length \(T\). Work locally about
a match on this graph at \(T\ge1000\log M\), with the terminal lift
fixed and \(T\) varying implicitly.

**Theorem.** Put \(D_T=P_s-P_T\). At such a match,
\[
 10^{-30}e^{-T}<D_T<10^{-28}e^{-T},\qquad
 \boxed{|\delta D_T|\le M^{300}(1+T)e^{-T}
 (|\delta Y_i|+|\delta z|+|\delta\theta|+|\delta K|).}             \tag{1}
\]
The first bound and the terms at fixed \(K\) use the
[outgoing estimates](../../../EFFECTIVE_ENDS.md#5-solving-the-terminal-equations)
and their [incoming version](../../../EFFECTIVE_INCOMING.md#2-a-regular-arc-ending-at-kerr).
The angular derivative is proved below. For a Cartesian variation at
\(z\ne0\), one may use
\(|\delta z|+|\delta\theta|\le(1+1/|z|)\|\delta\xi(0)\|\).

In fact \(M^{300}(1+T)e^{-T}<e^{-T/2}\) already for
\(T\ge1000\log M\). Suppose an incoming axis variation gives
\[
 \delta(P_{c,\rm in}-P_s)\ge b>0,\qquad
 |\delta Y_i|+|\delta z|+|\delta\theta|+|\delta K|\le B.
\]
Evaluate both at the actual finite profile, even though
\(P_{c,\rm in}\ne P_s\). The local reduced matching scalar
\[
                   P_{c,\rm in}-P_s+D_T
\]
has strictly positive derivative if \(T\ge 2\log^+(B/b)+1\) as well.
Here \(\log^+x=\max(0,\log x)\) for \(x>0\), extended by zero at zero.
For example, if the cut is at the start of the longer transfer in
[the actual-entry argument](../../../EFFECTIVE_ENDS.md#4-why-actual-long-profiles-reach-this-graph),
then \(T\ge n\gamma/4-1\) and both requirements follow from
\[
 n\gamma\ \ge\ \max\big(10^{14},5000\log M,\ 8[1+\log^+(B/b)]\big).
                                                                    \tag{2}
\]
Even on \(\gamma\ge\exp(-10^{16})\), the first two terms are
bounded above by \(6\cdot10^{20}\). For \(\gamma\ge81/1024\) they
are bounded by \(10^{14}\).

At a maximum of \(g|S|\) on a hypothetical detached component,
\(g=G(0), S=-G_{xx}(0)\) in the chosen unit inward chart,
it suffices to prove this derivative sign in the raw direction
\(X=\partial_P+2(1-g)\partial_D\) of the axis jets. Indeed \(X\)
varies \(P\) with \(g,S\) fixed and \(XK=2g[D+2(1-g)P]\).
The implicit function theorem then permits a small increase in
\(|S|\) at fixed \(g\) by adjusting \(P\). The graph reconstruction
and regular axes give a continuous family of actual matches at the
same lift and hence the same order. This contradicts maximality.
Here the maximum must be taken over a component with the given
orientation or the union with its reflection as in the
[selection criterion](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity).

## 2. The finite passage at varying level

Keep \(Y_i,z,\theta,T\) fixed for now. Write \(H=1+T,\ E=e^{-T/2}\).
Write \(\pi\) for the terminal \(P_c\) before imposing the outgoing
condition. Give \(\chi\) a complex increment of modulus at most
\(M^{-4}/H\), with \(M\) evaluated at the real center throughout.
Take the nearby square-root branches. Then
\[
 |\Delta k|\le M^{-2}/H,\qquad
 |\widetilde\gamma|<.71,\quad |\widetilde m|<.501,\quad
 |\widetilde\omega|>1.36 .
\]
Indeed \(|k'(\chi)|<10\chi_{\rm real}^{-3/2}\) on this disk.
The singular angular frequency causes a small longitudinal growth
rate at most \(M^{-2}/H\) for the complex rotation.

Here are details for the complex estimates. Use the
[shell inversion and kernels](../../../EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell)
with tildes suppressed. The logarithmic arguments before multiplication
by \(\chi\) are bounded by \(20h,80h,100h\) on the larger polydisk
there. The coefficient bounds are
\[
 |\alpha|<1.34,\quad|\beta|<.67,\quad|6-8m|>1.99,\quad
 |A|\le20000h^2,\quad
 |H_{\rm sh}+(6-8m)f-\alpha u|\le10000h^2
\]
where \(H_{\rm sh}\) denotes the \(H\) of that shell calculation.
Use \(|e^x-1-x|\le|x|^2,\ |G-m|\le21h,\ |L-\alpha|\le170h\).
The linear outputs of the three substitutions have moduli at most
\(1.5h,3h,6h\). Their nonlinear errors are at most
\(11000h^2,2000h^2,30000h^2\), respectively. For the second
substitution use \(|4-2G|>2\), and for the third substitute these
first two errors into its linear terms. This gives inclusion and
Lipschitz constant \(3000h\) on the smaller box by Cauchy for
\(h\le10^{-8}\).

In particular the original bounds on \(N_Y,N_P,D,D\xi\) and their
derivatives in the transfer norm
\(j=\max(|Y|/10^6,|P_c|,\|\xi\|)\) hold. For detail, at
\(j_0=\max(|P_c|,\|\xi\|)\), use \(h=5j_0\), giving
\(|f|,|u|,|V|\le50j_0,\ |Z|\le10^4j_0^2\);
\(\|S_{\rm tr}\|<5,\ \|S_{\rm tr}^{-1}\|<2,\ \|C\|<4\).
Thus on \(j\le2\cdot10^{-20}\) the bounds on \(N_Y,N_P,D\)
are \(500j,10^6j^2,10^7j\). The Cauchy argument for their
derivatives on \(j\le10^{-20}\) is unchanged.

The Hermitian part of \(C\) has norm below 2.41, since its
off-diagonal entries have modulus \(25|\gamma|/(8|\omega|)\).
The free mode kernel on the half-line therefore has norm at most
\(40e^{-.49(t-s)}\) for \(t\ge s\), using
\(\int|R_c-2|<1.4\). Use
\(W(t)=e^{-.49t}+e^{t-T}\) and \(B_0=10^{-22}\), dropping the
second term on the half-line. The contraction on \(j\le10^{-20}\)
has Lipschitz constant below .01. The same iteration as in the
[transfer proof](../../../EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels)
gives \(j\le B_0W,\ \|\xi(t)\|\le B_0 e^{-.49t}\). In the three
weighted output bounds replace the factors \(2/3,6,120\) there by
\(1,8,160\), using \(\int W<4\). The kernel of the terminal
\(P_c\) condition retains its full exponent one.

Write \(X_T=\xi(T)/z\), extended by division at zero. On the finite
interval only, the additional rotation growth over the entire
trajectory is below \(M^{-2}\) in the logarithm. Hence
\(\|X_T\|\le40 E\), by the bound
\(2.41\cdot1.4+M^{-2}+4\cdot10^7 B_0<3.5\) for the normalized
logarithmic growth. Also \(|R_T|\le3\).
At fixed \(\pi\) with \(|\pi|\le10^{-25}\),
\[
       |P_s-P_c(0;\pi)|\le10^{-24}e^{-T}.                         \tag{3}
\]
Indeed use weight \(e^{t-T}\) on the \(\pi\)-derivative in the
linearized integral equations. The backward kernel cancels the weight
with row bound \(2\cdot4\cdot10^6\int j<.01\), and the two forward
kernel bounds improve. Thus \(j_{\partial_\pi}\le3e^{t-T}\).
Integrate from \(\pi\) to the terminal value of the bounded solution,
of modulus \(\le B_0e^{-.49T}<10^{-25}\). This argument works on
the entire complex disk by uniqueness of the contractions.

By holomorphic dependence and Cauchy at the real center,
\[
  |R_{T,\chi}|+\|X_{T,\chi}\|/E+
     e^T|\partial_\chi(P_s-P_c(0;\pi))| \le M^5 H .                \tag{4}
\]
The clockwise lifted angle derivative of \(X_T\) costs at most
\(40\|X_{T,\chi}\|/E\), using the real lower bound in
[the outgoing estimates](../../../EFFECTIVE_ENDS.md#5-solving-the-terminal-equations).

## 3. Uniform parameter derivative of the outgoing graph

Use \((d,\lambda)\) and the cut \(X_c=1-10^{-30}\) of the
[axis proof](../../../EFFECTIVE_ENDS.md#1-regular-axis-and-volume-coordinate).
At fixed \((R,z_e)\) on its terminal graph we claim
\[
              |P_{e,\chi}|+|\theta_{e,\chi}|\le M^{100}.            \tag{5}
\]
For this step vary \(\chi\) on radius \(M^{-4}\), with
\(|d|,|\lambda|\le M^{-4}\). Keep the real \(X_0=\chi_{\rm real}/1000\).
The normalized axis polynomial \(J\) still vanishes at zero shooting
data. Its linear coefficient in \(b\) changes by at most
\(600\cdot10^2 M^{-4}\) at these origins, by the coefficient sum
and degree. Thus its fixed-point argument gives
\(|b|\le10^5M^{-4}\). On \([0,X_0]\) the Volterra bound on the
scaled mode \(B_{\rm ax}\) remains \(6\|F''\|\), and
\(\|F''-\lambda\|\le.007\|F''\|\) by the new lower bound on
\(|\chi|\).

On \([X_0,X_c]\) compare with the **real** reference coefficients
\(G_0=m_{\rm real}+\chi_{\rm real}(X-1)\), \(L_0=X(1-X)^2\)
in the [energy estimate](../../../EFFECTIVE_ENDS.md#2-a-polynomial-loss-for-both-propagation-directions).
The reference \(F_0=X-1,L_0\) is independent of \(\chi\).
In the bootstrap (3) there, the first relative coefficient error is
now
\[
 \left|\frac{\chi_{\rm real} G}{\chi G_0}-1\right|
 \le 10^5 M^{-1}.
\]
Indeed \(G_0\ge1/4000,\ |G-G_0|<M^{-1}\) and
\(M^{-4}/\chi_{\rm real}<M^{-3}\). The new term times
\(\sqrt{10G_0/(\chi_{\rm real}L_0)}<M^{1/3}\) still costs
less than .01. The other cross and diagonal errors are unchanged,
so the same energy ratio bound \(M^2\) holds. Integrating gives
\(|F''|,|B_{\rm ax}|\le M^2|\lambda|\) and improves the bootstrap.
This proves holomorphic continuation to the cut also when the
axis value of \(G\) approaches zero. The middle system divides
by \(L\) and \(\chi\) but never by that axis value.

At \(X_c\) the complex coefficients \(G,P_{\rm warp}\) have moduli
above .3 by the reference formulas and the bootstrap. The formulas
for \(R,P_c,v=\xi/\lambda\) thus give moduli below \(M^5\)
as in [the graph calculation](../../../EFFECTIVE_ENDS.md#3-transverse-terminal-graph).
Cauchy bounds their partial \(\chi\) derivatives at fixed shooting
parameters by \(M^{10}\). For real parameters within \(M^{-110}\)
of the origin, \(\|v\|\ge M^{-4}/2\). Hence the derivatives of
\(R,P_c,z_e=\lambda\|v\|,\theta_e=\arg v\) in \(\chi\) are
each at most \(M^{16}\). The real inverse differential for the map
to \((R,z_e)\) has norm at most \(M^{16}\) by the central inverse
and variation bounds of the graph proof. Its product with the
parameter derivative and the forward differential bounded by
\(M^{60}\) proves (5).

## 4. Elimination of the terminal data and time

In [the outgoing equations (10)–(12)](../../../EFFECTIVE_ENDS.md#5-solving-the-terminal-equations)
differentiate
\[
       \pi=P_e(R_T,(-1)^j z\|X_T\|),\qquad
       \Psi=\varphi(T)-\theta_e(R_T,(-1)^j z\|X_T\|).
\]
Before imposing the phase equation take \(\chi\) derivatives at fixed
\(T\). The right side of the first equation has \(\pi\)-derivative
below .01 in modulus. By (4), (5) and the outgoing graph bounds
\(|P_{e,R}|<.01,\ |P_{e,z_e}|,\|D\theta_e\|\le M^{80}\)
at fixed level, the solved derivative satisfies
\(|\pi_\chi|\le M^{101}H\).
Use \(|\partial_\pi R_T|<.44,\ \|\partial_\pi X_T\|\le M^2E\)
and \(|\partial_\pi\varphi|<4\cdot10^{12}\).
The total derivatives in \(\chi\) of \(R_T,(-1)^jz\|X_T\|\)
and \(\varphi\) are each bounded by \(M^{104}H\). Consequently
\[
      |\Psi_\chi|\le M^{186}H,\qquad
      |\partial_\chi D_T|_{T\ {\rm fixed}}\le M^{103}H e^{-T}.
\]
The second bound uses (4) and
\(|\partial_\pi P_c(0;\pi)|\le3e^{-T}\). Now solve the phase
equation. Since \(\Psi_T>1\) and \(|\partial_T D_T|<10^{-27}e^{-T}\)
before this last elimination, the derivative after elimination is
at most \(M^{187}He^{-T}\). Finally
\[
   -\frac{dK}{d\chi}=\frac{8\chi(2-\chi)(1+\chi)^2(5-4\chi)}{243}
                 >.1\chi,\qquad |d\chi/dK|<M .
\]
Together with the fixed-level derivatives this gives (1).
The simplified estimate uses \(300\log M\le.30T\) and
\(\log(1+T)<.2T\) for \(T\ge1000\log M\).

## 5. Derivatives in both cut charts

Take a real center on the small branch of the energy shell with
\[
 |Y_i|,\ \|\xi\|,\ |P_c|\le10^{-25},\qquad |R|\le2.1 .
\]
This includes [the incoming cut](../../../CUT_TRANSVERSALITY.md)
used for large finite profiles. Use the six
[physical variables](../../../FINITE_VERTICES.md#5-a-bounded-test-in-ordinary-jet-coordinates)
in physical time \(\sqrt2 s\), denoted
\[
 A=(G,L,J,R_f,p_f,a_f),\qquad L=P_{\rm warp}/G,\qquad
 J=K/(G^3L^2),
\]
where \(R_f,p_f,a_f\) are derivatives in that time of
\(\log\sqrt Q,\log(G^3L),\log G\), respectively. The transfer chart
is \(C=(K,R,P_c,\xi_1,\xi_2)\) with **Cartesian** mode coordinates.
Use componentwise maximum norms on the charts, induced operator norms
on differentials, and bilinear operator norms for second derivatives.
The internal two-vector estimates in §2 still use the Euclidean norm.

**Cut bounds.** The forward and inverse coordinate maps have
holomorphic extensions of modulus at most \(M^{12}\) on the
complex balls of radius \(M^{-12}\) about their respective centers.
For the forward map the extension can use \(K=G^3L^2J\) or take \(K\)
as an extra independent input. They are mutually inverse on the
corresponding small energy shell. On the half balls, for either map
\(F\), one has
\[
      \|DF\|,\ \|D^2 F\|\le M^{40}.                              \tag{6}
\]
This includes variations in \(K\) and hence in the chart parameters.
The same bounds apply to
\(\Phi_c(C)=P_c-P_s(Y_i,\xi,K)\), where \(Y_i=R-R_c(0)\).
With \(\mathcal C\) the forward map, on the ball of radius
\(M^{-55}/2\) about the physical center,
\[
      \|D(\Phi_c\circ\mathcal C)\|,
      \ \|D^2(\Phi_c\circ\mathcal C)\|\le M^{120}.                \tag{7}
\]
For any two points in a stated half ball the second-derivative
bound is also a Lipschitz constant for the first differential.
These estimates avoid polar differentiation near \(\xi=0\).

**Proof.** The polynomial \(K(\chi)\) in §4 has second derivative
bounded by \(10^4\) on \(|\chi|\le1\) by coefficient sums.
On the circle about the real center of radius \(M^{-4}\),
the linear term in its Taylor expansion exceeds
\(.1\chi_{\rm real}M^{-4}\), while the remainder costs at most
\(5000M^{-8}\). Since \(\chi_{\rm real}^{-1}<M\), Rouché's theorem
gives a unique simple root inside for each angular increment of
modulus \(\le M^{-10}\). Thus the selected root is holomorphic,
even if the parameter disk crosses \(K=0\).
The estimates in §2 for the shell inverse hold on this larger
\(\chi\)-disk, since their coefficient bounds require only
\(|\Delta\chi|\le M^{-4}\). The stable half-line contraction also
works there since \(|\Delta k|<M^{-2}\) suffices for the exponent
\(.49\). No length-dependent complex radius is needed for these
two maps.

For the inverse put \((g_2,w_3)=S_{\rm tr}\xi\). On the stated
\(C\)-ball, \(|R|<3\) and \(|P_c|,|g_2|,|w_3|\le10^{-8}\).
The inverse of the three shell equations gives holomorphic
\(u,V,f\) of moduli \(\le10^{-7}\). The physical variables are
\[
 \begin{aligned}
 G&=m e^{\chi f},& L&=2(1-m)e^{\chi(u-3f)},&
 J&=2(1-2m)e^{\chi(3f-2u)},\\
 R_f&=\gamma R/(2\sqrt2),&
 p_f&=\gamma^3P_c/\sqrt2,& a_f&=\chi V/\sqrt2 .
 \end{aligned}
\]
These have moduli below 2. The coefficient of \(J\) is allowed to
vanish. The bounded half-line contraction with these nearby
parameters has \(|Y_i|,\|\xi\|\le2\cdot10^{-25}\), so it gives the
same holomorphic extension for \(\Phi_c\), with modulus below one.

For the forward map, every physical variable has modulus below 3 on
the \(A\)-ball. The absolute derivative sum of \(G^3L^2J\) there is
at most \(6\cdot3^5\), hence \(|\Delta K|\le M^{-10}\). Set
\[
 \begin{aligned}
 R&=2\sqrt2 R_f/\gamma,&P_c&=\sqrt2 p_f/\gamma^3,&
 V&=\sqrt2 a_f/\chi,\\
 g_2&=(2G+L-2)/\chi+\chi V^2-\gamma RV,\\
 w_3&=(2G-4)V+\gamma L P_c+\gamma^4 V^3-\gamma^3 R V^2-2\gamma R g_2,
 &\xi&=S_{\rm tr}^{-1}(g_2,w_3).
 \end{aligned}
\]
These are precisely the other two shell equations. Using
\(|1/\gamma|,|1/\chi|<M\) gives \(|R|,|V|<M^2,\ |P_c|<M^4\),
\(|g_2|<M^5,\ |w_3|<M^8\). The inverse and forward substitutions
agree on the small shell by uniqueness of §2. The extensions need
not invert one another off that shell.

For first and mixed second derivatives on the half balls, apply
Cauchy on two complex lines with arbitrary direction vectors of
maximum norm one and radii \(M^{-12}/4\) in each direction.
This costs at most \(4M^{24}\) and \(16M^{36}\) respectively,
proving (6). On the smaller physical ball of radius \(M^{-55}\),
the image displacement is bounded by \(M^{-15}\), within the
domain of \(\Phi_c\). Applying the same two-line estimate to the
composition using its modulus bound one gives (7).

## 6. Scope and replay

The [full half-line sign](scale_upper.md) holds on regular stable
shots. It does not give by itself a lower bound \(b\) at nearby
finite matches or the cost \(B\) of reaching the long cut. A
numerical order bound from (2) needs such estimates. In particular
this note gives **no unconditional numerical connectivity cutoff**.

Run the algebra and margin checks with Python and SymPy from the
project directory.

~~~sh
python3 -B effective_transfer.py
python3 -B effective_ends.py
python3 -B research/detached/general/effective_interior.py
~~~

The continuation, contraction and local matching arguments are written
proofs outside Lean.
