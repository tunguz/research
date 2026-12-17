# The second contact condition from first variations

Take a nonconstant regular half-line tending to \(E_+\), with
\(0<K<32/729,\ Q(0)=0,\ Q_x(0)=1\). The [contact test](slope_contact.md)
asks whether the first two derivatives of the stable residual \(F\)
can both vanish when \(g=G(0)\) and \(S=-G_{xx}(0)\) are fixed.
Write \(P=G_x(0)+2g(1-g)\) and
\[
 b=g+S/[2(1-g)],\quad K=4g(1-g)P(P-b),\quad
 k_1=XK,\quad k_2=X^2K,\qquad X=\partial_P|_{g,S}.
\]
The following integral test uses **only first variations** of the
initial-value solution, together with a normalized linear field
integrated from infinity. Section 4 gives a separate obstruction
from the sign and size of two energy variations. For quantitative
upper bounds on the normal curvature see the [signed finite-cut
test](bend_tail.md#6-a-signed-bound-without-a-denominator-estimate),
the [scalar cancellation](bend_energy.md) and the
[radial axis bounds](bend_radial.md). The [combined criterion](slope_contact.md#8-a-signed-upper-bound-from-first-variations)
specifies where a uniform estimate is still needed.

## 1. A coordinate for the angular energy

Let \(P(x)\) denote the evolving pressure. Use
\[
 L=P(x)/G,\qquad t=\int_0^x\frac{d\xi}{L(\xi)},\qquad
 R=Q/L,\qquad E=\log G,\qquad U=\log(G^3 L).
\]
Primes in this note mean \(d/dt\), and all variations of fields
are at fixed \(t\). The coordinate covers \([0,\infty)\), since
\(L\to L_0=2(1-m)>0\), with \(1/3<m<1/2\) the upper homogeneous
root at \(K\). Put
\[
 D(U,E,K)=6GL-4L+L^2+K e^{-U},\qquad L=e^{U-3E}.
\]
The [log equations](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and their energy give
\[
 U''=-3(E')^2,\qquad R''=D_U,\qquad (RE')'=-D_E/6,
 \qquad R'U'-3R(E')^2=D .                                      \tag{1}
\]
In particular \((RU')'=D\), \(RE'=Q(\log G)_x\),
\(R'=Q_x-Q(\log L)_x\). These equations have action density
\(R'U'-3R(E')^2+D\). The angular constant occurs only in
\(K e^{-U}\) and does not force the \(E\) equation directly.
At the axis \(R=0,\ R'=1,\ E=\log g,\ U=\log(g^2P)\) and
\[
 U'(0)=\pi=\frac{P^2}{g^2}+2P-\frac{4(1-g)b}{g},\qquad
 \pi_1=X\pi=2+2P/g^2,\quad \pi_2=X^2\pi=2/g^2 .                 \tag{2}
\]

## 2. A linear field from infinity

Let \((M,\ell,n)\) solve the homogeneous Jacobi equations at fixed \(K\)
\[
 M''=D_{UU}\ell+D_{UE}n,\qquad
 \ell''=-6E'n',\qquad
 (Rn'+ME')'=-(D_{EU}\ell+D_{EE}n)/6 .                           \tag{3}
\]
There is a unique solution satisfying
\[
 M=1+O(t^{-1/2}),\qquad \ell=O(t^{-3}),\qquad n=O(t^{-5/2}),       \tag{4}
\]
with derivatives of the errors one power faster. Denote
\(M_0=M(0),\ M_1=M'(0)\). These limits are finite.

Here is a construction. The [half-line expansion](../../../ADS_VARIATION.md#a-half-line-formula)
gives \(E-E_\infty=O(t^{-1/2}),\ U-U_\infty=O(t^{-1})\), with
first and second derivatives gaining one and two powers respectively.
Indeed \(dt/ds=\sqrt Q/L\) grows as a positive multiple of
\(e^{\gamma s}\), \(\gamma^2=3m-1\), and the differential equations give
the derivative bounds. In particular \(R=a t^2+O(t^{3/2})\),
\(R'=2at+O(t^{1/2})\), \(a=(3m-1)L_0>0\).
Moreover \(D_{EE}/6\to L_0(6-8m)\) with error \(O(t^{-1/2})\).

On \([T,\infty)\) take \(n\) in the norm
\(\sup t^{5/2}(|n|+t|n'|)\). For any such input, integrate the
equation for \(\ell\) twice from infinity, then the one for \(M-1\).
The resulting functions in the norms of (4) are bounded linear
functions of \(n\), uniformly for large \(T\). For example
\(E'n'=O(t^{-5})\) and \(D_{UU}\ell+D_{UE}n=O(t^{-5/2})\).
Divide the last equation of (3) by \(R/t^2\) and move
\(tR'/R-2\) and the difference in the potential to the right.
With \(y=\log t\), this yields
\[
 n_{yy}+n_y+\frac{6-8m}{3m-1}\,n=f(y).
\]
The source contains \(-t^2 E''/R=O(t^{-5/2})\) and a linear
remainder bounded by \(C t^{-3}\|n\|\). This uses
\((M-1)E''+M'E'=O(t^{-3})\|n\|\). The two characteristic roots
have real part \(-1/2\), so backwards convolution from infinity
is bounded in the weight \(e^{5y/2}\), including the first derivative.
Its Lipschitz constant on the linear remainder is \(O(T^{-1/2})\).
Contraction and ordinary continuation give (3)–(4).

At the axis use \(\sigma=Rn'+ME'\), \(\theta=\ell'+6E'n\) as
variables. The only singular equation is
\(n'=(\sigma-ME')/R\), while \(\theta'=6E''n\).
In the first-order system the residue at zero has one nonzero
row, with zero diagonal and square zero. Conjugating by
\(I+\mathcal N\log t\), where \(\mathcal N\) is this residue,
leaves integrable coefficients \(O(1+|\log t|^2)\). Thus
\(n=O(1+|\log t|)\) and \(M,M',\ell,\theta,\sigma\) have limits.

## 3. Eliminating the second shooting variation

Put
\[
 (N,Z,H)=X(R,U,E),\qquad I=\int_0^\infty e^{-U}\ell\,dt.
\]
First \(XF=0\) holds if and only if
\[
                 M_0\pi_1-M_1/P=k_1 I.                         \tag{5}
\]
Subject to (5), define
\[
 \begin{aligned}
 C={}&6GL(\ell-2n)(Z-2H)^2-4L(\ell-3n)(Z-3H)^2\\
    &+8L^2(\ell-3n)(Z-3H)^2-Ke^{-U}\ell Z^2,\\
 B={}&\int_0^\infty
       [6 M(H')^2+12n'NH'-C-2k_1e^{-U}\ell Z]\,dt .
 \end{aligned}
\]
Then the **second derivative vanishes if and only if**
\[
              B=M_0(4/g^2+2/P)-(k_2+k_1/P)I .                  \tag{6}
\]
The sign of \(X^2F\) is the sign of the right side minus the left
side. The integral \(B\) is absolutely convergent whenever (5)
holds. It does not require a numerical second derivative of the
stable graph or any second variation of the orbit.

For the proof consider the concomitant
\[
 \Omega(N,Z,H)=M Z'-M'Z+\ell N'-\ell' N
          -6[n(RH'+NE')-H(Rn'+ME')] .
\]
Applying (1)–(3) gives \(\Omega'=-k_1e^{-U}\ell\).
Its axis value is \(M_0\pi_1-M_1/P\) by (2), since both axis
values \(H,N\) and the initial slope \(N'\) vanish. With
\((N_2,Z_2,H_2)=X^2(R,U,E)\), differentiating a second time gives
\[
 \Omega(N_2,Z_2,H_2)'=-6M(H')^2+C+2k_1 e^{-U}\ell Z
                       -k_2 e^{-U}\ell+12n(NH')'.
\]
Here \(C\) is the third differential of \(D\) in the two field
variables, evaluated on \((\ell,n),(Z,H),(Z,H)\).
The second concomitant starts at \(M_0\pi_2+M_1/P^2\).

For clarity, the terminal value of the first concomitant is a
positive multiple of \(XF\). At fixed proper distance \(s\), write
\(q=\sqrt Q,\ u=U_s\). By the [unstable mode calculation](halfline_search.md#1-an-equivalent-scalar-test),
the full state variation is \(O(e^{\gamma s})\) and
\(e^{-\gamma s}Xu\) tends to a positive multiple of \(XF\).
Here the differential of \(u\) at the equilibrium is the
positive normal to the union of stable leaves, and \(F\) has the
[matching orientation](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).
Passing to fixed \(t\) adds \(O(t)\) times the vector field
since \((\log q)_s=Q_x/(2q)\) and \(t_s=q/L\).
This changes \(Xu\) by \(O(1)\) since \(u_s=O(t^{-1})\).
Thus \(Z'=X(Lu/q)\) has limit a positive multiple of \(XF\).
The other terms of the concomitant tend to zero by
\(Z,H=O(t), H'=O(1), N=O(t^3), N'=O(t^2)\) and (4).
For the \(N'\) estimate one may differentiate
\(R'=Q_x-Q(\log L)_x\) directly in the proper-distance state.

When \(XF=0\), project the trial line to the stable surface by
replacing the \(F\) coordinate by zero as in the
[second variation at contact](slope_comparison.md#6-a-second-sign-reversal-required-by-triple-contact).
The projected curve agrees to first order. Its derivatives through
order two of \(U,E\) are bounded and their \(t\) derivatives are
\(O(t^{-3/2}(1+\log^2 t))\), by the weighted stable expansion and
the change of independent variable. Indeed parameter derivatives
of \(q,L\) divided by their values grow at most polynomially in
\(s\), through degree two, so the same holds for those of the
inverse \(s(t)\). The corresponding derivatives of \(R,R'\) are
\(O(t^2(1+\log^2 t)), O(t(1+\log^2 t))\). This gives absolute
convergence of \(B\) and \(nNH'\to0\). The second concomitant of
this projected curve tends to zero by (4). Subtracting it from
the actual second concomitant leaves the first concomitant of
a linear variation whose \(F\) differential equals \(X^2F\).
Consequently the second terminal value is a positive multiple
of \(X^2F\). Integrate by parts in \(12n(NH')'\), whose axis
boundary term also vanishes. Eliminating \(M_1\) by (5) gives (6).

## 4. Strict energy obstructions

There is a complementary estimate with no auxiliary field at infinity.
On each stable trajectory, integrate the first equation of (1) once
and twice from infinity. The expansion in §2 justifies both integrals.
With \(A(K)=2m^3(1-m)\) and \(V=\log(A/(g^2P))>0\), this gives
\[
              3\int_0^\infty (E')^2\,dt=\pi,\qquad
              3\int_0^\infty t(E')^2\,dt=V.                     \tag{7}
\]
At \(XF=0\), the projected family of §3 allows differentiation.
In particular
\[
 \int E'H'=\pi_1/6>0,\qquad
 \int tE'H'=XV/6<0 .
\]
These are two opposite strict signs for the same density.
At \(XF=X^2F=0\), put \(T=X^2 E\). Cauchy–Schwarz gives
\[
 \int E'T'=\pi_2/6-\int(H')^2
 <\frac{1}{3g^2}-\frac{(1+P/g^2)^2}{3\pi}
 =-\frac{g^2+4(1-g)b/g}{3g^2\pi}.
\]
The inequality is strict because proportional first derivatives
would contradict the two opposite signs. This estimate is negative
for \(b\ge-g^3/(4(1-g))\).

Here is a **weighted exclusion valid for either sign and all \(b\)**.
Let \(Y=P X\), differentiation in \(\log P\), and use the weighted
norm \(\|f\|_t^2=\int_0^\infty t f^2\,dt\). Then at a simultaneous zero
\[
 \boxed{\quad \|(Y^2 E)'\|_t >
      \frac{(YV)^2-2V\,Y^2V}{4\sqrt3\,V^{3/2}}
         >\frac{1}{4\sqrt3\,V^{3/2}} .\quad}                    \tag{8}
\]
Indeed \(YK>0,\ Y^2K=Pk_1+P^2k_2>0\), and \(A_K,A_{KK}<0\) by
[the volume computation](slope_comparison.md#6-a-second-sign-reversal-required-by-triple-contact).
Consequently \(YV<-1,\ Y^2V<0\). In the weighted Hilbert space (7)
gives \(\|E'\|_t=\sqrt{V/3}\). Its second derivative in \(\log P\)
is strictly greater than
\(\langle E',(Y^2E)'\rangle_t/\|E'\|_t\), by the strict
Cauchy–Schwarz inequality just noted. Differentiating the square root
gives (8). In particular the second logarithmic variation has a
strictly negative projection on the angular velocity, bounded away
from zero using the initial data only.

The estimate also applies in a finite-difference form to any three
stable slopes. Take \(P_1<P_2<P_3\) on the same line with
\(\log P_2=(1-\theta)\log P_1+\theta\log P_3\). Comparing the
three functions in their respective \(t\) coordinates, one has
\[
 \begin{aligned}
 \left\| E_2'-(1-\theta)E_1'-\theta E_3'\right\|_t
 &\ge \frac{\sqrt{V_2}-(1-\theta)\sqrt{V_1}-\theta\sqrt{V_3}}{\sqrt3}\\
 &>\frac{\theta(1-\theta)\log^2(P_3/P_1)}
                 {8\sqrt3\,V_1^{3/2}}.
 \end{aligned}
\]
The first bound is the triangle inequality. The function
\(\sqrt{V/3}\) along the entire slope interval has second derivative
less than \(-1/(4\sqrt3 V_1^{3/2})\) in \(\log P\), which proves
the second bound by concavity. This uses stability of only the three
specified inputs.

Thus any upper bound below the threshold in (8), or a strict
discrepancy in (6), excludes simultaneous contact. I have no uniform
estimate of either kind on the full remaining region. The
[algebra checks](contact_integral.py) test identities in the argument.
These results are outside Lean.

## 5. A common integral formula for the curvature tests

One can also recover the quantities in
[the fixed-level geometry tests](contact_geometry.md) from first
variations alone. Use independent jet coordinates
\[
     (\mathbf z,k)=(g,S,\log K).
\]
Here \(P\) is the unique positive solution of
\(4g(1-g)P(P-b)=e^k\) with \(P>b\).
Write \(U_i=\log(g^2P),\ E_i=\log g\), and
\(\sigma_0=\lim_{t\to0}(Rn'+ME')\), which exists by §2.

Define the following covector on jet space, freezing the coefficients
from the base solution:
\[
 \mathfrak n=M_0\,d\pi-M_1\,dU_i+6\sigma_0\,dE_i-I\,dK.        \tag{9}
\]
For any tangent \(\xi\in\ker\mathfrak n\), let \(B_\xi\) be the
integral \(B\) in §3 with
\((N,Z,H)=\partial_\xi(R,U,E)\) and \(k_1=\partial_\xi K\).
On this plane define the symmetric form \(\mathfrak b\) by its
quadratic values
\[
 \mathfrak b(\xi,\xi)=
    M_0\pi_{\xi\xi}-M_1(U_i)_{\xi\xi}
        +6\sigma_0(E_i)_{\xi\xi}-I K_{\xi\xi}-B_\xi .          \tag{10}
\]
All subscripts \(\xi\xi\) on the right denote derivatives of
explicit axis functions on **straight lines in the chosen coordinates**.

Indeed \(\mathfrak n=\nu\,dF\) and
\(\mathfrak b=\nu\,d^2F|_{\ker dF}\) for the same scalar \(\nu>0\).
The argument of §3 applies to an arbitrary initial variation.
The term \(6H(Rn'+ME')\) now contributes \(6\sigma_0\,dE_i\)
at the axis, and the corresponding second term contributes
\(6\sigma_0(E_i)_{\xi\xi}\). All other terms are handled exactly
as before since \(R(0)=0,\ R'(0)=1\) hold identically for the
regular jets. The terminal linear functional on variations is a
positive multiple of \(dF\), since it kills all tangents and has
the orientation established in §3. The difference with the
projected curve in the second-order argument uses this same
terminal functional. This proves (9)–(10).

For a check on the auxiliary field, there is the additional identity
\[
           M_0\pi=\ell(0)=-6\int_0^\infty t E'n'\,dt .
\]
Use the family
\((e^{-2s}R(e^s t),U(e^s t),E(e^s t))\)
in (1), which keeps \(K\) fixed but changes \(R'(0)\).
The derivative at \(s=0\) has constant concomitant with the field
in §2, zero at infinity by (4) and the base asymptotics. At the
axis \(N'(0)=-1,\ Z'(0)=\pi,\ N(0)=Z(0)=H(0)=0\), giving the
first equality. The second follows from (3) by integrating twice.

To apply these formulas let \(Z_{\rm ax}(k,c)=(g,S)\) denote the
stable projection, and put
\(q=|\partial_c Z_{\rm ax}|^2,\ J=\det(\partial_k Z_{\rm ax},
\partial_c Z_{\rm ax})\). In the notation of the geometry tests,
\[
 h=\frac{\mathfrak n_k}{|\mathfrak n_{\mathbf z}|},\qquad
 e=\frac{(\mathfrak n_S,-\mathfrak n_g)}
          {|\mathfrak n_{\mathbf z}|},\qquad
 \kappa=-\frac{\mathfrak b(v,v)}{|\mathfrak n_{\mathbf z}|},
 \qquad v=(e,0).
\]
Indeed the ordered tangent vectors of the stable graph in
\((\mathbf z,k)\) have cross product \((-S_c,g_c,J)\), a positive
multiple of \(\mathfrak n\) by the positive determinant in §1 of
the geometry tests and \(k_r>0\) there. In particular
\(\mathfrak n_{\mathbf z}\ne0\) and \(e=\partial_c Z_{\rm ax}/\sqrt q\).
Differentiate \(F=0\) twice in arclength on a fixed level to
obtain the formula for \(\kappa\).

At \(J=0\) take \(u=(0,0,1)\), also tangent. The parabolic test is
\[
 \boxed{\quad
 \mathfrak b(u,u)\mathfrak b(v,v)-\mathfrak b(u,v)^2
       =-\frac{|\mathfrak n_{\mathbf z}|^2}{q^2}\mathcal P .
 \quad}                                                        \tag{11}
\]
In the graph parameters \(i,j=k,c\), differentiating \(F=0\)
twice gives the matrix of \(\mathfrak b\) as
\(-|\mathfrak n_{\mathbf z}|\det(\partial_c Z_{\rm ax},
\partial_{ij} Z_{\rm ax})/\sqrt q\).
The determinant of the matrix of these planar determinants is
\(-\mathcal P\) by (2) of the geometry tests. The change of basis
to \(u,v\) has determinant \(1/\sqrt q\). This proves (11).
Thus the sign and vanishing in this test require only the angular
field of §2 and first variations along two tangent directions.
