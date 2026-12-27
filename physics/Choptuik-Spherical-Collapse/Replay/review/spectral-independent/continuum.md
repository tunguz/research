# Transfer to the actual signed return

[Scalar proof](close.py) · [Result](certificate.json) · [Additional rational checks](rational.py)

We assume the RT echo, optical change of variables, fixed-duration
linearization and regularity stated in the
[continuum source argument](../../output/verification/reduced/continuum_source.md).
Use the actual rising turn \(\phi\) as the origin of optical time. In the
complex anchored space \(H\) the squared norm is
\(|f(0)|^2+\int_0^1|f_x|^2\). Let \(P\) be the orthogonal projection
through degree 80, \(Q=I-P\), and \(\Pi_i\) the three disjoint
[observation bands](temporal.md). The dilation generator is
\(\mathscr D=-\nu x\partial_x\) and \(L=2\pi\).
The signed return of the true equation in this chart is
\[
 A=-q E_\lambda(L,0),\quad q=e^{T-2\nu L+\lambda L},\quad
 u'=(\mathscr D+N-\lambda)u .
\]
The weight cancels in the endpoint. Only the scalar field changes sign
at the echo, so \(N\) itself is periodic. The family for the count replaces
\(N\) by \(B_f P+\sigma(N-B_f P)\), \(0\le\sigma\le1\), keeping the
same cut. Here \(B_f\) is the new piecewise quintic acting on the low
coordinates. Periodic extension of the comparison is unnecessary.

## Integrated equations

Dilation by \(e^{-\nu t}\) is a contraction on \(H\). The bounded
piecewise continuous perturbations give mild solutions by Volterra
iteration, with the \(j\)-th iterate bounded by \((Ct)^j/j!\).
In particular the endpoint varies continuously in operator norm with
\(\sigma\). For \(p=Pu,h=Qu\), define \(g=\sigma(N-B_f)p\).
Allow a bulk force \(f\), and put \(k=g+f\). Then
\[
 \begin{aligned}
 p'&=(\mathscr D_P+B_f-\lambda)p+Pk+\sigma PNh-\sqrt\nu e\tau_h,\\
 \tfrac12(\|h\|_H^2)'&=-(\lambda+\nu/2)\|h\|_H^2
      -|\tau_h|^2/2+\Re\langle h,\sigma Nh+Qk\rangle_H,\\
 \|g\|&\le\sum_i\epsilon_i\|\Pi_i p\|.
 \end{aligned}                                                    \tag{1}
\]
Here \(e=(0,1,\sqrt3,\ldots,\sqrt{159})^t\), and norms of paths without
subscript are in \(L^2([0,L],H)\) or the scalar time space. The last
inequality uses the **full output** errors including the high driving
force.

For smooth inputs, integrate \(-\nu(xh_x)_x\) against each low
derivative polynomial. The interior term vanishes by orthogonality and
the boundary gives \(-\sqrt\nu e\tau_h\) with
\(\tau_h=\sqrt\nu h_x(1)\). In the full energy the cross term of
\(-|\tau_p+\tau_h|^2/2\) cancels upon subtracting low energy.
For rough data the derivative coordinate
\(v(r)=\sqrt{\nu x}u_x(x)\), \(x=e^{-\nu r}\), is an isometry on
the derivative part. The free map is \(e^{-\nu t/2}v(r+t)\), and its
exit trace has time norm at most the initial norm. For a full forcing
in \(L^1_t H\) the corresponding trace costs at most the integral
of its norm by Minkowski. Approximate the full mild solution and its
force by smooth data in these norms and subtract the continuous
low trace. This passes both integrated identities to the limit and
avoids evaluating derivatives of arbitrary \(H\) data at a point.
Because dilation preserves \(PH\), the high equation is autonomous
given \(Qk\), with free semigroup the compressed dilation. The same
trace construction applies to each separate high response by lifting
to the full forced equation and removing the low part.

## Uniform inner-circle bound

Use \(\lambda=.045\) and \(r=.9\). The twisted endpoint is
\(u(L)=-zu(0)/q\), \(|z|=r>q\). Write
\(Z=0.085351774\), an upper bound on \(\|NQ\|\), and
\(a=\lambda+\nu/2-Z>0.04380\). The first two columns of the
[finite gain table](finite.md) give, after summing against
\(\epsilon_i\), \(b<.106379,d<.306246\). Thus
\[
 \|g\|\le b\|Pk\|+b\|\sigma PNh\|+d\|\sqrt\nu\tau_h\|.
\]
Since \(\|\sigma Nh\|\le Z\|h\|\), expanding
\(\|\sigma QNh-Zh\|^2\ge0\) and using orthogonality gives
\[
 \Re\langle h,\sigma Nh\rangle_H\le
 Z\|h\|_H^2-\|\sigma PNh\|_H^2/(2Z).
\]
Drop the nonnegative endpoint change and complete the square in
\(\|h\|\). This yields
\[
 \frac{\|\sigma PNh\|^2}{2Z}+\frac{\|\sqrt\nu\tau_h\|^2}{2\nu}
 \le\frac{\|Qk\|^2}{4a},\qquad
 \|g\|\le c\|k\|,\qquad
 c=\sqrt{b^2+(Zb^2+\nu d^2)/(2a)}<.450032 .
\]
The last step uses Cauchy–Schwarz and \(Pk\perp Qk\).
This needs only a single high-input norm, with no time weight beyond
\(e^{-\lambda t}\). For zero force, \(k=g=0\), and the integrated
energy forces \(h=0\). Finite twisted invertibility then gives \(p=0\).

The endpoint at each \(\sigma\) is the sum of
\(W=-q_0D_\rho\), \(q_0=e^T\rho^2<.676,\rho=e^{-\nu L}\),
and a compact operator. Indeed the source gains one derivative on
each \(C^i\), and the finite moments extend to \(C^0\) by integration
by parts. Duhamel thus gives a remainder \(C^i\to C^{i+1}\),
also compact on \(H\) by \(H\hookrightarrow C^0\) compactly and
\(C^1\hookrightarrow H\) continuously. Since \(\|W\|<r\), the compact
alternative turns injectivity into invertibility on the circle. The
exterior Riesz projection is compact by subtracting the free one in
the resolvent integral. Norm continuity implies its finite rank is
constant. At \(\sigma=0\) the low space is invariant and the quotient
is a compression of \(W\). Thus the exterior rank is the finite count
\(81-78=3\). This conclusion already holds at the true turn.

Outside \(q_0\), if \((A-z)u=v\), then
\(u=(z-W)^{-1}((A-W)u-v)\). The Neumann inverse preserves every
finite order. Induction on generalized eigenvectors, beginning with
\(v=0\), gives smoothness and hence equality of the exterior generalized
eigenspaces on \(H\) and all integer \(C^i\), including \(C^0\).
Uniqueness gives compatible resolvents on common contours. The numerical
power constants below are in \(H\).

## Forced estimate needed for the parameter window

At \(\sigma=1\) let \(S_0,S_1\) be the **unweighted sums over bands** of
the two twisted gains. They are below 3912 and 62. We have
\(\|k\|\le\|f\|/(1-c)\), \(\|h\|\le\|k\|/a\),
\(\|PNh\|\le Z\|k\|/a\), and
\(\|\sqrt\nu\tau_h\|\le\sqrt{\nu/(2a)}\|k\|\).
Therefore
\[
 \|u\|\le U\|f\|,\qquad
 U=\frac{1/a+S_0(1+Z/a)+S_1\sqrt{\nu/(2a)}}{1-c}<21168 .
\]
From full energy with \(N_*=172.504639202\ge\|N\|\),
\[
 \|u(0)\|\le I\|f\|,\qquad
 I=\sqrt{2(N_*U^2+U)/((r/q)^2-1)}<4.292\cdot10^6 .
\]
To estimate \(v=(zI-A)^{-1}x\), propagate \(v\) from zero.
Subtract \((1-t/h)_+E_\lambda(t,0)x/z\), with \(h=.002\).
The resulting initial value is \(v-x/z=Av/z\), so this path has
the twisted endpoint. Its force on \([0,h]\) is
\(E_\lambda(t,0)x/(zh)\) by the mild equation. Its time norm is at
most \(e^{N_* h}\|x\|/(r\sqrt h)\). Hence
\[
 \|(zI-A)^{-1}\|\le I e^{N_* h}/(r\sqrt h)+1/r<1.506\cdot10^8 .
\]
The interior projection \(P_{\rm in}\) consequently satisfies
\(\|A^jP_{\rm in}\|\le1.356\cdot10^8(.9)^j\) by contour integration.
This supplies the spectral part of the explicit window argument.

## Forward comparison independent of the count

Take \(\lambda=.715\), \(\sigma=1\), \(f=0\), and again set
\(a=\lambda+\nu/2-Z\). Decompose the high path into its homogeneous
response and its response to \(Qg\) with zero initial data.
With \(X=\|h\|,Y=\|\tau_h\|\), inequality (1) gives
\(2aX^2+Y^2\le1\) for unit homogeneous input, and
\(2aX^2+Y^2\le2X\|Qg\|\) for the forced response.
For any nonnegative pair \(b,d\) of finite gains, the first ellipse
bounds \(bZX+d\sqrt\nu Y\) by
\[
 H(b,d)=\sqrt{b^2Z^2/(2a)+\nu d^2}.
\]
Translate the second ellipse by \(\|Qg\|/(2a)\) in \(X\). Adding
the direct \(b\|Pg\|\) term and using orthogonality gives the cost
\(C(b,d)\|g\|\), with
\[
 C(b,d)=\sqrt{b^2+(s+\sqrt{s^2+\nu d^2/(2a)})^2},\qquad s=bZ/(2a).
\]
For the causal gains summed against the band errors this is below
0.112284. With initial component norms \(p_0,h_0\) and finite homogeneous
observation gains \(o_i\),
\[
 g_* =\frac{p_0\sum\epsilon_i o_i+h_0 H(b,d)}{1-C(b,d)}
 \quad\text{bounds }\|g\|.
\]
For the identity and the orthogonal complement of the anchor, denoted
by \(M\), use the endpoint control gains \(b_M,d_M\). The low projected
endpoint and high endpoint bounds are
\[
 L_M=p_0\|MF\|+h_0 H(b_M,d_M)+g_*C(b_M,d_M),\qquad
 h_e=e^{-aL}h_0+g_*/\sqrt{2a}.
\]
The last formula follows by scalar comparison from the norm inequality
with damping \(a\) and Cauchy–Schwarz for the exponential convolution.
One can regularize the norm by adding a positive constant under the
square root and taking its limit.

For the unit anchor \(d_0\) write \(\ell=d_0^*\),
\(\Pi_u=I-u\ell\), \(\ell u=1\), \(\|u-d_0\|\le\Delta=4\cdot10^{-6}\).
At the true cut there is no extra short interval. The bounds for the full
norm and the low and high components of \(\Pi_u A\) are
\[
 qR_*,\quad q(L_\perp+\Delta R_*),\quad q(h_e+\Delta R_*),
 \qquad R_*=\sqrt{L_I^2+h_e^2}.
\]
Here \(L_\perp\) refers to the orthogonal complement of the anchor
inside the low space. Substitution of the two unit coordinate vectors
gives the columns in the certificate. In particular there is no need
to charge an unprojected high endpoint to the low row.

## The growing multiplier and complementary powers

For the integer anchor normalized to length one, the preceding calculation
gives the following outward rounding of the rows. The scalar code uses
the more precise upper bounds in [the certificate](certificate.json).
\[
 R=(1946.651,496.581),\qquad
 M=\begin{pmatrix}38.836&129.413\\ .632&6.023\end{pmatrix}.
\]
The full row acts on the low and high input norms. The two projected rows
majorize \(B_u=\Pi_u A|_{\ker\ell}\) componentwise, so the same holds
for their powers. In particular \(M(55,1)^t<41.25(55,1)^t\).
The weighted maximum norm, compared with the Euclidean component norm,
bounds \(\|B_u^j\|\) by \(\sqrt{55^2+1}(41.25)^j\).
For \(|z|\ge100\), sum the component Neumann series. With the unrounded
row ceilings this gives
\[
 K=\|(100I-M)^{-1}\|_F<.03022,\qquad
 J=\|R(100I-M)^{-1}\|_2<59.4 .
\]
These bound the norm of \((z-B_u)^{-1}\) and its composition on the
left with \(\ell A\). The separate certificate at rate 48.15 uses
\((48.15-M_{22}+M_{12},48.15-M_{11}+M_{21})\) for its weights.

Use the [independent trial](../trial-independent/README.md) with
\(m=100.15346556405219474910905\), \(D=\mathcal J W_1\),
\(c_D=\ell D\), \(r_D=(A-m)D\). Its bounds give
\(\|r_D\|\le\delta<6.104\cdot10^{-16}\),
\(|c_D-1|<e=10^{-18}\), \(\|D\|<1+e\).
Orthogonality gives
\(\|u_0-d_0\|\le2\sqrt e/(1-e)\) for \(u_0=D/c_D\).
For any allowed \(u\), writing \(u=d_0+w\), \(w\perp d_0\),
the map \(\Pi_u\) has row \((-w,I)\) into \(\ker\ell\). Thus
\(\|\Pi_u\|=\|u\|\). In particular \(\|\Pi_{u_0}\|\le U=(1+e)/(1-e)\).

For real \(z\in[100,101]\) define
\[
 w_z=(z-B_{u_0})^{-1}\Pi_{u_0}r_D,\qquad
 \Psi(z)=m+\frac{\ell r_D+\ell A w_z}{c_D}.
\]
The continuous real map satisfies
\[
 |\Psi(z)-m|\le(1+JU)\delta/(1-e)<3.69\cdot10^{-14},\qquad
 \|w_z\|\le KU\delta<1.85\cdot10^{-17}.
\]
Its image lies strictly inside the interval, hence there is a fixed point
\(\mu\). Applying \(\Pi_{u_0}\) and \(\ell\) verifies
\(Av=\mu v\) for \(v=D+w_\mu\).
Now \(u=v/c_D\) remains in the tilt ball since
\((2\sqrt e+KU\delta)/(1-e)<4\cdot10^{-6}\).
The diagonal blocks in \(\mathbb C u\oplus\ker\ell\) are
\(\mu,B_u\), proving algebraic simplicity.
The normalized left functional is
\[
 \Lambda=(\ell+\ell A(\mu-B_u)^{-1}\Pi_u)/c_D .
\]
Block multiplication gives \(\Lambda A=\mu\Lambda\), \(\Lambda v=1\).
Consequently \(\|\Lambda\|\le(1+J(U+KU\delta/(1-e)))/(1-e)<60.40\)
and \(|\Lambda D-1|\le\|\Lambda\|\|w_\mu\|<1.12\cdot10^{-15}\).
Finally \(\Pi_u A=B_u\Pi_u\) implies
\[
 A^j-\mu^j v\Lambda=(I-v\Lambda)B_u^j\Pi_u.
\]
Using \(\|I-v\Lambda\|\le1+\|v\|\|\Lambda\|\) gives
\(\|A^j-\mu^j v\Lambda\|\le3378(41.25)^j\) and
\(\|A^j\|\le3438\mu^j\) for all \(j\ge0\).
These prices use the full machine-recorded ceilings.

The [analytic gauge identities](../../output/verification/reduced/section_proof.md)
supply two nonzero eigenvectors with distinct multipliers \(1\) and
\(\rho^{-1}\in(2.87,2.88)\). Together with \(\mu\) they exhaust the
three exterior dimensions, so both gauge multipliers are simple too.
The numerical count and construction of the growing line do not use
the gauge identities. They are needed to identify the other two lines
and interpret the quotient. The interval for \(\gamma=T/\log\mu\)
uses monotonicity on the positive multiplier interval and Arb's logarithm.
No nonlinear or global conclusion follows from these spectral facts alone.
