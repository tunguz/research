# Exact algebra of the return and the moving section

[Verifier](algebra.py) · [Identity list](algebra.json) · [Independent tests](test_algebra.py)

The calculation uses the radial equations for real waves and the definitions
below. There are no imported coefficient, trajectory or comparison files.
Eight groups of checks reduce 96 scalar rational identities, including
matrix entries, to zero polynomial numerators in formal jets. Equations
involving \(1/y\) are checked first for \(0<y\le1\). Regularity and
integral limits justify the axis statements separately. Formal independence
of the jets suffices for each implication, since the displayed derivative
rules incorporate the constraints in use.

Run from the repository root with Python and SymPy. The recorded run used
SymPy 1.14.0. Seven tests passed, including direct polynomial integrations
of the first variation, row norm and centered covariance, a nonconstant
analytic profile for the curvature drive, and rejections of a sign
change, a missing factor two and the wrong velocity multiplier.

~~~sh
.venv/bin/python -B review/retention-independent/algebra.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/retention-independent/test_algebra.py
~~~

## 1. The three transport equations

Write \(A_i v(y)=\int_0^1 t^i v(ty)\,dt\), \(w=h_y\),
\(n=A_1w\), \(g=\exp(\int_0^y2z n(z)^2\,dz)\),
\(G=g/\int_0^1g\), \(b=A_0G\). Then
\[
 (y^2 n)'=yw,\quad G'=2yn^2G,\quad (yb)'=G,\quad
 b_y=yS,\quad S=2A_2(n^2G),\quad b_{yy}=2n^2G-2S .
\]
Indeed \((y^3 S)'=(y(G-b))'=2y^2n^2G\), with vanishing primitive
at the origin. Here primes indicate radial derivatives. The two identities
for \(h- A_0 h=yn\) and \(n(0)=w(0)/2\) follow by integration by parts
and continuity, respectively. Use one initial additive constant in \(h\),
transported by the equation. Define
\[
 \mathcal D_b=\partial_s+(y-b)\partial_y,\quad
 R=2yn^3G-3b_y n,\quad Z=6n^2G-3S.
\]
Differentiating \(h_s=(b-y)w+(G-b)n\) gives
\[
 \begin{aligned}
 \mathcal D_b w&=(2b_y-1)w+R,\\
 \mathcal D_b w_y&=(3b_y-2)w_y+2b_{yy}w+R_y,\\
 R_y&=Z(w-2n)+2n^3G+4y^2n^5G-3b_{yy}n.
 \end{aligned}
\]
These are the identities in the radial group. The slope transport identity
follows for \(C^1\) waves by differentiating the integrated equation along
characteristics, or by smooth approximation in that norm on an existing
slab. The displayed right side needs only the first derivative of the
wave. At the axis, \(2 n_s=b(0)w_y(0)-w(0)\). At a turn the value and
slope of \(w_s\) are \(b(0)w_y(0)\) and \(b(0)w_{yy}(0)-2w_y(0)\)
for a smooth profile.

Let differences be perturbed minus background, subscript 1 denote the
perturbed endpoint, and subscript 0 the background. Set
\(u=\Delta h\), \(q=u-A_0u=y\Delta n\).
On the segment \(w=w_0+\theta\Delta w\), dots denote \(\partial_\theta\)
and brackets denote integration over \(0\le\theta\le1\).
The transport group first subtracts endpoint identities along
\(\mathcal D_{b_1}\). The segment group then expresses the endpoint
differences by the fundamental theorem of calculus. In particular
\[
 \begin{aligned}
 \mathcal D_{b_1}u&=\Delta[(G-b)n]+w_0\Delta b,\\
 \mathcal D_{b_1}\Delta w&=(2b_{1,y}-1)\Delta w
      +w_{0,y}\Delta b+2w_0\Delta b_y+\Delta R,\\
 \mathcal D_{b_1}\Delta w_y&=(3b_{1,y}-2)\Delta w_y
     +w_{0,yy}\Delta b+3w_{0,y}\Delta b_y
     +2b_{1,yy}\Delta w+2w_0\Delta b_{yy}+\Delta R_y .
 \end{aligned}
\]
Only background derivatives appear attached to the velocity mismatch.
In the slope equation the checker expands the full product rule on
\(R_y\) with independent \(\dot n,\dot G,\dot S,\dot w\), so each
absolute contribution can be priced separately.

To initialize the comparison, take the initial mean of \(u\) to be
zero. The section constraint \(\Delta w(0)=0\) and the derivative
allowance \(\epsilon\) give
\(|u(y)-u(z)|\le\epsilon|y^2-z^2|/2\). Averaging the right side in
\(z\) bounds \(|u(y)|\) by
\(\epsilon[1/3-(1-y)(4y^2+y+1)/6]\). Half the double integral of
the squared bound on the difference is \(\epsilon^2/45\), an upper
bound on \(\|u\|_2^2\). These better constants use the fixed axis value.

## 2. Varying the normalized lapse

Let \(F=yb\), \(L=nF\), \(M=n(1-F)\),
\(A=\int_0^y Lq\) and \(B=\int_y^1 Mq\).
Since \(\dot n=q/y\), linearizing \((\log G)_y=2yn^2\) gives
\((\dot G/G)'=4nq=4(A-B)'\). Determine the missing constant by
introducing
\[
 H=4[(F-1)A-FB].
\]
Both endpoints of \(H\) vanish and \(H'=4G(A-B)\). The derivative
\(\dot G\) must have zero integral. Any two solutions of the linearized
logarithmic equation differ by a constant times \(G\), which has
integral one. Thus
\[
 \dot G=4G(A-B),\qquad y\dot b=H,\qquad
 \dot b_y=4[(b_y+1/y^2)A-b_y B].
\]
This also accounts for the normalization at the outer edge. Near the
axis \(L=O(y)\), \(q=O(y)\), so \(A=O(y^3)\) and the formulas
have finite limits.

Substitution in the primitive forcing gives
\[
 \mathcal D_{b_1}u=\langle b_y u+Ku\rangle,\quad
 Ku=aA+dB-b_y A_0u,
\]
\[
 a=4[nG-(w_0-n)(1-F)/y],\qquad
 d=-4[nG+(w_0-n)b].
\]
For \(C=2w_0-3n\) the wave forcing beyond the diagonal equals
\[
 \left\langle w_{0,y}\dot b+C\dot b_y+2yn^3\dot G+Zq\right\rangle
 =\left\langle 4(A_1^* A/y+B_1^* B)+Zq\right\rangle,
\]
where the stars here denote scalar coefficients
\[
 A_1^*=-(1-F)w_{0,y}+C(y b_y+1/y)+2y^2 n^3G,\qquad
 B_1^*=-bw_{0,y}-C b_y-2yn^3 G .
\]
The two integral terms in the last formula have disjoint supports on
the \(q\) input, so their costs combine in quadrature. One has
\(\|q\|_2\le\|u\|_2\) by integrating
\((y(A_0u)^2)'=u^2-q^2\). Close to the axis use
\(|A|/y^2\le\sup_{[0,y]}|nb|\|u\|_\infty\) instead, from
\(|q|\le2\|u\|_\infty\). Applying the latter estimate to only the
\(C/y\) term in \(A_1^*\) is valid when the other terms use the
correspondingly reduced coefficient.

For the slope difference the segment integrand after removing the
diagonal and \(2b_{1,yy}\Delta w\) can be grouped as
\[
 w_{0,yy}\dot b+C_u\dot G+C_n\dot n+C_S\dot S+Z\Delta w
\]
with
\[
\begin{aligned}
C_u&=6n^2 w-16n^3+4y^2n^5+4n^2w_0,\\
C_n&=(12nw-48n^2+20y^2n^4+8nw_0)G+12S,\\
C_S&=3y w_{0,y}-4w_0-3w+12n.
\end{aligned}
\]
Again the first two terms have disjoint \(q\) costs after collecting
coefficients of \(A/y,B\). A separate check replaces \(-3 S w\) in
\(R_y\) by \(-3 S w_0\) along the chord and restores
\(-3 S_1\Delta w\) at the endpoint. This would allow setting
\(w=w_0\) in \(C_S\) alone provided the last coefficient becomes
\(6n^2G-3S_1\). The direct formula above needs no endpoint correction.

### Second derivative for smooth waves

Differentiating the slope equation gives
\(\mathcal D_b w_{yy}=(4b_y-3)w_{yy}+R_2\) and
\(R_2=3b_{yy}w_y+\partial_y(2b_{yy}w+R_y)\).
For \(p=w_y\), \(m=n_y\), the curvature group verifies
\[
\begin{aligned}
 R_2&=G P_2+S Q_2+S_y H_2,\\
 P_2&=16n^2p+20nmw-48n^2m+20y^2n^4m+20yn^4w-24yn^5+8y^3n^7,\\
 Q_2&=12m-13p,\qquad H_2=12n-7w .
\end{aligned}
\]
Here \(S_y=4 A_3(G n(m+y n^3))\).
In the difference equation the extra terms are
\(\Delta b\,w_{0,yyy}+4\Delta b_y\,w_{0,yy}+\Delta R_2\).
With the other endpoint fields fixed, \(R_2\) is affine in \(p,m\),
including the integral in \(S_y\). First isolate changes in these two
inputs at the perturbed endpoint. Then apply the segment calculation
with \(p,m\) frozen at their background values. Thus the \(S_y\) used
in the latter product variation has \(m=m_0\), even while \(n,G\)
vary. This is an algebraic difference of the displayed formula, without
requiring the frozen derivative and the varying function to form a
consistent jet. The estimate uses \(\|\Delta m\|_\infty\le
\|\Delta p\|_\infty/3\) from \(m=A_2p\).

## 3. Exact row energy by a boundary term

Define \(P(y)=\int_0^y L(z)/z\,dz\) and
\(Q(y)=\int_y^1 M(z)/z\,dz\). Using \(q=u-A_0u\), the triangle
kernels acting directly on \(u(z)\) are
\[
 K(y,z)=
 \begin{cases}
 a(y)[L(z)+P(z)-P(y)]-d(y)Q(y)-S(y),&z<y,\\
 d(y)[M(z)-Q(z)],&z>y .
 \end{cases}
\]
For example \(A=\int_0^y(L+P)u-P(y)\int_0^y u\), and
\(B=\int_y^1(M-Q)u-Q(y)\int_0^y u\), as seen by differentiating
and fixing the zero at the correct endpoint. The kernel group verifies
both differentiation identities.

For a direct norm calculation fix \(y>0\) and take
\[
 r(z)=
 \begin{cases}
 a(y)(P(z)-P(y))-d(y)Q(y)-S(y),&z<y,\\
 -d(y)Q(z),&z>y.
 \end{cases}
\]
On either triangle \(K(y,z)=zr'(z)+r(z)\) and hence
\(K(y,z)^2=(zr')^2+(zr^2)'\).
The two exterior boundary terms are zero. At \(z=y\) the two
one-sided terms give \(y[(dQ+S)^2-d^2Q^2]\). This proves directly
\[
 \int_0^1 K(y,z)^2\,dz
 =a^2\int_0^y L^2+d^2\int_y^1 M^2+yS^2+2d b_y Q .
\]
No completeness assertion about the change \(u\mapsto q\) is needed.
Since \(a=O(1/y),L=O(y),Q=O(1+|\log y|)\), the row norm is bounded
as \(y\downarrow0\), proving Hilbert–Schmidt integrability. For a
cell touching zero one may use the sum
\(|a|\|L\|_{2,[0,y]}+|d|\|M\|_{2,[y,1]}+\sqrt y|S|\)
with \(\|L\|_{2,[0,y]}\le \sup|nb|\, y^{3/2}/\sqrt3\).

On \(z<y\), the transposed kernel is \(d(z)(M(y)-Q(y))\).
Set \(m_0=\int_0^y d\) and \(m_1=\int_0^y d(L+P)-P(y)m_0\).
Then \(m_1'=dL-nb\,m_0\), and
\[
 \operatorname{tr}(K^2)
 =2\int_0^1(M-Q)[a m_1-(dQ+S)m_0]\,dy .
\]
For the part with \(y\) in the first cell, both variables lie in its
square. The inequality \(2ij\le i^2+j^2\) bounds that part by the
integral of the full row squares over the cell. This avoids evaluating
\(Q(0)\).

For the symmetric part, symmetrizing the squared kernel also gives
\(\|K_s\|_{\rm HS}^2=(\|K\|_{\rm HS}^2+\operatorname{tr}(K^2))/2\).
The unit constant has quadratic value \(-\int b_y=b(0)-1\le0\) because
\(q=0\) on constants and \(b_y\ge0\). The squared negative part of
this compact self-adjoint operator therefore contributes at least
\((1-b(0))^2\) to the squared Hilbert–Schmidt norm. The positive part
is bounded by the square root of the remaining budget.

### Direct centered covariance used by the numerical proof

At fixed \(y\), take \(T(z)=L(z)+P(z)-P(y)\),
\(\bar d(y)=y^{-1}\int_0^y d\), \(g=M(y)-Q(y)\) and
\(D=d(y)Q(y)+S(y)\). On the lower triangle the kernel plus its
transpose is \(a(y)T(z)+g d(z)-D\). Three derivative identities
give the integrals needed for its square,
\[
\begin{aligned}
 T&=(z(P(z)-P(y)))',\\
 T^2-L^2&=(z(P(z)-P(y))^2)',\\
 dT-L(d-\bar d)&=(z\bar d(z)(P(z)-P(y)))'.
\end{aligned}
\]
Each right side integrates to zero over \([0,y]\). In particular
\(\int_0^y dT=m_1=\int_0^y L(d-\bar d)\).
Writing \(\ell^2=\int_0^y L^2\), the lower triangle integral of
the squared sum is
\[
 (ya)^2\ell^2/y^2+
 y[g^2(\overline{d^2}-\bar d^2)+(g\bar d-D)^2]
 +2(ya)g(m_1/y).
\]
Half of this expression integrated in \(y\) gives exactly the squared
Hilbert–Schmidt norm of the symmetric part. On the first square use
the full row bound, since symmetrization on a square cannot increase
that norm. The centered formula avoids estimating the trace separately.

For the primitive energy, integration by parts with velocity \(y-b_1\)
gives zero flux at one and a nonpositive term at zero. The resulting
diagonal rate is
\[
 (1-b_{1,y})/2+\langle b_y\rangle
 = [1+\langle b_y\rangle+\langle b_y-b_{1,y}\rangle]/2.
\]
If \(|b_y|\le k\), \(|\dot b_y|\le m\), this is at most
\((1+k+m/2)/2\) because \(\int_0^1(1-\theta)d\theta=1/2\).
The checker uses the exact flux derivative and the two coefficient
symbols independently.

## 4. Optical time and gauge

Let \(J=e^U/\int_0^1e^U\), \(Y=\int_x^1J\), \(j=w(s,Y)\),
\(c=\nu J(1)\int_0^1g\), \(B=cG,K=cb,H_b=cS,F=c b_y\) after
composition with \(Y\). In this section these letters denote optical
quantities. By the change of variable \(Y'=-J\),
\((Y^2n)'=-JYj\), \((YK)'=-JB\),
\((Y^3H_b)'=-2JY^2n^2B\), and \((\log B)'=-2JYn^2\),
with primes now in \(x\). At the axis \(K(1)=B(1)=\nu J(1)\).
Write \(\mathcal T=\partial_t+\nu x\partial_x\).
Given \(\mathcal T U=F(0)-F\), differentiation of the normalization
uses \(\int JF=c-\nu J(1)\) and \(\int xJ'=J(1)-1\), yielding
\[
 \mathcal T\log J=c-\nu-F,\quad
 \mathcal T Y=cY-K,\quad
 \mathcal T j=(2F-c)j+(2Bn^2-3H_b)Yn .
\]
For the middle identity, integrate \(\mathcal T J+\nu J\) over
\([x,1]\) and subtract the endpoint \(\nu J(1)\).
For an initial relabelling \(\varphi\), set \(k=e^{-\nu t}\),
\(X=\varphi(kx)/\varphi(k)\). The new phase derivative is
\(k\varphi'(k)/\varphi(k)=X'(1)\), and
\(\mathcal T X=\nu X'(1)X\). The additional log derivative in
the normalized label vanishes under \(\mathcal T\).
At the return \(k=\rho\) the displacement \(h\) becomes
\((h(\rho x)-xh(\rho))/\rho\), so the derivative relative to its
value at the cone evolves by composition with \(\rho x\).

For a moving generator \(r'=r-C\), \(C=b(s,r)>0\), the new log
clock has derivative \(C/r\) and radius coordinate \(y/r\).
The substitutions \(w\mapsto rw,n\mapsto rn,G\mapsto G/C,
b\mapsto b/C\) follow by changing radial variables in the normalized
integrals. The verifier checks the transformed characteristic speed,
reaction and transport of the wave, including the variation of \(r\).
The return foot has derivative \(\rho\) at one, hence the variation
of \(r(T)\) with respect to initial radius is \(1/\rho\).
At fixed new log time the old time varies by \(1/\rho-1\).
The raw terminal wave and its derivatives have opposite sign from
the initial ones. Restoring the sign yields
\(P_*v_b=\rho^{-1}v_b+(\rho^{-1}-1)a\), with
\(v_b=f+yf'\), \(a=w_s(0,\cdot)\). Autonomy gives \(P_*a=a\).
The other eigenvector is thus \(v_b+a\).

The gauge jet matrix has columns \((a(0),a'(0))\) and \((0,2f'(0))\).
A third arbitrary linear observation in each column lets the checker
verify the projection on the whole profile by testing
\[
 (I-v_b\,\partial_0/(2f'(0)))(I-a\,\mathrm{ev}_0/a(0)).
\]
The two rows vanish on the projected data. Both gauges are killed,
section tangents are fixed and the projection is idempotent. The slope
correction follows by varying \(l^2 W'(0)=f'(0)\). Nonvanishing of
the two denominators is a separate numerical obligation.
These exact calculations check the algebra used in the [analytic
graph argument](graph.md). They do not establish existence,
regularity or any numerical tube size.
