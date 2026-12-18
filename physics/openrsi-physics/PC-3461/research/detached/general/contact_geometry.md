# Fixed-level curvature and the two additional critical points

Use the [prescribed pair](halfline_order.md) \(g=G(0)\),
\(S=-G_{xx}(0)\), and the signed graph \(V_*(K,c)\) of regular
stable half-lines. Here \(0<K<32/729\) and either \(c>0\) or
\(c<0\). Write \(F=V-V_*(K,c)\) and
\(X=\partial_P+2(1-g)\partial_D\) in raw jets,
\(D=2(1-g)(P-g)-S\). The [compactness theorem](slope_contact.md#1-compactness-and-a-uniform-finite-bound)
bounds the set \(XF\le0\) away from every edge of the open chart.
We work separately on each sign.

**Results.** Write \(k=\log K\) and \(Z(k,c)=(g,S)\) on the stable
surface. All of the following functions are evaluated on that surface.
\[
\begin{aligned}
 J&=\det(Z_k,Z_c),& q&=|Z_c|^2,&
 \eta&=Z_k\cdot Z_c/q,\\
 W&=\partial_k-\eta\partial_c,& L&=WJ,&
 \Omega&=\det(Z_c,Z_{cc}),\qquad \mathcal P=J_c^2+\Omega L .
\end{aligned}
\]
In particular \(q>0\). The sign of \(J\) is the sign of \(XF\).
At \(J=0\), the sign of \(L\) is the sign of \(X^2F\).

* **An independent test for strict positivity.** If \(XF\) vanishes
  anywhere then there is a point satisfying \(J=\mathcal P=0\).
  If there is no point with \(J=J_c=J_k=0\), every critical circle
  must have at least two distinct points satisfying \(J=L=0\)
  with opposite signs of \(J_c\), and at least **two other points**
  satisfying \(J=\mathcal P=0\), with \(L\ne0\). The two tests can
  therefore be separated. Ruling out \(J=\mathcal P=0\) suffices
  to exclude all simultaneous first- and second-derivative zeros.
* **A test using second derivatives only at fixed angular constant.**
  Put \(h=J/\sqrt q\) and \(\kappa=\Omega/q^{3/2}\).
  If uniqueness fails, for every regular value \(t\) between
  \(\min h\) and zero there is an integral curve of \(W\) with
  \(k_1<k_2,\ h(k_1)=h(k_2)=t,\ h<t\) between, such that
  \[
       \boxed{\quad
       \kappa(k_2)\exp\!\left(\int_{k_1}^{k_2} h\kappa\,dk\right)
       <\kappa(k_1).\quad}                                    \tag{1}
  \]
  This uses first derivatives of the stable graph and its
  \(c,c\) derivative alone. If zero is a regular value the same
  necessary condition holds with \(t=0\). No regularity of the
  zero level is needed for the negative-level assertion.

The second criterion is for **uniqueness**. It permits a zero of
\(XF\) at which \(XF\) stays nonnegative nearby. The first criterion
also tests for such zeros. Both are implications. The signs needed
to finish the interior problem have yet to be certified.
The [symbolic replay](contact_geometry.py) checks the local identities.
These arguments are outside Lean.

## 1. A vertical coordinate and the projected Jacobian

The coordinate
\[
                    r=D/g=K/(2B),\qquad B=g^2P
\]
makes sense on both signs. In \((g,S,r)\),
\[
 P=g+\frac{S+gr}{2(1-g)},\qquad
 X=\frac{2(1-g)}g\,\partial_r,\qquad
 k_r=\frac1r+\frac{g}{2(1-g)P}>0.
\]
The vertical derivative here holds \(g,S\) fixed. At fixed \(k,c\),
\(r_V=r\), since \(B=A(K)e^{-V}\). The change of variables
\((k,c,V)\mapsto(g,S,r)\) has determinant
\[
                         C=2g(1-g)PrV>0 .
\]
Indeed use the intermediate variables \((k,\log B,\log g)\).
The first determinant is \(-V\) since
\(\log g=\log\widehat g-cV\) and \(\widehat g\) depends only on \(K,B\).
The second is \(-2g(1-g)Pr\).

Write \(R=(Z,r)\) on the stable graph. The change from \(V\) to \(F\)
does not change the determinant, so
\[
               N=R_k\times R_c=C\nabla_{g,S,r}F,\qquad
               J=N_r=C F_r .
\]
In this expression \(N_r\) is the vertical component of \(N\).
If \(Z_c=0\), the equation \(dk(R_c)=0\) and \(k_r>0\) imply
\(R_c=0\), impossible. At \(J=0\) one has \(Z_k=\eta Z_c\), hence
\(WR=e_r/k_r\), where \(e_r\) is the upward unit coordinate vector.
Consequently \(L=C F_{rr}/k_r\) there. The signs follow because \(X\)
is a positive multiple of the vertical derivative, constant along
each line. The pair of conditions \(J=L=0\) is precisely the
[simultaneous contact test](slope_contact.md).

At \(J=0\),
\[
  N=\frac{1}{k_r}(-S_c,g_c,0),\qquad
  k_r^2\det\big(N\cdot R_{ij}\big)_{i,j=k,c}
                         =-\mathcal P .                      \tag{2}
\]
For the second equality put \(\omega_{ij}=\det(Z_c,Z_{ij})\).
Then \(N\cdot R_{ij}=\omega_{ij}/k_r\),
\(J_j=-\omega_{kj}+\eta\omega_{cj}\), and
\(\omega_{cc}=\Omega\). Expanding the determinant gives (2).
Thus \(-\mathcal P\) gives the sign of Gaussian curvature in these
coordinates. In particular a regular simultaneous contact has
strictly negative Gaussian curvature, since \(L=0\) and
\(\nabla J\ne0\) force \(J_c\ne0\).

## 2. The rotation of the fixed-level tangent

Write \(e=Z_c/\sqrt q=(\cos\theta,\sin\theta)\) and
\(n=(-\sin\theta,\cos\theta)\). There is a single smooth real lift of
\(\theta\) on each signed chart, since that chart is simply connected
and \(Z_c\) never vanishes. The fixed-level curves move with signed
normal velocity \(-h\) when their labels are transported by \(W\).
In detail
\[
 WZ=-h n,\qquad W\theta=-h_c/\sqrt q,\qquad \theta_c=\Omega/q .
                                                               \tag{3}
\]
For the middle formula differentiate \(WZ\) in \(c\), using
\(W Z_c=\partial_c(WZ)+\eta_c Z_c\), and dot with \(n\).

At a regular point of \(J=0\) orient its level curve by
\(T=(-J_c,J_k)=-J_c W+L\partial_c\). Equation (3) gives
\[
                 TZ=LZ_c,\qquad T\theta=\mathcal P/q.          \tag{4}
\]
If the zero level is nonempty, its compactness gives an extremum of
the lifted angle there. Either \(\nabla J=0\), which gives
\(\mathcal P=0\) directly, or the second formula in (4) gives it.
A negative \(J\) anywhere also implies a zero, by compactness of
\(\{J\le0\}\) and connectedness of each open chart. This proves
the independent strict test.

More precisely, suppose a component of the zero level is a regular
circle. Choose a label \(\ell\) for \(W\) near the circle with
\(W\ell=0,\ \ell_c>0\). To do this, extend \(\eta\) to a smooth
compactly supported function on the plane agreeing on a neighborhood
of the circle. Use the \(c\) value at any fixed \(k\) of the extended
flow as label. The scalar variational equation gives strict positivity
of \(\ell_c\). The maximum and minimum of \(\ell\) on the closed disk
bounded by the circle are distinct and are attained on the circle.
At each extremum \(T\ell=L\ell_c=0\). The two \(J_c\)'s are
nonzero and have opposite signs because \(\nabla J\) always points
to the same side of the circle, whereas \(\nabla\ell\) points
outward at a maximum and inward at a minimum.

At both of those points \(T\theta=J_c^2/q>0\). The lift is therefore
nonconstant, and (4) forces two additional points with
\(\mathcal P=0\) at its maximum and minimum. Each has \(L\ne0\).
Moreover every regular value of the lifted angle strictly between
its two extremes is taken at points with opposite signs of
\(T\theta\). By (2) these points have the same oriented unit normal
and opposite Gaussian curvatures. This uses the angle of the projected
fixed-level tangent, which exists even where the projection of the
critical circle itself has a cusp.

## 3. A weighted curvature comparison between two levels

Suppose \(J<0\) somewhere, as is necessary and sufficient for failure
of uniqueness by the [two-point theorem](halfline_order.md).
The minimum of \(h\) exists by compactness. For a regular value
\(\min h<t<0\), the set \(D_t=\{h\le t\}\) is a compact planar domain
with smooth boundary. Regular values are dense by Sard's theorem.
The same proof applies to \(t=0\) when regular.

Use a label as in §2, this time agreeing with \(W\) on a neighborhood
of \(D_t\), and put \(\lambda=\sqrt q/\ell_c>0\). In the coordinates
\((k,\ell)\) one has
\[
       \partial_k Z=-h n,\qquad \partial_\ell Z=\lambda e,\qquad
       \partial_\ell\theta=\lambda\kappa,\qquad
       \partial_k\log\lambda=h\kappa.                           \tag{5}
\]
Here \(\partial_k\) holds the label fixed. The last equality follows
by taking the \(e\) component of the two orders of differentiation
of \(Z\).

On the boundary use \(T_t=(-h_c,h_k)\) and time \(d\tau\) with this
velocity. It orients the boundary with the domain to the left, since
\(\nabla h\) points out. By (3)
\[
           T_t\theta=\frac{h_c^2}{\sqrt q}
                      +(\partial_\ell\theta)\,T_t\ell .
\]
The angle is single-valued. Its total change around each boundary
circle is zero. Moreover \(h_c\) cannot vanish identically on such
a circle since \(T_t k=-h_c\) and a closed regular circle cannot lie
in the line \(k=\mathrm{constant}\). Summing gives
\[
             \oint_{\partial D_t}\lambda\kappa\,d\ell
             =-\oint_{\partial D_t}\frac{h_c^2}{\sqrt q}\,d\tau<0 .
                                                               \tag{6}
\]
Apply Green's theorem in the orientation-preserving coordinates
\((k,\ell)\). The left side is the integral over \(D_t\) of
\(\partial_k(\lambda\kappa)\,dk\,d\ell\). Slicing at regular
\(\ell\) values on the boundary expresses this as an integral of
sums of right minus left endpoint values of \(\lambda\kappa\) over
intervals in \(k\). Almost every label is regular and the slices
there have finitely many endpoints by compactness. Hence some
interval with \(h<t\) in its interior has a strictly smaller right
endpoint value. Integrating the last equation of (5) gives (1).

In (1), \(W\), the endpoints and the weight can be obtained without
mixed second derivatives or \(k,k\) derivatives. This comparison
requires control along the whole selected segment. The local
second-derivative test (2) instead uses the full Hessian at one
point.

## 4. Replay

From the problem root with Python 3 and SymPy run

~~~sh
python3 -B research/detached/general/contact_geometry.py
~~~

The script checks the two coordinate determinants, the three signs
in §1, the curvature identity (2) and the frame identities in (3)–(5)
as algebraic identities. The compactness input, angular lift and
integration arguments are written proofs.
