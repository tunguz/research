# Warp crossing and an all-order test for detached components

Normalize the axis interval to \([0,1]\), \(\Lambda=-1,c=1\), and take any
regular non-affine profile with \(K>0\), of either sign. Write
\[
 \delta_j=3j(j+7)+28,\qquad b_j=10/\delta_j,\qquad m_j=(1-b_j)/3.
\]
Let \(n\) be its order and \(b=b_n\). Then

1. **Every profile crosses its homogeneous resonance value.**
   \(\min G<m_n<\max G\). For example, \(\max G\le7/26\)
   forces order zero.
2. **No compact detached component can stay within the three bounds**
   \[
    |G-m_n|\le b^{3/2}/10,\qquad
    \sqrt Q\,|G'/G|\le b^{3/2}/5,\qquad
    Q|G''/G|\le b^2/5.                                      \tag{1}
   \]
   In fact every profile satisfying (1) has trivial regular linearized
   kernel with the interval, both slopes and \(K\) fixed. This holds
   without a bound on \(P\), a positive lower cutoff on \(K\), or a
   lower bound on the amplitude of \(G'''\).

The second claim uses the [support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).
At [orders zero through eleven](CONNECTIVITY.md#1-which-low-orders-are-settled-near-zero)
every detached component would be compact. The test leaves open
components that exit these bounds. The arguments here are analytic,
outside Lean. Run `python3 verify_warp_crossing.py` with SymPy for
the exact substitution and the final positivity check.

## 1. An exact spectral comparison

Put \(R=Q'\), so \(R'=6G-2\). On the smooth regular branch consider
\[
 H_p u=-Qu''-pRu',\qquad L^2(Q^{p-1}dx),\quad p=4,5,\ldots .
\]
Use eigenvalue indices starting at zero. The form is
\(\int Q^p |u'|^2\). Its form domain embeds compactly into the indicated
space. Indeed \(Q\) is comparable to \(d=x(1-x)\) by the simple zeros.
For \(d\), orthogonal polynomials diagonalize the form with eigenvalues
\(j(j+2p-1)\), by symmetry and the leading coefficient on each degree.
Polynomials are dense for the form norm on smooth functions by
uniform polynomial approximation of the derivative followed by
integration. Taking the form closure gives the assertion.
Adding a bounded smooth potential preserves compact resolvent. For
the analytic coefficients here the Frobenius exponents at either
axis are \(0,1-p\), with only the regular branch square integrable.
Eigenvalues are simple by uniqueness of that branch.

Differentiation intertwines \(H_p\) with \(H_{p+1}-pQ''\). Thus
\[
 \lambda_j(H_p)=\lambda_{j-1}(H_{p+1}-pQ''),\qquad j\ge1 .
\]
Indeed every regular eigenfunction on the right has a smooth primitive
\(u\) with \(H_pu-\lambda u\) constant. At zero eigenvalue integration
with weight \(Q^{p-1}\) makes this constant zero, forcing \(u\)
constant, impossible. Otherwise shift the primitive by a constant.
This proves the bijection after the constant mode is removed.

Iterating min–max comparison with the extrema of \(-pQ''\) now
bounds \(\lambda_j(H_4)\) between \(j(j+7)(1-3\max G)\) and
\(j(j+7)(1-3\min G)\). For \(\mathcal S=H_4+6-28G\) we obtain
\[
 \delta_j(m_j-\max G)<\lambda_j(\mathcal S)
                         <\delta_j(m_j-\min G).
\]
Strictness follows by comparing the potential on the span of the
first \(j+1\) eigenfunctions of the operator with the larger
potential in each comparison. The difference is strictly positive
almost everywhere by nonconstancy and analyticity, hence uniformly
positive as a form on its finite dimensional unit sphere.

The [regular mode](HIGH_ORDERS.md) \(W=G'''/G\) satisfies
\(\mathcal S W=0\) with \(n\) simple interior zeros, so has index
\(n\). Indeed truncating it to each nodal interval gives \(n+1\)
independent tests spanning a zero subspace of the form. Conversely
the form is nonnegative on smooth functions vanishing at its \(n\)
zeros, since there it equals
\(\int Q^4 W^2 |(u/W)'|^2\) by parts. This proves the crossing claim.

Under the first bound of (1) all other eigenvalues have magnitude
at least \(3\sqrt b/2\). For the two neighbors the lower bounds on
the respective signed gaps are
\[
  2(n+4)b-\sqrt b\,\delta_{n+1}/\delta_n,\qquad
  2(n+3)b-\sqrt b\,\delta_{n-1}/\delta_n
\]
with the second absent at zero. Use
\(10(n+3)^2-3\delta_n=n^2-3n+6>0\) and
\(\delta_{n+1}/\delta_n\le13/7\).

## 2. Changing the fixed-slope equations

Use \(F=Q(\log G)'\), \(H=Q(\log GP)'\), \(L=P/G\),
\(J=K/(GP^2)\), \(C=Q^2G''/G\), and
\(D_t u=Qu''+(3R+t)u'\). By equations (2)–(4) in the
[mode calculation](MODE_INDEX.md#1-the-exact-linear-problem), a
regular field fixing slopes and \(K\) gives smooth functions with
\[
 \begin{aligned}
 \beta'&=6Gy, &\alpha&=-\beta-Qy'-(3R-H)y, &\int Q^3Wy&=0,\\
 0&=D_{H-F}\alpha-(4-20G)\alpha-2z+J(\alpha+\beta),\\
 0&=D_F z-(10-20G-L)z+2L\alpha .
 \end{aligned}
\]
Set \(v=Qy'+3Ry+5\beta/3\), \(bw=z-\beta/3-Fy+v\). Then
\[
 \begin{aligned}
 v'&=-\mathcal S y,\\
 0&=D_{-F}v+2R'v+2bw+Cy',\\
 0&=D_Fw+(3R'+F')w+
         (-Fv'-2F'v+2Cy'+3C'y)/b .                         \tag{2}
 \end{aligned}
\]
For the substitution use \(F'=2G-2+L\), \(H'=4G-2+J\),
\(L'=L(H-2F)/Q\), \(J'=J(F-2H)/Q\) and
\(R(F+H)-F^2+FH-H^2=Q(6G+L+J-4)\).
The [symbolic check](verify_warp_crossing.py) verifies these identities.

## 3. Coercivity

Write \(\|\cdot\|\) for the norm with weight \(Q^2dx\),
\(\partial=\sqrt{Q/b}\,d/dx\), and
\[
 (D,E,V,S,Y,Z,T)=
 (\|\partial v\|,\|\partial w\|,\|v\|,\|w\|,
  \|\sqrt Q y\|,\|Qy'\|,\|Rw/\sqrt{bQ}\|).
\]
By (1), \(\sqrt b<3/5\), \(41/25<-R'/b<59/25\) and
\(G<1/3\). Orthogonality to the mode and the gap give
\(Y\le 2D/3\). Testing the first equation of (2) against \(Q^3 y\)
gives \(Z^2\le \sqrt b DY+(10/3)Y^2\), hence \(Z\le2D\).
Integrating \((Q^2Rw^2)'\) gives \(T^2\le(59/50)S^2+TE\),
so \(T\le 11S/10+E\).

Test the last two equations of (2) against \(-Q^2v/b,-Q^2w/b\)
and integrate by parts. The terms independent of \(F,C\) and their
derivatives give at least
\[
 M=D^2+E^2+82V^2/25+123S^2/25-2VS.
\]
The remaining terms have absolute sum after grouping bounded by \(N/5\)
where
\[
 \begin{aligned}
 N={}& b(VD+SE)+b(2SE+2TS)+SD+2EV+4TV\\
     &+bVZ+SZ+3EY+6TY .
 \end{aligned}
\]
Indeed the first pair comes from the two drifts.
Integrate the \(F'w^2\) term by parts for the next pair. In the
mixed terms \(w(Fv'+2F'v)\) this leaves
\(-F(wv'+2w'v+4Rwv/Q)\) under the weight \(Q^2\).
Likewise \(w(2Cy'+3C'y)\) becomes
\(-C(wy'+3w'y+6Rwy/Q)\). Apply Cauchy–Schwarz and
\(|F|\le b\sqrt{bQ}/5,\ |C|\le b^2Q/5\).
All endpoint terms vanish by regularity.

Upon replacing \(b,Y,Z,T\) in \(N\) by their upper bounds
\(9/25,2D/3,2D,11S/10+E\), the matrix of \(M-N/5\) in
\((D,E,V,S)\) has leading principal minors
\[
 1,\qquad 16/25,\qquad 103111/62500,\qquad 459376793/156250000 .
\]
It is positive definite. Thus \(v=w=y=0\), forcing also
\(\beta=\alpha=z=0\) and the original field to vanish.
