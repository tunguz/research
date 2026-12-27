# A real-variable proof of the six uniform twisted gains

[Inputs and scales](basis.py) · [Block reduction](reduce_blocks.py) ·
[Coefficient proof](polynomials.py) · [Scalar positivity](circle.py) ·
[Gain intervals](gains.json)

We use the signed return and fixed optical duration in the
[manuscript](../../paper/four_stage_review/spectrum.tex).
The proof below computes a scalar upper bound for each channel.
It locates the maximum of that **comparison bound**. Where the actual
operator norm is largest is a different question.

## 1. Normalization and block data

Put \(L=2\pi\), \(r=9/10\), and let \(\lambda=9/200\) in the twisted
problem and \(143/200\) in the forward problem. In the RT normalization
the true scale \(\nu\) lies within \(2^{-277}\) of the first dyadic
in the refined table. The clock is \(\nu-\omega_2(t,+1)\).
Even temporal indices in field two imply that integration over \(L\)
leaves only the mean. Let \(a_0\) be the sum of the real radial
coefficients on time row zero, counting each strictly positive
radial degree twice, with the dyadic factor \(2^{-650}\). The
weighted correction theorem gives
\[
 T\in L(\nu-a_0+[-2^{-277},2^{-277}]),\qquad
 q_\lambda=\exp(T+(\lambda-2\nu)L).
\]
This counts the two errors separately. Use the enclosed true values
throughout, including in the twist. Let \(\Phi\) be the finite
evolution with damping \(\lambda\), on the 81 anchored coordinates.

We use the [new two-sided block enclosures](../spectral-reconstruction/gram/README.md)
at the true cut. Each of the 256 blocks contains eight panels.
Our decoder checks the stream digest, byte lengths, endpoint order,
symmetry compatibility and causal cost conventions. For a block
\([a_i,b_i]\) let \(F_i=\Phi(b_i,a_i)\), obtained from the unweighted
transition by multiplication by \(\exp(-\lambda L/256)\).
The three output bands are \(0,\ldots,48\), \(49,\ldots,64\) and
\(65,\ldots,80\). The two inputs are the identity and
\(e=(0,1,\sqrt3,\ldots,\sqrt{159})^t\).

For one band and one input, write \(O_i,C_i\) for the true **undamped**
observation and control Grams. The first integrates the squared
observed response from \(a_i\). The second is the input-to-\(b_i\)
map times its adjoint. The damped forms are dominated by these
matrices because their integrands acquire scalar factors of modulus
at most one. The same argument on each local causal triangle shows
that the undamped upper squared Hilbert–Schmidt costs \(h_i\) remain
valid. Existence of simultaneous positive Grams follows from the
upstream enclosure of the true integrals. No independent choice of
interval entries is asserted to be positive.

## 2. Rectangles and control covariances

Set \(F=\Phi(L,0)\), \(A_i=\Phi(a_i,0)\), \(S_i=\Phi(L,a_i)\),
\(B_j=\Phi(L,b_j)\). Hence \(S_i A_i=F\).
Enforcing the twisted endpoint \(p(L)=-zp(0)/q_\lambda\) on the
solution with zero initial data requires subtracting the homogeneous
solution with initial value \(V\) applied to the causal endpoint, where
\[
 V=q_\lambda(zI+q_\lambda F)^{-1}.
\]
The inverse is proved to exist in Section 4 below. In the causal case
use \(V=0\). Separate the direct local triangle on every block. Their
direct sum has norm at most \(\sqrt{\max_i h_i}\). The **remaining**
kernel includes the return correction even when \(i=j\).
Its middle matrix from control block \(j\) to observation block \(i\) is
\[
 D_{ij}=D^0_{ij}-A_i V B_j,\qquad
 D^0_{ij}=\begin{cases}\Phi(a_i,b_j)&j<i,\\0&j\ge i.\end{cases}
\]
The squared Hilbert–Schmidt norms add across these disjoint rectangles.
For each one use \(\operatorname{tr}(O_i D_{ij} C_j D_{ij}^*)\).
Increasing a positive Gram increases that expression because the
increment is the trace of a product of two positive matrices.
Perform both replacements on the **whole** rectangle before expanding.
This is essential to the mixed sign.

Accumulate the covariance at each left cut from earlier inputs only,
\[
 P_i=\sum_{j<i}D^0_{ij}C_j(D^0_{ij})^*.
\]
For consecutive ranges, a transition and a propagated control
covariance compose by
\[
 (U,C),(W,G)\ \longmapsto\ (WU,G+WCW^*).
\]
This is just the covariance sum split at the join. A binary tree
stores this pair for each range and both controls. A traversal
propagates the earlier accumulated pair to the left child unchanged
and to the right child after composing with the full left child.
Independently propagate the later transition toward earlier cuts
to obtain \(S_i\). Start with the identity and zero covariance.
At all cuts verify overlap of \(S_i A_i\) with the full transition.
The two weighted products also give overlapping \(q_\lambda F\),
as required by scalar cancellation.

The propagation identity \(B_j=S_i D^0_{ij}\) for \(j<i\) eliminates
the second index from the difficult mixed term. Compute
\[
 O=\sum_i A_i^*O_i A_i,\quad C=\sum_j B_j C_j B_j^*,\quad
 H=\sum_i\operatorname{tr}(O_i P_i),\quad
 X=\sum_i S_iP_i O_i A_i .
\]
The full \(C\) is the tree-root covariance. Cyclically moving factors
inside the trace gives the exact upper radicand and resulting gain
\[
 R=H-2\Re\operatorname{tr}(XV)+\operatorname{tr}(OVCV^*),\qquad
 G=\sqrt R+\sqrt{\max_i h_i}.
\]
For nonnegative \(R\) this is the triangle inequality for the two
operators above. Nonnegativity itself follows from the original
rectangle sum. An [independent check](control/README.md) eliminates
the twisted initial value at each individual cut instead. It checks
the determinant, signed squares and all causal sums without forming
\(X\).

The [reduction record](reduction.json) gives \(H\) as integer endpoint
pairs in units \(2^{-152}\) and the direct squared costs in units
\(2^{-192}\). The maximum direct cost is on block 184 in each channel.
The recorded maximum entry radii of the two \(F\)'s are bounded by
\(3.151\cdot10^{-41}\) and \(4.681\cdot10^{-43}\), respectively,
before export. Export rounds endpoints outward again. Every subsequent
polynomial operation uses the enlarged intervals.

## 3. Forward norms with integer eigenvalue tests

The defining [integer vector](../trial-independent/anchor.json) is \(v\).
Use \(M=I\) or \(M=I-vv^t/(v^tv)\), retaining the exact integer ratio
inside an enclosure. Bound the square roots of the largest eigenvalues
of the nine real symmetric matrices
\[
 O_i^{\rm full}\quad(i=1,2,3),\qquad
 (MF)(MF)^*,\quad MC_I M^*,\quad MC_e M^*
 \qquad\text{for each }M .
\]
Here \(O_i^{\rm full}\) refers to the full-period sum for band \(i\).
These norms bound the homogeneous observation and projected endpoint
maps by the operator/adjoint identities.

For any such matrix \(A\), intersect the entry intervals at \(ij\)
and \(ji\) after outward rounding in units \(2^{-112}\). Take the
integer midpoint rounded down and the larger distance to an endpoint.
Write \(U\) and \(E\) for these symmetric integer midpoints and
nonnegative radii. Then
\[
 2^{112}A\preceq T_0=U+\operatorname{diag}(E\mathbf 1).
\]
Indeed \(2|x_ix_j|\le |x_i|^2+|x_j|^2\) proves the quadratic inequality.
Compute \(P_0(x)=\det(xI-T_0)\) exactly in integers. Start one unit
above the maximum absolute row sum. For \(t\) greater than every root,
\(P_0'(t)/P_0(t)=\sum_j(t-\lambda_j)^{-1}\) implies that a downward
step strictly smaller than \(P_0(t)/P_0'(t)\) stays above the spectrum.
The step is \(\lfloor(P_0(t)-1)/P_0'(t)\rfloor\).
Independently require every coefficient of \(P_0(t+x)\) to be strictly
positive, which excludes any root at or above \(t\). Thus the norm is
bounded by \(\sqrt{t/2^{112}}\). The nine witnesses appear in
the reduction record, in the displayed order. No floating-point
eigensolver is used.

## 4. A coefficient proof of nonvanishing and the inverse

Let \(u=z/r,\ k=q_\lambda/r,\ M=kF\) at the inner damping.
The polynomial is \(p(u)=\det(uI+M)\), and \(pV=k\operatorname{adj}(uI+M)\).
The following construction avoids numerical interpolation of determinants
or inverses. Write \(M_0\) for an entrywise dyadic center on the
\(2^{-160}\) lattice. The program bounds \(\|M-M_0\|_F\le\delta\)
directly by the enclosing matrix difference. For the center compute
\[
 p_0(u)=2^{-160n}\det(2^{160}uI+2^{160}M_0),\qquad n=81
\]
by the integer characteristic polynomial of \(-2^{160}M_0\).
Writing \(p_0=\sum c_j u^j\), the coefficients of
\(\mathcal J=\operatorname{adj}(uI+M_0)=\sum J_j u^j\) satisfy
\[
 J_{n-1}=I,\quad J_{j-1}=c_jI-M_0J_j\quad(j=n-1,\ldots,1).
\]
This follows by comparing degrees in \((uI+M_0)\mathcal J(u)=p_0(u)I\).
The program
also checks the constant identity and the coefficient trace identities
from \((\det B)'=\operatorname{tr}(\operatorname{adj}B)\) when \(B'=I\).
Use 1,132-bit ball arithmetic in the descending recurrence to control
the cancellation, then enclose the coefficients at 208 bits.

Compute the real cosine expansion of \(|p_0|^2=\sum d_j T_j(x)\),
\(x=\Re u\), by autocorrelation. Since
\(0\le1-T_j(x)\le j^2(1-x)\) on \([-1,1]\), the checked inequality
\[
 -d_1-\sum_{j\ge2}j^2\max(0,d_j)>0
\]
puts the minimum at \(x=1\). Let \(d>0\) be the squared lower bound
there, and \(R_0=\sum\|J_j\|_F\). Uniformly on the circle,
\[
 E=(uI+M_0)^{-1}(M-M_0),\qquad \|E\|\le e=R_0\delta/\sqrt d<1.
\]
Thus \(uI+M=(uI+M_0)(I+E)\) is invertible. Expanding the product
over eigenvalues of \(E\) bounds
\[
 |\det(I+E)-1|\le(1+e)^n-1\le m=ne(1+e)^{n-1}.
\]
It follows that
\[
 |p-p_0|\le m\sum|c_j|,\qquad
 \|\operatorname{adj}(uI+M)-\mathcal J(u)\|\le R_0(m+e)/(1-e).
\]
The latter follows by subtracting identity from
\(\det(I+E)(I+E)^{-1}\) before multiplying the central adjugate.
Cauchy's coefficient formula on the unit circle transfers each
uniform bound to **every coefficient**, entrywise for matrices.
The leading coefficient of \(p\) remains exactly one. This step
avoids feeding the scale and propagated interval widths through the
cancelling recurrence. The [coefficient file](polys.json) records
\(\delta<7.366\cdot10^{-41}, R_0<20277, e<4.142\cdot10^{-38}\).
The coefficient allowances for \(p\) and the adjugate are below
\(3.124\cdot10^{-33}\) and \(6.887\cdot10^{-32}\).

## 5. Proving the maxima on the entire circle

Write \(p=\sum p_j u^j\), \(pV=\sum W_j u^j\) with real coefficient
matrices \(W_j\). Set \(D=|p|^2\) and \(Y=DR\). Products with
conjugates on \(|u|=1\) give the following polynomials in \(x=\Re u\),
where the constant Chebyshev coefficient has its full weight:
\[
 \begin{aligned}
 D(x)&=\sum_{ij}p_ip_j T_{|i-j|}(x),\\
 Y(x)&=H D(x)-2\sum_{ij}p_i\operatorname{tr}(XW_j)T_{|i-j|}(x)\\
 &\hspace{18mm}+\sum_{ij}\operatorname{tr}(OW_i C W_j^t)T_{|i-j|}(x).
 \end{aligned}
\]
The last coefficients are dot products of flattened \(OW_iC\)
and \(W_j\). Real parts suffice by symmetry. The degree is at most 81.
The program exports these coefficients with separate outward endpoints
in units \(2^{-128}\).

The decisive observation is that both the determinant minimum and the
six ratio maxima can be proved at the right endpoint. For \(x<1\) set
\(g_j(x)=(1-T_j(x))/(1-x)\). The polynomials extend to \(x=1\)
and lie in \([0,j^2]\) by the sine quotient formula. Then
\[
 \begin{aligned}
 \frac{D(x)-D(1)}{1-x}&=\sum_{j=1}^{81}(-D_j)g_j(x),\\
 \frac{Y(1)D(x)-D(1)Y(x)}{1-x}
 &=\sum_{j=1}^{81}(D(1)Y_j-Y(1)D_j)g_j(x).
 \end{aligned}
\]
This enforces the cancellation at \(x=1\) algebraically.
For a coefficient interval \(a_j\), the tail \(j>20\) of either sum
is bounded below by \(\sum j^2\min(0,\inf a_j)\).
Set \(t=(1-x)/2\). The first twenty quotients have degree at most 19
and obey \(g_0=0,\ g_1=1,\ g_{j+1}=2+2(1-2t)g_j-g_{j-1}\).
Convert to Bernstein ordinates using
\[
 t^l=\sum_{i=l}^{19}
 \frac{\binom il}{\binom{19}l}\binom{19}i t^i(1-t)^{19-i}.
\]
Take the lower product with each coefficient interval after conversion,
then add the tail lower bound to every ordinate. All computations are
exact integers after clearing denominators. Each Bernstein basis
function is nonnegative and they sum to one. For every one of these
seven inequalities **all twenty ordinates are positive on the full
interval**, without subdivision. For the six ratios the smallest
certified quotient across channels exceeds 0.003. The
[positivity certificate](circle.json) contains every integer ordinate
and scale.

Consequently \(D(x)\ge D(1)>1300.434826963502\), and each
\(Y(x)/D(x)\le Y(1)/D(1)\). Evaluate the latter upper endpoint with
the individual dyadic boxes and add the direct cost only after taking
the square root. The two square roots are rounded up separately by
integer arithmetic at 152 binary places.

## 6. Verification of the paper's alternative interpolation charge

For \(f=D,Y\), the second derivative in angle has absolute value at
most \(\sum j^2|f_j|\). The linear interpolation error on each of
8,192 equal arcs is at most
\(d_f=\pi^2\sum j^2|f_j|/(2\cdot8192^2)\).
The program uses an upper bound on \(\pi\) from Machin's identity
with alternating series for \(\arctan(1/5),\arctan(1/239)\).
The deflated \(D(1)-d_D\) exceeds 1300.3886039123917.
For \(R_*=Y(1)/D(1)\) the function
\((R_*D+d_Y)/(D-d_D)\) is decreasing for \(D>d_D\), since
\(R_*,d_D,d_Y\ge0\). Thus the same endpoint controls the inflated
ratios on every grid point as well. Their gains, with direct terms,
satisfy all earlier unrounded ceilings. This confirms the paper's
allowance independently of its Fourier sampling implementation.
The primary proof in Section 5 needs no interpolation charge.
