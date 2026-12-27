# Existence, correction and vanishing of the constraints

[Exact-rational checker](verify.py) · [Combined certificate](certificate.json) · [Controls](test_proof.py)

Let \(A=(\mu_A,\omega_A)\) and \(P=(\mu_B,\omega_B)\) denote the
coarse and refined dyadic polynomials, respectively. Here \(P\)
is the entire second table. Write \(t=65/64,\ R=5/4\),
\(r=2^{-277}\) and \(\mu_A=722873400/2^{32}\).

## 1. Equations and spaces

At scale \(\theta\in[128/129,1]\) use the sum over fields of
\[
 \|v\|_\theta=\sum_{m,n\ge0} c_mc_n(\theta t)^m(\theta R)^n
           (|\Re v_{mn}|+|\Im v_{mn}|),\qquad c_j=2-\delta_{j0}.
\]
Suppress the subscript at scale one. Zero time modes are real.
Fields 1 to 3 have even time indices, field 4 odd time indices,
and field 1 only odd radial indices. In the domain require
\(\Re v_{4,1,0}=0\) and include a parameter \(\lambda\) with
joint norm \(s=|\lambda|+\|v\|\). Keep the full field coordinate
in the range. The sharp system uses just the first two field types
and has no parameter or gauge. These are real Banach spaces by
the weighted \(\ell^1\) identification. Finite sequences are dense.

Write \(a,b,c,d,e,f,g\) for field one followed by the even and odd
radial sectors of the successive fields. The selected equation is
\[
 F(\mu,\omega)=(J_\mu+\mu G)\omega+B(\omega,\omega)=0 .
\]
The symmetric product \(B\) polarizes
\[
 \big((b-d)a-2be+2fg,\quad a^2/4-ac+2b^2-c^2,\quad
 f^2-g^2-b^2-a^2/4+ac,\quad 2(bf-cg)\big).
\]
For a sharp pair \(w=(z,h)\) the product \(B^\sharp(\omega,w)\)
has rows
\[
 (b-d)z-(a/2+e)h_e+(b+d)h_o,\qquad
 (a/2-c)z+(2b-c-a/2)h.
\]
See [the geometric identities](geometry/README.md) for their derivation
and the interpretation of these series. Signed convolution extends
by conjugate reflection in time and even extension in radial Laurent
degree. Its norm is bounded by the product of the norms by
submultiplicativity of the weights and complex 1-norm. Sector
projections split the norm additively. On pairs of unit sectors, sum
absolute output multipliers, then take the maximum over the first
sector. The resulting lists are \(1,3,1,1/2,1,1,1\) and \(1,2,3\),
as checked in [the residual calculation](residual/README.md) and
again by polarization. Both bilinear norms are at most 3.

Put \(T_h v_{mn}=v_{m,n+h}\), \(q=(R\theta)^{-1}\). For the odd
numerators used here, division by \(x\) is \(X=2T_1(I+T_2)^{-1}\)
by matching Chebyshev coefficients. Thus
\(G\omega=X(0,a+2c,-a,2g)\), \(G^\sharp w=X(0,z)\).
As \(\|T_h\|\le q^h\), we have
\[
 \|G\|\le K_1(\theta)=4q/(1-q^2),\qquad
 \|G^\sharp\|\le K_1(\theta)/2.
\]

## 2. Transport and loss of width

At fixed time mode \(m\), use stride \(h=2\) for the first field,
\(h=1\) otherwise. The transport \(J_\mu\) has diagonal
\(im/2+\mu(n+1)\) and higher coefficients \(2\mu k\) at \(k=n+h,n+2h,\ldots\).
This is \(\partial_\tau+\mu((1+x)\partial_x+1)\) with projection
onto odd radial degree in row one. Write \(J=J_{\mu_A}\),
\(\dot J=\partial_\mu J_\mu\). Subtracting the next row in a line gives
\[
 (I-T_h)J=D+ET_h,\qquad
 D_n=\mu_A(n+1)+im/2,\quad E_n=\mu_A(n+h-1)-im/2 .
\]
The inverse is \((I+D^{-1}ET_h)^{-1}D^{-1}(I-T_h)\).
The modulus of each \(E_n/D_n\) is at most one. In the Neumann
series, bound the modulus of each product before converting once
to the complex 1-norm by \(\sqrt2<3/2\). For the paired derivative
the rightmost difference cancels the suffix of \(\dot J\), leaving
\((n+1)+(n+h-1)T_h\). Both multipliers divided by \(D_n\) have
modulus at most \(1/\mu_A\). Consequently
\[
 \|J^{-1}\dot J\|\le K_2(\theta)=
 \frac{3(1+q)}{2\mu_A(1-q)}.
\]

A sharper bound for \(J^{-1}\) follows from cancellation in a single
column of radial degree \(N\). Its first two entries are
\(1/D_N\) and \(-2\mu_A N/(D_{N-h}D_N)\), the second only when
\(N\ge h\). The rest propagate by \(-E_n/D_n\).
Radial multiplicities can only decrease along this line. In units of
\(\sqrt2/\mu_A\), upper bounds for the two strides are
\[
 \frac{1+2\sum_{k=1}^N q^k}{N+1},\qquad
 \frac{1}{N+1}+\frac{2N}{N^2-1}\sum_{k=1}^{\lfloor N/2\rfloor}q^{2k}.
\]
Use just the diagonal if \(N<h\). The checker takes \(q=129/160\),
tests \(N\le8\) exactly and majorizes the tails by the infinite
geometric sums with the decreasing prefactors at \(N=9\).
Both expressions are at most \(1307/1000\), giving
\(\|J^{-1}\|\le j=11\) throughout this range of scales.

These inverse relations first hold on finite support. The bounded
paired operators extend by continuity to the endpoint. A derivative
on its own can introduce polynomial factors in \(m,n\). At every
strictly smaller admissible scale these are absorbed by exponential
decay. Approximating by finite sequences and using intermediate scales
therefore gives both transport identities coefficientwise. In particular
\(J^{-1}F=0\) is equivalent to the selected equations even if \(F\)
itself is only defined in smaller spaces. The same argument applies
to the differentiated constraints.

## 3. Two full operator bounds

Linearize at \(A\) and apply \(J^{-1}\). On the primary domain put
\[
 U(\lambda,v)=v+J^{-1}[
 \lambda(\dot J+G)\omega_A+\mu_A Gv+2B(\omega_A,v)] .
\]
On the sharp space put
\[
 U^\sharp w=w+J^{-1}[\mu_A G^\sharp w+B^\sharp(\omega_A,w)] .
\]
Here \(J\) uses the appropriate rows. Use either operator below.
Define \(V\) by the new finite candidate on the low range, and the
identity elsewhere. On normalized range coordinates let \(H\) be
the component weights in the following table.

| System | \(H\) | [Low column defect](inverse/README.md) | [High column defect](exterior/README.md) | Inverse norm |
|---|---|---:|---:|---:|
| Primary | 20, 60, 6, 25 | < .457806 | < .924048 | < 348.936 |
| Sharp | 1, 1 | < .513380 | < .794832 | < 13.055 |

Both defect calculations retain **all** output coordinates. The
operator norm of \(H(I-UV)H^{-1}\) is the supremum of real column
sums, so the larger of the two bounds suffices. This proves \(UV\)
invertible by the Neumann series. Thus \(V\) is injective. Its only
nonidentity block is finite and square, so \(V\) is bijective with
bounded inverse, and \(U\) is invertible. This last step also proves
injectivity for the sharp equations.

One can improve the inverse estimate by keeping each candidate column
norm paired with its own defect. Write \(d_i\) for its normalized
defect bound, \(v_i=\|Ve_i\|/H_i\) and \(Y=\|U^{-1}H^{-1}\|\).
Expanding \(U^{-1}=V+U^{-1}(I-UV)\) gives
\[
 \|U^{-1}e_i\|/H_i\le v_i+d_iY .
\]
If \(M=\sup_i v_i/(1-d_i)\), the right side is at most
\(M+d_i(Y-M)\). For \(Y>M\), taking suprema contradicts
\(\sup_i d_i<1\). Thus \(Y\le M\). The checker uses the low column
records and \(1/[\min H(1-d_{\rm high})]\) for the entire complement,
then multiplies by \(\max H\) to bound the ordinary inverse norm.
The domain scalar was already normalized with weight one. The
component factors play no role in measuring the final correction.

## 4. Joint ball

Write \(\Delta=\omega_B-\omega_A,\ b=|\mu_B-\mu_A|,\ z=\|\Delta\|\)
and \(\varepsilon=\|F(P)\|\). The [polynomial proof](residual/README.md)
gives \(b\le43\,2^{-40}, z<94\,2^{-32}, \varepsilon<15312135\,2^{-320}\).
The inequalities below use the more precise outward bounds in that
record. Put \(D_*=\dot J+G\).
After subtracting the linearization at \(A\), the remainder of
\(F(P+(\lambda,v))\) is exactly
\[
 F(P)+\lambda D_*\Delta+(\mu_B-\mu_A)D_*v+2B(\Delta,v)
       +\lambda D_*v+B(v,v).
\]
The fixed point map applies \(-U^{-1}J^{-1}\) to this expression.
Let \(L\) be the primary inverse bound, \(C=K_2(1)+jK_1(1)\), and
\[
 a_0=Lj\varepsilon/r,\qquad
 \ell=L\max(Cz,bC+6jz),\qquad k=L\max(C,6j).
\]
The symmetric bilinear form associated to the quadratic part has
norm at most \(k/2\), by estimating the two cross terms and the
field product in the joint norm. The map is bounded by
\(a_0r+\ell s+ks^2/2\), with Lipschitz bound \(\ell+kr\)
on the closed ball \(s\le r\). The exact-rational checks give
\[
 a_0+\ell+kr/2<0.008029,\qquad \ell+kr<0.001347,\qquad
 \mu_A-b-r>0 .
\]
Banach's theorem gives a unique gauged solution in that ball.
At its fixed point use \(s^2\le rs\) again to obtain
\[
 \frac{|\lambda|+\|v\|}{r}\le
 \frac{a_0}{1-\ell-kr/2}<0.006691<1/128 .
\]
This proves the strict **joint** bound \(2^{-284}\) at the original
weights. It implies the \(2^{-277}\) allowance used for reconstruction.

## 5. Sharp injectivity where it is used

The residual pair in [the geometric calculation](geometry/README.md)
contains derivatives. To justify its annihilation, set \(u=128/129\)
and \(\theta=1-2^{-36}\). Use the same physical sharp candidate
at any scale. If \(V_0\) bounds its norm at scale one, the bound at
scale \(s\le1\) is \(V_0s^{-102}\). Indeed the low input degrees sum
to at most \(25+77\) and the high action is the identity. Take the
larger of one and the raw candidate norm from the finite record.

Let \(\eta\) bound \(I-U^\sharp V\) at scale one. At scale \(u\)
the triangle inequality gives the direct bound
\[
 C_0=1+V_0 u^{-102}
 \big[1+j(\mu_A K_1(u)/2+3\|\omega_A\|)\big].
\]
For each absolute matrix entry in normalized coordinates the scale
dependence is a fixed nonnegative number times \(s^d\), with integer
\(d\) the output minus input total degree. Since \(d(d-1)\ge0\),
convexity bounds this by its chord. Sum over any finite subset
of outputs and take the increasing limit, then the supremum over
columns. Thus at \(\theta\) the coarse defect is bounded by
\(\eta+(1-\theta)C_0/(1-u)<0.794859\).

At the solution replace \(U^\sharp\) by
\(J^{-1}(J_\mu+\mu G^\sharp+B^\sharp(\omega,\cdot))\).
The change in the defect is at most
\[
 V_0\theta^{-102}
 \big[(b+r)(K_2(\theta)+jK_1(\theta)/2)+3j(z+r)\big] .
\]
The resulting defect is strictly below **0.794868**.
Section 3 now gives injectivity at this strictly reduced width.
The homogeneous identities of the geometric proof put both remaining
residuals in the kernel there, so both vanish. Reconstructing the
metric and scalar field then needs only the original joint ball and
the identities proved in [geometry](geometry/README.md).
