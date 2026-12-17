# A single cubic Jacobi integral at finite supporting points

Work with ordered axes, \(\Lambda=-1,\ c=1\), inward slopes \(1,\kappa\),
\(K>0\), and independent left data
\[
 y=(\log g,\log p,\log D),\qquad D=K/(2gp),\qquad
 U=U_L=2y_1+y_2,\quad T_K=\log K.
\]
The statements below have **no order parameter**. They are necessary
conditions and exclusion tests for detachment. The required global
sign exclusion is open.

**Result.** For **every** real \(a,b\) with \(a+2b>0\), a detached
component contains a support for \(a T_K+b U\). At such a support
the single opposite Jacobi field \(z\) defined below gives masses
\(m_i=\int C_i z_i\,dt\), a normal \(N\), and a scalar \(J_3\) with
\[
 \begin{split}
 N&=(m_2-m_3,m_3-m_4,m_4)
      =\lambda(a+2b,a+b,a),\\
 J_3&=\int_{\mathbb R}\sum_{i=1}^4 C_i z_i^3\,dt,\qquad
                 \boxed{N_1 J_3\ge 0}.                          \tag{1}
 \end{split}
\]
One can also require \(b(U_L-U_R)\ge0\) on taking the union with the
reflected component. The inequality is useful at regular points.
If \(N=0\), the full matrix (5) below must be semidefinite, allowing
zero. Either version uses only first variations. For instance,
choosing \(a=0,b=1\) requires \(m_4=0,\ m_2=3m_3\) and
\(m_3 J_3\ge0\) at a support with \(U_L\ge U_R\).
The particular choice \(a=1,b=0\) recovers an angular support. Known
attached angular maxima are a reason to retain the freedom in \(a,b\).

## 1. A finite scattering identity with an exact remainder

Use the [symmetric log equations](../../../SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities)
in time \(dx/dt=Q\), with the left volume endpoint zero and
\(x e^{-t}\to1\) there. Put
\[
 C=(-4Q,6QG,QP/G,QK/(GP^2)),\qquad X_i=\log |C_i|,
 \quad X''=M C,\qquad
 M=\begin{pmatrix}
 1/2&1&0&0\\1&4/3&1&0\\0&1&-2&1\\0&0&1&-2
 \end{pmatrix}.
\]
Primes here denote time derivatives. The incoming asymptote is
\(X=t\mathbf1+c(y)+o(1)\) with
\[
 c(y)=(\log4,\log6+y_1,y_2-y_1,\log2+y_3-y_2),
 \qquad L v=(0,v_1,v_2-v_1,v_3-v_2)=dc(v).
\]
Let \(d=(0,0,1,-1)\) and \(H=Md=(0,1,-3,3)\).
Define the residual
\[
             F(y)=d^\top X'(+\infty)=2\sqrt3\,\kappa\sin\tau_R .    \tag{2}
\]
Indeed the last two components of \(X\) have difference
\(3\log P-\log K\). The [cap exponents](../../../ADS_SPHERE.md#2-singular-cap-coordinates)
give \(P\) exponent \(-2\sin\tau_R/\sqrt3\) at the outgoing cap
and \(d\log(\ell-x)/dt\to-\kappa\).
Locally at a regular non-affine match \(F=0\) is exactly matching,
with the normalization of the [opposite-end derivative](variation.md#all-three-derivatives-from-one-opposite-end-field).
The affine solutions also have \(F=0\), and must be treated separately.

Write \(A=\operatorname{diag}(C)\). Solve one backward equation
\[
 w''=A M w,\qquad w(+\infty)=d,\quad w'(+\infty)=0.
\]
Then \(z=Mw\) is the ordinary log Jacobi field \(z''=M A z\)
with right data \(H,0\). The right intercept of \(\log Q\) stays
fixed by a time translation. The remaining data are precisely
the right variation of \((\log g_R,\log p_R,\log D_R)\) along
\(u=(1,-2,1)\), since \(Lu=H\). This variation preserves the
right slope, \(U_R\) and \(K\). Put
\[
             d\mu_i=C_i z_i\,dt=w_i''\,dt,\quad
             m_i=\int d\mu_i=-w_i'(-\infty).
\]
All integrals below converge absolutely. Near a regular match the
incoming and outgoing velocities of every \(X_i\) are bounded
away from zero with the respective signs. This persists on small
changes of input. For example start sufficiently far in the outgoing
tail with all velocities \(<-2\delta\) and
\(\|M\|\|C\|<\delta^2\) in the max norm. Until a velocity reaches
\(-\delta\), the integrated acceleration is \(<\delta\), so the
bound continues to infinity. Thus \(C\) decays exponentially.
The Volterra equation from the right for \(w\) is contractive on a
sufficiently late tail since \(\int_t^\infty(s-t)\|A(s)M\|ds\to0\).
In the other direction, dividing the twice-integrated Jacobi
equation by \(1+|t|\) and applying Gronwall with weight
\((1+|t|)\|A(t)\|\) gives at most linear growth. The same estimates
apply to first variations from the left, and to second variations
since their forcing decays exponentially times a quadratic polynomial.
These uniform estimates justify differentiation of the terminal
velocity and give affine asymptotes with exponentially small errors
(after decreasing the decay rate) for the fields and their derivatives.

For \(Y''=M A(Y+R)\) with zero incoming asymptote, differentiate
\(w^\top Y'-w'^\top Y\) to obtain
\[
                     d^\top Y'(+\infty)=\int R\cdot d\mu.          \tag{3}
\]
This uses symmetry without inverting the singular matrix \(M\).
First, translation \(Y=X'-\mathbf1\), \(R=\mathbf1\) gives
\(\sum_i m_i=0\). For another recollapsing shot \(\widetilde X\)
with exponentially decaying densities at both ends, set
\(\Delta X=\widetilde X-X\), \(\Delta y=\widetilde y-y\).
With \(\psi(s)=e^s-1-s\), componentwise,
\(Y=\Delta X-L\Delta y\), \(R=L\Delta y+\psi(\Delta X)\)
satisfy (3). Hence
\[
 \boxed{ F(\widetilde y)-F(y)
   =N\cdot\Delta y + \int \psi(\Delta X)\cdot d\mu,\qquad
             N=L^\top m.}                                       \tag{4}
\]
Any constant translation of \(\widetilde X\) is allowed by adding
the same multiple of \(\mathbf1\) to the incoming difference.
The exponential term is integrable since \(C_i e^{\Delta X_i}
=\widetilde C_i\). At a smooth support of a linear objective with
positive first coefficient this yields a *finite* test against
every other member of the same component,
\(N_1\int\psi(\Delta X)\cdot d\mu\ge0\).
The weights are signed even though \(\psi\ge0\).

Let \(\xi_v=\partial_v X\) have incoming data \(Lv,0\).
Applying (3) to \(\xi_v-Lv\) and then to the second variation,
using that \(c\) is affine, gives the entire gradient and Hessian
\[
 \boxed{ \nabla F=N,\qquad B(v,q):=D^2F(v,q)
             =\int\sum_i \xi_{v,i}\xi_{q,i}\,d\mu_i .}           \tag{5}
\]
In particular this works even when one or both of the varied shots
have nonzero infinitesimal outgoing angles.

## 2. Reduction to a single cubic

Suppose \(N\cdot u=0\) at a regular match, allowing \(N=0\).
Then \(N=(A_0+2B_0,A_0+B_0,A_0)\) with \(A_0=N_3,\ B_0=N_2-N_3\).
The mass sum and (5) give \(Mm=B_0\mathbf1\).
Thus \(z'(-\infty)=-B_0\mathbf1\) and the left angle is stationary.
There are two explicit Jacobi fields
\[
        V=X',\qquad R=2\mathbf1+t X',
\]
from time translation and scaling \(X(t)\mapsto X(s t)+2\log s\).
We claim
\[
          z=\alpha\xi_u+\beta V-B_0 R,\qquad \alpha\ne0.          \tag{6}
\]
To see this, write \(w=w_0-tm+o(1)\) at the left.
The constant Wronskian \(w^\top R'-w'^\top R\) is zero on the
right, and equals \(\mathbf1^\top w_0\) on the left by the mass
sum. Thus \(\mathbf1^\top w_0=0\). Both
\(l=(-6,3,2,1)\) and \(r=(-4,3,1,0)\) annihilate \(M w_0\)
because \(Ml=0,\ Mr=\mathbf1\). Their common kernel is spanned
by \(\mathbf1,H\). The incoming slope of \(z+B_0R\) is zero
and its intercept lies in this kernel, proving (6) by uniqueness.
If \(\alpha=0\), boundedness at the right forces \(B_0=0\),
and \(H\) would be parallel to \(\mathbf1\), impossible.

Let \(\mathcal B(Y,Z)=\int\sum_i Y_i Z_i\,d\mu_i\).
For any homogeneous Jacobi field \(Y\), differentiating its
equation gives \((Y')''=MA(Y'+V\odot Y)\), where \(\odot\)
is componentwise multiplication. Its incoming constant
\(Y'(-\infty)\) can be subtracted in (3), giving
\(\mathcal B(V,Y)=-m\cdot Y'(-\infty)\).
Likewise \((tY')''=MA(tY'+R\odot Y)\). Subtract the incoming
linear term \(tY'(-\infty)\) in (3). In particular
\[
 \mathcal B(R,\xi_u)=N\cdot u=0,\qquad \mathcal B(R,R)=0 .
\]
For the last equality, \(Y=R\) has incoming velocity \(\mathbf1\),
outgoing velocity \(-\kappa\mathbf1\), and
\(\int t\,\mathbf1\cdot d\mu=\mathbf1^\top(w_0-d)=0\).
Also \(\mathcal B(V,V)=\mathcal B(V,R)=\mathcal B(V,\xi_u)=0\).
Consequently (6) yields the exact identity
\[
          J_3=\mathcal B(z,z)=\alpha^2 B(u,u).                   \tag{7}
\]
This cubic is independent of any normalization of \(\xi_u\)
once \(H\) in the right field is fixed.

## 3. Supporting points and the independent endpoint test

For \(f=a T_K+b U\), with \(a+2b>0\), the
[compactness argument for supporting planes](support.md#a-supporting-plane-in-the-initial-jets)
ensures a maximum on a detached component. Both \(p,D\) stay
bounded above and away from zero at the small-\(K\) end of that
component, where \(g\to0\). The maximum on the union with the
reflection also gives the claimed comparison of the endpoint
values. At a smooth maximum \(N=\lambda\,df\ne0\). For any
\(v\in\ker df\), differentiate \(F=0\) twice along a curve in
the surface with velocity \(v\). The maximum implies
\(B(v,v)/\lambda\ge0\). Here \(df(u)=0\), so (7) proves (1).
One may use the stronger full restriction
\(\operatorname{sign}(\lambda) B|_{\ker df}\succeq0\).
If \(N=0\), an indefinite \(B\) cannot support any objective
with nonzero differential. Its regular null directions span
the ambient space, and dividing the matching equation by the
squared radius continues any such direction to a curve of zeros
by the implicit function theorem. One can choose a direction
increasing the objective. This proves the singular case too.

A different application of (5) is a second-order strengthening
of the [selected endpoint test](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity).
Fix any \(\beta>0\) and maximize
\[
 f=\beta\log g+\log |S|,\qquad S=2(1-g)(p-g)-D
\]
on a detached component and its reflection. In addition to the
known first-derivative requirements at a smooth maximum,
\(N=\lambda df,\ \lambda=-S m_4/D\ne0\), one has
\[
 \operatorname{sign}(\lambda)
      [B-\lambda D^2 f]|_{\ker df}\succeq0.                      \tag{8}
\]
In particular let \(w_*=2(1-g)\) and
\(v=(0,1/p,w_*/D)\), the increment per unit change of \(p\)
with \(g,S\) held fixed. Then
\[
 \boxed{N\cdot v=0,\quad
 -S m_4\left[\int\sum_i \xi_{v,i}^2\,d\mu_i
               +\frac{m_4}{D}
                      \left(\frac{w_*}{p}-\frac{w_*^2}{D}\right)
        \right]\ge0.}                                            \tag{9}
\]
Indeed \(D^2f(v,v)=(w_*/p-w_*^2/D)/S\).
The scalar in brackets is the second return derivative in the
raw \(p\) parameter at fixed \(g,S\) when the first vanishes.
Both tests in (9) are independent of \(\beta\). At \(N=0\) the
same full semidefiniteness test for \(B\) applies. Thus a possible
zero of the selected first derivative need only be excluded when
the curvature also has the indicated sign and (8) holds.

### A scalar sign for the two-axis contrast

One can combine (7) with the
[two-axis obstruction](structural_degree.md#a-positive-affine-weight).
Use that note's symbols \(a,b\) for the inward slopes on \([0,1]\)
and take \(0<\lambda\le1\) constant in its objective. The jets
\(y\) and \(K\) are unaffected by this rescaling. At a **smooth**
support there put \(L=U_L,\ R=U_R,\ t=\log K\), using subscripts
\(t\) for derivatives at fixed \(x=b/(a+b)\). The normal satisfies
\[
 N\cdot u=0,\quad B_0=N_2-N_3\ne0,\qquad
 N_3=-L_t B_0,\qquad L_t=\tfrac23\left(1+
                  \frac{1-\lambda b}{a+b}\right)>\tfrac23 .
\]
Indeed \(L_x=0\) at this support and
\(N=B_0\,dL+N_3\,dt\) annihilates the tangent plane.
Take a curve on the matching surface with \(t\) fixed and
velocity \(u\). A dot now denotes differentiation on this curve.
The cap identity gives \(\dot R=-(a/b)\dot L\), so at the support
\(\ddot L-\ddot R=(1+a/b)\ddot L\le0\). Twice differentiating
the zero residual gives \(B(u,u)+B_0\ddot L=0\). Thus
\[
           \boxed{B_0 J_3\ge0,\qquad N_3 J_3\le0.}                 \tag{10}
\]
This sign on \(N_3 J_3\) is opposite to the one for angular
maxima. It only uses the opposite field \(z\). The full matrix
condition in the two-axis note remains stronger.

## 4. An all-order calibration and numerical tests

On a homogeneous resonance write
\[
 G=m,\quad p=2m(1-m),\quad K=8m^3(1-m)^2(1-2m),\quad
 b_*=1-3m,\quad a_*=6-8m,\quad
 a_*/b_*=j(j+1),\quad j=n+3 .
\]
Here \(x=e^t/(1+b_*e^t), Q=x(1-b_*x)\), and
\(c_*=C/Q=(-4,6m,2-2m,2-4m)\).
Let \(v=dy/dm\) along this family and
\(P_i=P_i(1-2b_* x)\) denote Legendre polynomials evaluated at
the indicated argument. Put \(\rho=6m/(a_*-2b_*)\),
\(\widehat H=H-\rho\mathbf1\). The two eigenvectors
\(\widehat H,\mathbf1\) of \(M\operatorname{diag}(c_*)\) have
eigenvalues \(-a_*,-2b_*\). Thus the Legendre equation gives
\[
 \xi_u=\widehat H P_j+\rho\mathbf1 P_1,\quad
 z=(-1)^j\widehat H P_j-\rho\mathbf1 P_1,\quad
 \xi_{v,i}=6x+\partial_m\log |c_{*,i}|.
\]
In particular \(m_i=0\) by orthogonality, so \(N=0\). Since
\(\sum_i c_{*,i}=\sum_i c_{*,i}H_i=0\) identically in \(m\),
the common shifts disappear from the mixed Hessian entry,
\[
 \begin{split}
 B(u,v)&=(-1)^j\int_0^{1/b_*}
           P_j^2\left[36 a_* x-48\right]dx\\
       &=\frac{60(-1)^j}{b_*^2(2j+1)}\ne0.
 \end{split}
\]
Also \(B(v,v)=0\) because the family is matched and \(N=0\).
Thus \(B\) is indefinite at every homogeneous resonance and in
some neighborhood of each, with no asymptotic estimate. The
resonance is an affine match, so this is a check of the formula
and a local exclusion for the singular alternative. It does not
settle the smooth supporting points elsewhere.

The [test script](structural_jacobi.py) checks the matrix identities
symbolically, integrates the mixed entries exactly for \(0\le n\le11\),
and compares direct first and second IVP derivatives with (5) for
both signs at orders 0 to 5 using the stored census. It chooses the
first accepted sample at the largest available \(K\) for each sign
and order with \(g>0.05\). Run from the project root with NumPy,
SciPy and SymPy installed.

~~~sh
python3 -B research/detached/general/structural_jacobi.py
~~~

The numerical comparison is diagnostic. There is no interval
certificate or Lean proof here. The Hessian is indefinite on all
twelve samples in this test, which by itself gives no control of
the restriction to the tangent plane at a smooth maximum.

The script also uses the stored [order-one symmetric peak](../../spectrum/profiles.json)
for (4) and (7). In a local run \(N_1\simeq0.573875411\),
\(J_3\simeq2.12540043\), \(\alpha\simeq1\). The absolute differences
in (7) and the perturbed-shot formula (4) were \(5.2\,10^{-11}\)
and \(5.7\,10^{-14}\), respectively. This is an **attached**
example meeting the necessary angular support signs. Indeed the
[nondegenerate maximum](../../../ODD_PEAKS.md) continues to local
maxima of \(a T_K+b U\) for nearby ratios \(b/a\), by the implicit
function theorem on the smooth matching surface. Any attempt at
unconditional sign exclusion near this ratio needs an extra
restriction such as the known upper collar.

Finally the script solves the fixed-\(K\) equations \(F/S=0\) and
\(\partial_u(F/S)=0\) locally by Newton iteration. Each starting
point is the sampled maximum of \(L-R\) in the census at the
specified order and level. The divided residual avoids the affine
family. The table uses the resulting stationary points.

| Seed order | \(K\) | \(L-R\) | \(L_t\) | \(N_3 J_3\) | \(B_0 J_3\) |
|---:|---:|---:|---:|---:|---:|
| 0 | .024 | 1.674356 | −1.9402 | .93650 | .48269 |
| 1 | .038 | .475009 | −8.1495 | 1.67686 | .20576 |
| 2 | .041 | .501274 | −7.2562 | .34734 | .04787 |
| 3 | .042 | .550455 | −6.1491 | 7.28031 | 1.18397 |

The positive \(B_0 J_3\) is consistent with a strict fixed-level
maximum of \(L-R\) in each case. The negative \(L_t\) is incompatible
with the smooth two-axis support above. Once this slope is known,
the \(N_3 J_3\) column follows from \(B_0 J_3\) and provides no
independent evidence. These local solves do not track all folds
or certify the order after Newton correction.
