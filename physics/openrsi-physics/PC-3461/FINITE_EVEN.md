# Exact angular supremum at every even order

Use ordered axes on \([-1,1]\), with \(c=1,\ \Lambda=-1\).
Write \(K_n\) for the homogeneous resonance, \(M_n\) for the
supremum of \(K\) over the entire non-affine order-\(n\) locus, and
\(K_*=32/729\). Thus
\[
 l=n+3,\qquad \lambda=l(l+1),\qquad
 b=\frac{10}{3\lambda-8},\quad m=(1-b)/3,\qquad
 K_n=8m^3(1-m)^2(1-2m).
\]

**Theorem, computer-assisted.** At every even \(n\ge0\) the only
regular profile with an at-most-\(n\) mode and \(K\ge K_n\) is the
homogeneous resonance of order \(n\). In particular
\[
 \boxed{M_{2j}=K_{2j},\qquad
        K_{2j+1}<M_{2j+1}<K_{2j+2}\qquad (j\ge0).}
\]
Every even non-affine range is precisely \((0,K_{2j})\). The even
suprema are approached and never attained on the non-affine locus.
Each odd supremum is attained there. The values of the odd suprema
are still unknown in general.

The new finite proof below treats all 94 even orders \(12\) through
\(198\). Combine it with the [large-order proof](EFFECTIVE_EVEN.md)
for \(n\ge200\) and the previous proofs at [zero](ORDER_ZERO.md),
[two](ORDER_TWO.md), [four](ORDER_HIGHER.md) and
[six, eight and ten](ORDER_MAXIMA.md). All numerical comparisons
in the new finite proof use rational bounds. The analysis is outside Lean.

## 1. What follows about the transition diagram

By [local bifurcation](BIFURCATION.md) and
[continuation at fixed \(K\)](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant),
each order occurs with both signs at every level below its resonance.
At odd orders the [first variation](BRANCH_TOPOLOGY.md#the-sign-at-all-odd-orders)
gives strict gain above the resonance. By positive-level compactness
a maximizing sequence of that order converges along a subsequence.
All affine resonances of that order have value at most \(K_n\), so the
limit is non-affine. Equality with \(K_{n+1}\) would violate rigidity
at the next even order. These facts prove the displayed inequalities.

In particular \(M_0<M_1<M_2<\cdots\), and **at every \(0<K<K_*\)
the feasible non-affine orders are a consecutive infinite tail**.
Below \(K_0\) all orders occur. For the unique \(j\) with
\(K_j\le K<K_{j+1}\), every larger order occurs with both signs.
Every smaller order is excluded. For even \(j\) the first order
is \(j+1\). For odd \(j\) the first order is either \(j\) or \(j+1\).
There is no assertion that every level below the odd supremum is
realized at that odd order. The new [certified odd peaks](ODD_PEAKS.md)
and [explicit exclusions](EFFECTIVE_TAIL.md) give more information.
A list of orders alone does not count connected components.

For each even order, compactness and the
[nondegenerate even Hessian](EVEN_ORDERS.md) also give a disk with
a unique critical point over a sufficiently small closed interval
below and including its maximum. Each lower fiber in this disk is one
circle with two resonances, giving one open arc of each sign upon
deleting the resonances. This uses the local sheet and strict
decrease of the resonant value with positive tilt. The size of
the interval can depend on the order.

## 2. Inputs and a stronger mean-square estimate

Use the notation, differential identities, trial spaces and measures of
[the effective even proof](EFFECTIVE_EVEN.md). We rederive the estimates
with constants specific to each degree. In particular none of the
numerical inequalities restricted there to \(l\ge200\) is assumed
below. Let \(l=15,17,\ldots,201\), assume \(K\ge K_n\) and at most
\(n=l-3\) interior mode zeros. Put
\[
 A=1-x^2,\quad F=G/m=1+e,\quad f=\log F,\quad
 \alpha=2(1-m),\quad v=\log(P/(\alpha G)),\quad u=3f+v,
 \quad k=\log(K/K_n).
\]
Set \(R(z)=\exp z-1-z,\ z_0=5/2,\ \langle e\rangle_x=b\sigma^2\)
with \(\sigma\ge0\), using the uniform mean on \([-1,1]\).
Write \(H=(\pi/\ell)^2,\ \delta=1-H/b\) for the squared frequency
and relative shift. The [medium-order phase bounds](MEDIUM_PHASE.md)
give \(H/b\ge h_0\) with \(h_0=0.85\) for \(l<21\) and 0.904
otherwise. The smoothed estimate there gives \(\sigma<0.54\).
Indeed at 0.54 the lower bound on \(\delta\) already exceeds 0.15
and increases thereafter.

The [mean identities](PHASE_LOWER.md#mean-bounds) give
\[
 \langle e^2/F\rangle_x\le z_0 b^2\sigma^2,\qquad
 \left\langle \mathcal S\right\rangle_x\le 3z_0 b^2\sigma^2,\quad
 \mathcal S=3R(f)+2R(v)+R(k+3f-2u)+k .
\]
The \(N=12\) row of the phase proof also gives \(G^2P<0.05127\).
Thus \(\exp u=G^2P/(m^3\alpha)<1.08\) since \(b<0.0141\).
With \(z=\exp(u)/F^2\), the inequality \(k\ge0\) gives
\[
 \mathcal S\ge 3F+(2z+z^{-2})/F-6
 =\frac{3e^2}{F}+\frac{(2z+1)(1-z)^2}{Fz^2}
 \ge\frac{3e^2+(F^2-1.08)_+^2/1.08^2}{F}.
\]
This implies \(3e^2\le1.05\mathcal S\). For \(F\le1.05\) this
follows from the first term. Above 1.05 the ratio
\((F^2-1.08)/(F-1)=F+1-0.08/(F-1)\) is increasing and at least
0.45. This suffices up to 1.08. Thereafter the ratio is at least
\(F\) and \(1.05 F^2\ge3(1.08)^2(F-1.05)\) by the discriminant.
Consequently
\[
 \|e\|_{2,x}^2\le e_2 b^2\sigma^2,\quad e_2=1.05 z_0,\qquad
 \|f\|_{2,x}\le f_0 b\sigma,\quad f_0=\sqrt{z_0}.
\]
Also \(\langle|e|\rangle_x\le e_1 b\sigma\) with
\(e_1=\sqrt{z_0/(1-b)}\) by weighted Cauchy–Schwarz. We can assume
\(\sigma>0\) since zero forces the homogeneous seed by the mean bounds.

For the fluxes in (2) of the effective proof, denote the remainders
by \(N_f,D_u\). Put \(N_0=3\alpha z_0/2\). Then
\[
 \langle N_f\rangle_x\le N_0 b^2\sigma^2,\quad
 \langle D_u\rangle_x\le6b^2\sigma^2,\quad
 \langle QF f_x^2\rangle_x\le N_0 b^2\sigma^2 .
\]
Indeed \(N_f=2mR(f)+\alpha R(v)\) and
\(\langle D_u\rangle_x=2b\langle u\rangle_x\) with
\(\langle v\rangle_x\le0\) and \(f\le e\). For the last bound
test the first flux against \(e\) and use
\(-e(\exp v-1)=R(f)+R(v)-R(f+v)\).

## 3. Relative length shift

Divide \(0\le\sigma\le0.54\) into 54 closed slabs \([s_0,s]\) of
width 0.01. All following estimates hold on the whole slab.
The Green kernel of the effective proof gives
\[
 h_x^*=\sqrt{4z_0(1/12+e_1bs/4)},\quad q=(1-b)(s+h_x^*),\quad
 L=1-qs>0,\quad
 1-q\sigma\le Q/(bA)\le1+(1-b)h_x^*\sigma .
\]
Indeed the centered kernel has squared mean \(1/12\), and inserting
\(F\) as weight adds at most \(e_1 b s/4\). The constant part of the
kernel contributes \(-(1-b)\sigma^2\) to \(Q/(bA)-1\).
In particular \(|\delta|\le q\sigma\).

Use \(\mathcal D_x=-(A\partial_x)'\),
\(h_*=4\sqrt A/\pi-1\) and \(\widetilde h=
\lambda(\lambda-\mathcal D_x)^{-1}h_*\) on even functions.
[The Legendre sums](verify_legendre_sums.py) supply bounds
\[
 \|\widetilde h-h_*\|_\infty\le E_h,\qquad
 \langle A\widetilde h_x^2/F\rangle_x\le X_h .
\]
The file gives the full tail estimates after degree 1024 and checks
the weighted bound via \(X_h\ge E_{\rm plain}
+\sqrt{z_0}b\|\sqrt A\widetilde h_x\|_\infty
 \sqrt{X_h/(1-b)}\), choosing the larger root or above.

Here it matters that \(\langle\widetilde h u\rangle_x\ge0\).
The sum of absolute Legendre coefficient differences is bounded
by the same \(E_h<2(4/\pi-1)\). For even \(j\ge2\),
\(\left|\int_0^x P_j\right|\le xA/2\) for \(0\le x\le1\).
Indeed \(z=P_j'/x\) for \(j>2\) satisfies
\(Az''+(2/x-6x)z'+(\mu_j-6)z=0\), \(\mu_j=j(j+1)\).
The derivative of \(z^2+A(z')^2/(\mu_j-6)\) has sign governed
by \(10x-4/x\), so its maximum is at an endpoint. There
\(|z|\le\mu_j/2\) by the even center values and \(P_j'(1)=\mu_j/2\).
Degree two is direct. Integrate the Legendre equation to get the bound.
The integral of \(h_*\) is at least \((4/\pi-1)xA\) on this interval
by its power series. Thus the integral of \(\widetilde h\) is
nonnegative, giving the desired sign by concavity of \(u\).

Testing the first flux with \(\widetilde h\) now gives
\[
 b\lambda\langle h_* f\rangle_x\ge
 -\left((1+E_h)N_0+q\sqrt{X_h N_0/(bL)}\right)b^2\sigma^2
 =-C_f b^2\sigma^2 .
\]
The derivative term uses \(|Q-bA|\le bAq\sigma\) and the energy
bound in §2. Since \(e=f+R(f)\) and \(\langle R(f)\rangle_x
\le z_0 b^2\sigma^2\), the arcsine Jensen estimate implies
\[
 \delta\ge d_0\sigma^2,\qquad
 d_0=(1-b)\left[1-b(z_0+C_f/(b\lambda))\right]>0 .
\]
Discard the slab if \(d_0s_0^2>1-h_0\).

## 4. A spectral test with fourth moments

Use \(X=-\cos\theta,\ d=1-X^2,\ t=dx/dX,\ h_1=t_\theta/t\)
as in [the phase-coordinate construction](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions).
For a current lower bound \(h\le H/b\), initially
\(h=\max(L,h_0)\), put \(U=(1+h_x^*s)/h\). Then
\(L/(1-\delta)\le t\le U\). Let
\[
 a=((1-b)e-b\delta)/H,\qquad
 B_a=(1-b)^2e_2+\min(q^2,((1-h)/s_0)^2).
\]
Omit divisions by \(s_0\) if \(s_0=0\). In the square of \(Ha/b\)
the mean cross term is \(-2(1-b)\sigma^2\delta\). Accordingly
the combined contribution \(\delta^2/\sigma^2-2(1-b)\delta\) can also be bounded by
\(\max(0,(1-h)((1-h)/s_0^2-2(1-b)))\) when \(s_0>0\), by
convexity in \(\delta\). Use the smaller valid bound. Thus
\[
 \|a\|_{2,x}\le A_0\sigma,\qquad A_0=\sqrt{B_a}/h,\qquad
 \|a\|_{2,X}\le\sqrt{B_a/(Lh)}\,\sigma .
\]
The last bound retains \(1-\delta\) in the change of measure before
estimating \(H^{-2}\). By the [Riccati estimate](EFFECTIVE_EVEN.md#the-mode)
the potential satisfies \(\|V\|_{2,X}\le(35/6)\|a\|_{2,X}\).

Write \(e_j=\sqrt{2/\sin\theta}\,Y_j\) for the orthonormal reference
functions in uniform \(X\)-mean. [Exact polynomial bounds](verify_basis_norms.py)
give \(k_2,k_\infty\) for the respective norms of all \(e_i e_j\)
through index \(n\). The code integrates the squares of the diagonal
products exactly and uses Cauchy–Schwarz. The sup test uses the Bernstein
basis near an axis and a decreasing ODE energy beyond the cut specified
in the file. Thus \(D_{ij}=\langle e_i e_jV\rangle_X\) has absolute
value at most \(M\sigma\), with \(M=(35/6)k_2\sqrt{B_a/(Lh)}\).

The perturbed energy \(E=10/(3H)\) exceeds \(E_n\) by at least
\(l^2\delta\). Recall \(E_n-E_{n-j}=j(2l+1-j)\).
For \(s_0>0\) put \(g_i=l^2d_0s_0^2+E_n-E_i\) and
\[
 \mathcal P(X,Z)=\sum_{i=0}^n e_i(X)e_i(Z)/g_i .
\]
A sufficient exclusion is
\[
       (Ms/k_2)^4 \iint\mathcal P(X,Z)^4\,dX\,dZ/4 <1 .          \tag{1}
\]
In fact, the matrix \(D_{ij}/\sqrt{g_i g_j}\) has squared Frobenius
norm equal to the double mean of \(V(X)V(Z)\mathcal P(X,Z)^2\).
By Cauchy–Schwarz (1) gives norm below one, so every nonzero trial
vector has quotient strictly below \(E\). This contradicts the
[nodal trial-space argument](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix).
[The fourth moments](verify_quartic.py) expand the double integral
as a sum of squares of four-function integrals divided by four gaps,
including all permutation multiplicities. These are rational by
Rodrigues' formula after squaring. This test is needed only in low
dimensions and is attempted for \(l\le27\) when the simpler sum
test with all indices does not immediately exclude the slab.

### Successive improvements to the frequency

Whether or not \(s_0=0\), put \(S=\sum_{i<n}1/g_i\), using the same
formula for the strictly positive lower gaps. The remaining slabs
satisfy \(MsS<1\). Any admissible profile must then have
\[
 \delta\le T\sigma,\qquad T=M/[l^2(1-MsS)] .
\]
Indeed the bound on the entries of \(D\) and weighted Cauchy–Schwarz
require \(1\le M\sigma\sum_{i\le n}(E-E_i)^{-1}\).
Separate the last summand and use \(E-E_n\ge l^2\delta\).
If \(d_0s_0>T\) we are done. Otherwise replace \(h\) by
\(\max(h,1-Ts)\), update \(A_0,M\) and repeat, for four passes in
total. Each pass is a necessary inequality, so no convergence
assumption is involved.

## 5. Controlling the final diagonal

All remaining means without a subscript refer to \(dX/2\).
Let \(y=t h_1=t_\theta,\ c_1=y\cot\theta\), so
\(y_\theta+2c_1=ta\). Define
\[
 W=A_0\sqrt U/L,\qquad w_0=W\sqrt{2/3}.
\]
Then
\[
 \|h_1\|_\infty\le w_0\sigma,\qquad
 \|h_1/\sqrt d\|_2\le W\sigma/\sqrt3 .
\]
Indeed \(\|ta\|_2\le\sqrt U A_0\sigma\) by change of measure.
For the first inequality integrate \((\sin^2\theta\,y)_\theta=
\sin^2\theta\,ta\) from both ends. Write \(J_\theta=\int_0^\theta
\sin^3v\,dv,\ J_\pi=4/3\). Cauchy–Schwarz on each side gives a
lower bound for the sum of the two squared norms in terms of
\(y(\theta)^2\). Equivalently
\[
 |y(\theta)|^2\le \|ta\|_2^2
 \frac{2J_\theta(J_\pi-J_\theta)}{J_\pi\sin^4\theta}
 =\|ta\|_2^2\,(4-\cos^2\theta)/6 .
\]
For the second inequality integrate by parts as in the Riccati
estimate to get
\(\langle y^2+c_1^2\rangle=\langle2ta\,c_1-3c_1^2\rangle
\le\|ta\|_2^2/3\), then divide by \(t^2\ge L^2\) in the norm.

Use the kernels of (13) in [the effective proof](EFFECTIVE_EVEN.md#4-removing-the-linear-mode-shift),
\[
 p_*=e_n^2,\quad B=35(-p_*/6+\mathcal T^*p_*/2),\quad
 C=35(p_*/4-\mathcal T^*p_*/2),\quad
 D_{nn}=\langle Ba+C h_1^2\rangle .
\]
The linear contraction for \(\mathcal T/2-I/6\) gives
\(\|B_0\|_2\le P_*=(35/6)k_2\) for \(B_0=B-\langle B\rangle\).
Since \(\mathcal T\) preserves positivity, \(0\le\mathcal T1\le1/2\),
\(0\le\mathcal T^*1\le1\) and \(\langle p_*\rangle=1\), we have
\[
 |\langle B\rangle|\le b_m=35/6,\quad
 \|B_0\|_\infty\le b_s=(35/2)k_\infty+b_m,\qquad
 \langle C h_1^2\rangle\le (35/4)w_0^2\sigma^2 .
\]
Also \(\|t-1\|_\infty\le(q+T)\sigma/h\) and
\(\langle te\rangle=b\sigma^2\), whence
\[
 |\langle B\rangle\langle a\rangle|
 \le b_m\left[\left(1+\frac{(q+T)e_1}{Lh}\right)\sigma^2+\delta\right]/h .
\]

### The two flux tests

Let \(\mathcal D=-\partial_X(d\partial_X)\), \(\nu=2b/H\le2.5\)
and, on the even mean-zero subspace,
\[
 \rho=(\lambda-\mathcal D)^{-1}B_0,\qquad
 \rho_2=(\mathcal D-\nu)^{-1}\rho .
\]
Use \(r_0=P_*/(2l)\) for the \(L^2\) bound on \(\rho\) by the
nearest even eigenvalue gap. Take \(r_1,r_2\) to bound the sup
norms of \(\rho,\rho_2\) respectively. These are \(P_*\) times
Cauchy–Schwarz bounds in the orthonormal Legendre basis. For \(r_1\)
sum \((2j+1)/(\lambda-\mu_j)^2\) over even \(j\ge2\) then take a
square root. For \(r_2\) also divide each summand by \((\mu_j-2.5)^2\)
before taking the root. [The series code](verify_legendre_sums.py)
returns the two sums multiplied respectively by \(l,l^4\) and the
verifier undoes these scalings. These bounds require the parity of \(l\).

Write \(w=\sqrt d\,h_1\). For the \(u\) flux use
\[
 J=2(3f_0+\sqrt{3z_0}+3z_0bs/2)+6s,\qquad
 D_*=\frac6{Lh}+\frac{JW}{\sqrt3 Lh}.
\]
Indeed \(\|Qu_x\|_\infty\le J b^2\sigma\), since the flux derivative
has zero integral and its mean absolute value has this bound using
\(|v|\le R(v)+\sqrt{2R(v)}\) and §2. Since \(Qu_x=Hdt u_X\),
\(\langle|wu_X|\rangle\le JW b\sigma^2/(\sqrt3 Lh)\).
Testing the second equation of (15) of the effective proof gives
\[
       |\langle\rho u\rangle|\le r_2 D_* b\sigma^2 .
\]
For the \(f\) flux the bound \(\langle |1/F-1|\rangle\le f_0 b\sigma/L\)
follows by weighted Cauchy–Schwarz in \(x\) and \(\langle1/F\rangle_x\le1\).
The transformed energy satisfies \(\langle dF f_X^2\rangle
\le N_0 b\sigma^2/(Lh)\). Thus
\[
 |\langle\rho w f_X\rangle|\le Z\sigma^2,\qquad
 Z=w_0\sqrt{(r_0^2+r_1^2 f_0 bs/L)N_0 b/(Lh)} .
\]
Test the first equation of (15) against \(\rho\). Use the
decomposition \(e=f+R(f)\) and \(\|f\|_2\le f_0 b\sigma/\sqrt L\)
to obtain
\[
 \begin{aligned}
 |\langle B_0 a\rangle|&\le B_*\sigma^2+
              r_0\lambda s f_0\,\delta/(\sqrt L h^2),\\
 B_*&=\frac{b_s z_0 b}{Lh}+
       \frac{\alpha r_2 bD_*+r_1N_0 b^2/L+hbZ}{(hb)^2}.
 \end{aligned}
\]
In the last numerator the factor \(hb\) bounding the transport term
is used after canceling one factor of \(H\) in the denominator.

### Final comparison

For a trial vector write \(z\) for its last coefficient and
\(R_*=\sum_{i<n}(E-E_i)z_i^2\). Then
\(\sum_{i<n}|z_i|\le\sqrt{S R_*}\). The perturbed quadratic form
minus \(E\) times squared norm is at most
\[
 (D_{nn}-(E-E_n))z^2-(1-MsS)R_*+2M\sigma |z|\sqrt{S R_*}.
\]
The case \(z=0\) is immediate. For \(z\ne0\) maximize the right hand
side over \(\sqrt{R_*}\). The following strict upper test excludes
every remaining slab by \(E-E_n\ge l^2\delta\), \(\delta\ge d_0\sigma^2\).
\[
 \frac{
 B_*+\frac{b_m}h(1+\frac{(q+T)e_1}{Lh})+
 (35/4)w_0^2+M^2 S/(1-MsS)
 }{d_0l^2}
 +\frac{b_m/h+r_0\lambda s f_0/(\sqrt L h^2)}{l^2}<1 .            \tag{2}
\]
Thus every nonzero trial vector has quotient below \(E\), a
contradiction. Only \(\sigma=0\) is possible, proving the theorem.

## 6. Arithmetic replay

The [finite verifier](verify_finite_even.py) uses exact fractions.
The helpers for upward rounding and square roots enlarge the upper
endpoints to the next multiple of \(10^{-10}\). Whenever a lower
bound on a root is needed it uses the preceding grid point.
The four types of successful exclusions partition all \(94\cdot54=5076\)
slabs, including both endpoints of every slab.

| Test | Slabs | Largest ratio where applicable |
|---|---:|---|
| Minimum shift | 2,024 | |
| Fourth moments (1) | 16 | \(<0.964\) at \(n=14\) |
| Improved frequency | 2,908 | |
| Final diagonal (2) | 128 | \(<0.875\) at \(n=12\) |

Run in this directory with assertions on. The large-order argument
also has [three separate replay commands](EFFECTIVE_EVEN.md#replay).
The earlier low-order arguments retain their own certificates.

~~~sh
python3 -B verify_medium_phase.py
python3 -B verify_legendre_sums.py
python3 -B verify_basis_norms.py
python3 -B verify_quartic.py
python3 -B verify_finite_even.py
~~~

A [supplementary calculation](verify_basis_moments.py) gives sharper
bounds on the final diagonal kernels by expanding them directly in
Legendre polynomials. It is independent of the inequalities used in
the main replay.
