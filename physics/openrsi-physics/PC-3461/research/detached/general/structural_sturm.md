# A scalar Legendre test for finite angular criticality at every order

Use any regular **non-affine** match with \(K>0\) in the ordered
negative cosmological constant problem. Call it critical if the
differential of the divided matching angle vanishes on the
two-dimensional plane of fixed \(K\). This includes a loss of
regular matching coordinates. The transformation here works on an
individual profile, at any order, including a simultaneous stationary
warp and volume and a stationary volume at either cap.

**Result.** From the profile construct bounded continuous functions
\(F,M\) on \([-1,1]\) by local series, algebra and quadrature.
Criticality is equivalent to a nonzero regular solution of
\[
 L y=F y,\qquad
 L=-\frac{d}{d\xi}\left((1-\xi^2)\frac{d}{d\xi}\right),\qquad
 \int_{-1}^1 M y\,d\xi=0.                                      \tag{1}
\]
Regular means bounded at both ends, with vanishing flux there.
There is no interior pole, logarithmic boundary datum or finite-part
integral in (1). The [matrix test](#4-a-finite-matrix-certificate)
below proves noncriticality if and only if some **finite** Legendre
matrix passes a strict inequality. Its entries require no shooting
derivatives. The necessary size can depend on the profile.

This gives a way to seek an all-order estimate. It does not prove
that the test passes throughout any unknown family, and genuine
critical profiles can occur. In particular the Legendre index of a
Jacobi field is not assumed to equal the order of the background.

## 1. Local equations and the poles that have to be removed

In volume \(x\in[a,b]\), \(Q>0\) in the interior with simple
endpoint zeros of inward slopes \(k_L,k_R>0\). Use
\[
 U=\log(G^2P),\quad h=-\tfrac12\log P,\quad
 u=U',\quad v=h',\quad w=v/u,\quad
 \mathcal J e=(Qe')'+V e,\qquad
 V=6-8G+2\big(Q(u+u'/u)\big)' .
\]
Primes in Sections 1 and 2 are in \(x\).
By [the finite Jacobi reduction](variation.md#derivation),
the zero-flux variations give \(e=\delta h-w\delta U\)
with \(\mathcal J e=0\) off \(u=0\). The regular
\(h_i\)-variation \(e_i\) is analytic and has value \(1\) or
\(-1\) at its own cap. The \(U_i\)-variations, divided by
\(k_L,-k_R\) respectively, give functions \(f_L,f_R\) satisfying
\(\mathcal J f_i=w'\). Each \(f_i\) is meromorphic at its own cap.
By [the rank test](variation.md#three-solutions-of-one-equation),
criticality means
\[
            e_R\parallel e_L,\qquad f_L-f_R\parallel e_L             \tag{2}
\]
as solutions of the homogeneous equation. This allows \(f_L-f_R=0\).

Since \(u'=-u^2/4-3v^2\), there is at most one zero of \(u\).
At an axis zero it is simple, and \(V\) is analytic there since
\(Q\) vanishes. At an interior zero \(x_*\), write \(t=x-x_*\).
Its order is \(1\) or \(3\). Set \(m=1\) or \(2\) respectively.
The principal part of \(V\) starts with
\(-m(m+1)Q(x_*)/t^2\), and \(w\) has pole order \(m\).

**No logarithm at an interior pole.** Both independent homogeneous
solutions and a particular solution are meromorphic there. To see
the homogeneous assertion independently of whether (2) holds,
prescribe arbitrary \(e,e'\) at an interior ordinary point with
\(u\ne0\). Choose
\(\delta U=\delta u=0,\ \delta h=e,\ \delta v=e'\),
\(\delta Q=-6Qwe\). This sets the conserved first variation to zero.
The linearized energy determines \(\delta Q'\) because its
coefficient is \(u\). These data propagate through the turn by
the analytic, nonsingular original variational equations, and the
quotient defining \(e\) has at most an \(m\)-th order pole.
The inhomogeneous assertion follows by the same quotient applied
to \(f_L\). The indicial powers are \(-m,m+1\). Thus a homogeneous
solution \(e_*=t^{-m}(1+O(t))\) exists. Otherwise all solutions
would vanish to order \(m+1\) and their constant \(Q\)-Wronskian
would vanish. The other branch vanishes to order \(m+1\).

## 2. Two finite interpolations

Choose a real analytic function \(A\) with
\(A(a)^2=k_L/2,\ A(b)^2=k_R/2\) and no zeros except a zero
of order \(m\) at an interior turn if present. At that turn require
\[
                   A^{-1}-e_*=O(t^{3m+2}).                       \tag{3}
\]
This requires only the local homogeneous recurrence. Solve for
the coefficients of \(t^m e_*\) through degree \(4m+1\) with
leading coefficient 1, choosing its one free coefficient at degree
\(2m+1\) arbitrarily. The previous paragraph guarantees compatibility
at resonance. Write \(A=t^m\exp P_0(x)\) and take the
degree-\((4m+1)\) Taylor polynomial of
\(-\log(t^m e_*)\) for \(P_0\). Add \(t^{4m+2}\) times a linear
polynomial to impose the two cap magnitudes. Without an interior
turn simply take the exponential of a linear interpolant of the
two logarithmic magnitudes.

Choose a real meromorphic \(b_0\) with the principal part of \(f_i\)
at its own cap, and at the interior turn, if present,
\(b_0-f_*=O(t^{3m+2})\) for a local particular solution
\(\mathcal J f_*=w'\). All these data are available from local
coefficients. At a cap \(f_i\) has at most a simple pole, whose
coefficient in the inward coordinate equals the coefficient of
the inverse square in \(w'\) divided by \(k_i\).
At an interior turn the Laurent recurrence starts at degree
\(-m\) and needs terms through \(3m+1\). Either homogeneous
coefficient can be chosen arbitrarily. To interpolate, sum the cap
principal parts and add the Laurent polynomial of the desired
interior correction. This adds no cap poles.

Define the following three coefficients from the profile alone.
\[
 \sigma=A^2/Q,\qquad B=A^{-1}\mathcal J(A^{-1}),\qquad
 N=(w'-\mathcal J b_0)/A .                                      \tag{4}
\]
At each cap \(B,N\) are analytic, since
\(w'-\mathcal J b_0=\mathcal J(f_i-b_0)\) with regular difference.
At the interior turn both
\(B,N\) are analytic and \(O(t^{2m})\), because \(\mathcal J\)
loses at most two powers in (3) and its inhomogeneous counterpart.
Thus both vanish to at least the order of \(\sigma\). The choice
of interpolants is flexible and affects the conditioning of the test.

## 3. A regular phase and an ordinary moment

Set \(y=Ae,\ z=Qy'/A^2\). Direct differentiation gives
\[
             A^{-1}\mathcal J(y/A)=(Qy'/A^2)'+By .
\]
The homogeneous pair therefore satisfies \(y'=\sigma z,\ z'=-B y\).
The coefficients are analytic through the turn. This also proves
the absence of an extra interface condition. A meromorphic \(y\)
from Section 1 is analytic there and the meromorphic \(z\) has
analytic derivative, so \(z\) continues through the turn. Conversely
every pair of the regular system gives a meromorphic homogeneous
solution with the required continuation. A nontrivial \(y\) has
simple ordinary zeros. A zero at the turn has order \(2m+1\),
since \(z\ne0\) at that zero. For independent fields the phase
of \(y_1+i y_2\) has derivative
\[
 \sigma\frac{y_1 z_2-y_2 z_1}{y_1^2+y_2^2}.
\]
The numerator in the fraction is a nonzero constant. Thus the
phase is strictly monotone through the turn, and the zeros of
any two independent fields strictly interlace including across
the turn. A zero at the turn is counted once.

At a cap \(V\) is analytic and \(Q\) has a simple zero. The
homogeneous equation has one regular solution line and a logarithmic
second solution by reduction of order. Thus \(e_R\parallel e_L\)
is exactly boundedness of a nonzero solution at both ends.
Suppose this holds, and put \(e=e_L\). On either side of a turn,
\[
 \left[Q\big((f_i-b_0)'e-(f_i-b_0)e'\big)\right]'=Ny.
\]
The bracket vanishes at its own cap by cancellation of the
principal part. It has no jump at the turn since it is meromorphic
with analytic derivative. Integrating from each cap to a common
ordinary cut, the difference of the brackets is
\(\int_a^b Ny\,dx\). It equals the bracket of \(f_L-f_R\)
and \(e\). This proves the second condition in (2) by an
ordinary moment even when \(u\) vanishes at a cap.

Take \(x_c\) any interior point, and put
\[
 \xi=\tanh\left(\int_{x_c}^x \sigma(s)\,ds\right),\qquad
 d(x)=\xi'=\sigma(1-\xi^2),\qquad F(\xi(x))=B/d,\quad M(\xi(x))=N/d .
\]
Since \(\sigma=1/(2\,\mathrm{dist}(x,\{a,b\}))+O(1)\)
at either cap, \(\xi\) maps onto \([-1,1]\) with finite positive
endpoint derivatives. It is strictly increasing, even through
a possible zero of \(d\) of order \(2m\).
The two quotients have removable singularities as functions of \(x\)
by (4), hence give continuous functions of \(\xi\). In this coordinate
\(z=(1-\xi^2)y_\xi\) and \(z_\xi=-F y\).
These equations extend by integration through the exceptional point
since the right sides are continuous there. This proves (1) in
both directions, including the regular boundary condition.

## 4. A finite matrix certificate

Use the real orthonormal Legendre basis \(\phi_j\) of
\(L^2([-1,1],d\xi)\), \(\lambda_j=j(j+1)\).
Choose any real shift \(c\), put \(C=\|F-c\|_\infty\)
and let \(P_N\) project onto degrees \(0,\ldots,N\).
The rectangular matrix \(A_N\) has rows
\[
  (\lambda_i\delta_{ij}-\langle\phi_i,F\phi_j\rangle)_{j=0}^N
  \quad (0\le i\le N),\qquad
  (\langle M,\phi_j\rangle)_{j=0}^N .
\]
**Theorem.** The profile is noncritical if and only if for some \(N\)
with \(\lambda_{N+1}>c+C\),
\[
 \boxed{\displaystyle
 \sigma_{\min}(A_N)>
 \frac{C\sqrt{C^2+\|M\|_2^2}}{\lambda_{N+1}-c-C}.}               \tag{5}
\]
Any finite upper bounds on the two norms suffice in this theorem.
One can use all matrix entries in the original coordinate by
integrating \(B\phi_i(\xi(x))\phi_j(\xi(x))\) or
\(N(x)\phi_j(\xi(x))\) against \(dx\). The symbol \(N(x)\) here
is the density in (4), distinct from the degree cutoff.

For a solution split \(y=l+h\) into low and high degrees.
Project \((L-c)y=(F-c)y\) to the tail. Then
\[
 \|h\|\le\frac{C}{\lambda_{N+1}-c-C}\|l\|,\qquad
 \|A_N l\|\le\sqrt{C^2+\|M\|^2}\,\|h\|.
\]
Here \(l\ne0\), proving sufficiency of (5).
Conversely if (5) never holds at large degrees, there are unit
polynomials \(l_N\) of degree at most \(N\) with
\(\|A_N l_N\|\to0\). Since \(\|L l_N\|\) stays bounded, the
Legendre tails are uniformly small and a subsequence converges
strongly in \(L^2\) to a unit vector \(y\). Every coefficient
equation in (1) and its moment hold in the limit.

For clarity the coefficient formulation has no hidden endpoint
solutions. Bessel's inequality for \(F y\) gives
\(\sum\lambda_j^2|\langle y,\phi_j\rangle|^2<\infty\).
Since \(\|\phi_j\|_\infty=\sqrt{(2j+1)/2}\), Cauchy–Schwarz
gives uniform convergence of the series for \(y\). The differential
equation follows in distributions by passing to the limit in its
Legendre partial sums. Integrating gives a continuously differentiable
flux with zero limits at the two caps, since nonzero limits would
make \(y\) logarithmically unbounded. This yields (1) and necessity
of the certificate.

## 5. A one-index obstruction

At criticality the open interval \((\min F,\max F)\) must contain
a \(\lambda_j\), unless \(F\) is constant and equals a \(\lambda_j\).
Indeed for \(c=(\max F+\min F)/2\) and exact \(C\), a unit solution
gives \(\sum(\lambda_i-c)^2 |y_i|^2\le C^2\), with strict inequality
if \(F\) is nonconstant by continuity and isolated zeros. For constant
\(F=\lambda_j\), criticality requires and suffices that \(M_j=0\),
where \(M_i=\langle M,\phi_i\rangle\).

If \([c-C,c+C]\) contains just one \(\lambda_j\) and \(F\)
is nonconstant, a critical point must satisfy
\[
 |M_j|^2\le
 (C^2-(\lambda_j-c)^2)
 \sum_{i\ne j}\frac{|M_i|^2}{(\lambda_i-c)^2-C^2}.              \tag{6}
\]
In fact \(y_j\ne0\), and (6) follows by weighted Cauchy–Schwarz
in \(\sum_{i\ne j} M_i y_i=-M_j y_j\).
For \(c=\lambda_j\) and \(j\ge1\) with \(C<2j\), a simpler
necessary inequality is
\[
                         2j |M_j|\le C\|M\|_2 .
\]
This follows by the spectral gap \(2j\) and projection perpendicular
to the moment. For \(j=0\) replace \(2j\) by 2 in this gap argument.

In particular, on any range where the interpolation choices admit
a uniform one-index estimate reversing the last inequality, angular
criticality is impossible **at every order**. These estimates do
not yet control \(F,M\) uniformly. The [symbolic checks](structural_sturm.py)
verify algebra and regularization in model singular equations. They
do not certify a physical solution or an all-order count. The proofs
are outside Lean.

## 6. A sharper test by projecting the tail

For a fixed degree \(N\) define \(T=1-P_N\). Form the Gram matrix
\(S\) of the following \(N+2\) functions in the specified order.
\[
              T(F\phi_0),\ldots,T(F\phi_N),-T M .
\]
Let \(S_0\) denote its first \(N+1\) rows and columns.
Use \(\Delta=\lambda_{N+1}-\sup F\), with any rigorous upper
bound allowed for the supremum.

**Tail Gram criterion.** A profile is noncritical if and only if
there exists a finite \(N\) with \(\Delta>0\) and
\[
     \boxed{\quad \Delta^2 A_N^*(I+S)^{-1}A_N-S_0\succ0 .\quad}   \tag{7}
\]
The \(I\) here can be replaced by any fixed positive definite
multiple of the identity.

Indeed on a null solution from (1), write \(y=l+h\) as above.
The tail equation tested against \(h\) gives
\[
       \Delta\|h\|^2\le\langle h,F l\rangle
             \le\|h\|\sqrt{l^* S_0 l}.
\]
In particular \(l\ne0\). Let \(B_*\) be the operator that takes
inner products with the functions in the Gram matrix. Then
\(A_N l=B_*h\) and \(B_* B_*^*=S\). Since
\((I+S)^{-1/2}B_*\) has norm at most one, this contradicts
(7). Conversely \(\|S\|\le\|F\|_\infty^2+\|M\|^2\) and
\(\|S_0\|\le\|F\|_\infty^2\) uniformly in \(N\).
If (7) fails for all large \(N\), its nonpositive directions
give unit low polynomials with \(\|A_N l\|\to0\). Apply the
compactness proof of Section 4.

This uses only finite integrations. For example the upper left
block of \(S\) is the matrix of \(P_N F^2P_N-(P_N F P_N)^2\),
where \(F\) means multiplication. The other entries are obtained
in the same way using \(FM,M^2\). No omitted-tail data must be
estimated by differentiating a shot.

## 7. Diagnostic on finite non-affine profiles

On profiles with \(u\) nowhere zero, a convenient choice uses
\(ds=dx/q,\ q=\sqrt Q,\ s\in[0,\mathcal T]\),
\(\alpha=\pi/\mathcal T\),
\[
  \xi=-\cos(\alpha s),\qquad A^2=q\alpha/\sin(\alpha s),\qquad b_0=0 .
\]
This is among the allowed analytic choices by the regular cap
expansions. Set \(r=Q_x/q,\ p=U_s,\ Y=h_s\).
Then \(w=Y/p\). With \(L_{\rm w}=P/G,\ J=K/(GP^2)\),
\(D=6G+L_{\rm w}+J-4,\ H=G+(J-L_{\rm w})/2\),
\[
 \begin{aligned}
 w_s&=(-H-Dw)/p,\qquad r_s=6G-2-r^2/2,\\
 V&=G+3(L_{\rm w}+J)/2+6(Hw-Yw_s),\\
 F&=\frac{V-r_s/4-r^2/16}{\alpha^2}
        -\frac{1+\csc^2(\alpha s)}4,\qquad
 M=\frac{w_s}{A\alpha\sin(\alpha s)}.
 \end{aligned}
\]
The first two lines follow from the background equations. The
third follows by applying the conjugation to
\(e_{ss}+(r/2)e_s+V e=0\) and using
\(A_s/A=r/4-\alpha\cot(\alpha s)/2\).

The [exploratory script](structural_sturm_probe.py) takes the
first monotone-volume [census](../../census.md) profile in file
order at \(K=.024\) for each listed order. Here opposite signs
of the two inward volume derivatives select the monotone examples.
It uses the two halves of [the existing integrator](variation_numerical.py)
for the background, and ordinary Gauss–Legendre quadrature with
256, 512 and 1024 points. Only background columns enter the
matrix. The diagnostic uses degree \(N=14\) and **sampled**
maxima for the gap. Entries use the finest quadrature unless
indicated otherwise.

| Order | Initial \(g\) | Sample range of \(F\) | Sample gap | Smallest eigenvalue in (7), coarse to fine |
|---:|---:|---:|---:|---:|
| 0 | .125 | 5.66 to 46.32 | 193.68 | 16990, 16984, 16982 |
| 1 | .11 | 12.68 to 40.99 | 199.01 | 43086, 43086, 43086 |
| 2 | .11 | 20.19 to 70.05 | 169.95 | 213870, 213850, 213850 |
| 3 | .11 | 18.90 to 207.35 | 32.65 | 5855, 5604, 5542 |
| 4 | .435 | 32.18 to 151.33 | 88.68 | 9137, 9060, 9041 |
| 5 | .44 | 45.58 to 192.28 | 47.72 | 946, 943, 943 |

These results give a useful scale for a potential interval proof.
In particular even at order zero the observed range spans several
Legendre eigenvalues. A one-index bound in this coordinate is
therefore unlikely to suffice. The tail Gram criterion is more
promising on these examples. The examples are biased toward a
monotone volume and cover no cases with an interior turn. Sample
extrema, small matching errors and agreement across quadratures
do not control the supremum or integration error. **No interval
certification is claimed for any of these six samples.**

Run from the PC-3461 directory using SymPy for the identities,
and NumPy and SciPy for the diagnostic.

~~~sh
python3 -B research/detached/general/structural_sturm.py
python3 -B research/detached/general/structural_sturm_probe.py
~~~

## 8. A structural limitation on any fixed truncation

**The degree cannot be bounded independently of the order.**
For every \(n\) there are actual non-affine profiles of that order
with monotone \(U\) on which **every** choice of the scalar
multiplication and increasing coordinate of Sections 2–3 satisfies
\[
                  \sup F>(n+2)(n+3).
\]
Thus any certificate of type (5) or (7) for all such profiles must
allow \(N\ge n+2\). This places a rigorous limitation on
extrapolating the six diagnostics.

To prove this, put \(l=n+3\). Use the
[local bifurcation theorem](../../../BIFURCATION.md#1-the-statement).
In the affine family take tilt \(\tau\downarrow0\),
\(G=m_\tau+a x,\ Q=(1-x^2)(b-a x)\),
\(b=b_n(\tau)=1-3m_\tau,\ a=b\tau\).
At tilt zero the polynomial eigenvalues are
\(E_n(0)=n(n+7)+28/3\), by the triangular action on polynomials
and orthogonality. Consequently
\[
 m_0=\frac{l(l+1)-6}{3l(l+1)-8},\qquad
 (6-8m_0)/(1-3m_0)=l(l+1).
\]
For each positive tilt choose a nearby non-affine member so close
to the affine profile that the errors in \(C^5\) for \(G,Q\)
are \(o(a)\). This uses smooth convergence from the local
construction and may be done separately at every tilt. The
simple divided-mode zeros give order \(n\).
Since \(P=Q'G'+QG''-Q(G')^2/G+2G(1-G)\), we have
\(P'=2a m_0+o(a)\) in \(C^2\) and
\[
 u/a\longrightarrow 2/m_0+1/(1-m_0),\qquad
 v/a\longrightarrow -1/(2(1-m_0))
\]
in \(C^2\). In particular \(u>0\), and \(V\to6-8m_0\)
uniformly, for example by \(V=D_{hh}/6-6(Qvw)'\).
The homogeneous Jacobi field with left cap value 1 converges
on every \([-1,1-\epsilon]\) to \((-1)^l P_l(x)\),
where \(P_l\) is the Legendre polynomial. Indeed
\(Q e'=-\int_{-1}^x V e\), and the quotient by \(Q\)
is uniformly bounded as an operator on continuous functions
on each such interval since \(Q/(1+x)\) stays bounded below.
Integrating and applying the elementary integral comparison
gives the asserted continuous dependence.

Thus at sufficiently small positive tilt the regular-left
field has at least \(l\) interior zeros. Multiplication by
a nowhere-zero function and an increasing change of coordinate
preserve them. Truncate its transformed solution \(y\) to each
of its first \(l\) nodal intervals starting from the left cap,
extending by zero elsewhere. Each truncated function belongs to
the Legendre energy space and has Rayleigh quotient at most
\(\sup F\), by integrating (1) up to the nodes. The same bound
holds on their \(l\)-dimensional span by disjoint interiors.
Choose a nonzero combination orthogonal to degrees \(0,\ldots,l-2\).
Its quotient is at least \((l-1)l\), with equality only for a
multiple of \(P_{l-1}\). One can see this directly by Bessel's
inequality applied to the orthogonal derivatives of Legendre
polynomials with weight \(1-\xi^2\), integrating by parts against
the continuous piecewise smooth combination. Equality is impossible
since the combination vanishes on the final interval after the
\(l\)-th zero. This proves the strict bound at actual finite profiles.
