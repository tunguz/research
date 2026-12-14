# Order one · The global maximum by a mean-constrained Jacobi comparison

Use \(\Lambda=-1,\ c=1\), ordered axes on \([-1,1]\) and
\[
 b=5/26,\quad m=7/26,\quad L=2(1-m),\quad J=2(1-2m),\qquad
 K_1=m^3L^2J,\qquad \delta=.002b^2,\qquad L_1=K_1(1-\delta).
\]
Let \(\langle\cdot\rangle_x\) denote the mean with measure \(dx/2\).

**Theorem.** Every regular order-one profile, including affine
resonances, satisfies
\[
 K\ge L_1\quad\Longrightarrow\quad
                 \langle G/m-1\rangle_x/b<.0196 .
\]
Consequently the [confinement theorem](ONE_CAPTURE.md) places the
entire completed superlevel in the [attached disk](ONE_DISK.md).
The known negative, reflection-symmetric peak there is the unique
global maximizer, with
\[
 .03849163513575257036639<M_1=C_1<.03849163513575257036641 .
\]
The disk's angular and prescribed slope-ratio counts are global
throughout \(K\ge L_1\). In particular, there is one non-affine
open arc per sign below \(K_1\) down to \(L_1\), one negative
open arc at \(K_1\), one negative circle between \(K_1\) and \(M_1\),
the peak at \(M_1\) and nothing higher. Together with
[continuation below resonance](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
this gives angular range \((0,M_1]\). Any detached component at order
one must lie wholly below \(L_1\).

The key step is to assume the lower bound on the mean that would
be necessary for a competitor and use it directly inside the trial
matrix. This permits a strictly positive matrix even at the
homogeneous parameters. The singular degree-four term in the adjoint
equation is split between the two logarithmic variables.

## 1. Phase box and nodal sign

Suppose \(K\ge L_1\) and write \(e=G/m-1\). Assume for contradiction
\(\langle e\rangle_x\ge b h_0\), where \(h_0=.0196\). Set
\[
 H=\left(\pi\big/\int_{-1}^1Q^{-1/2}dx\right)^2,\quad z=H-b,\quad
 X=-\cos\left(\sqrt H\int_{-1}^xQ^{-1/2}dy\right),\quad
 t=dx/dX,\quad d=1-X^2,\quad w=d\,t'/t .
\]
Primes denote \(X\)-derivatives. Use
\(u=\log(G/m),\ v=\log(P/(mL)),\ k=\log(K/K_1)\).
Since \(\delta<1/12500\), the [order-one phase bound](ONE_PHASE.md)
and \(0<G<1\) give
\[
 .55<H/b<1.04,\qquad |w|<4.5,\qquad
 -1<e<2.72,\qquad v<4.96b-2u.
\]
In the phase bound the symbol \(u\) denotes \(2u+v\) in this notation.

Use [the nodal argument and trial matrix](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix)
with the ordered pair \(p_1=4X,\ p_0=1\) and eigenvalues \(8,0\).
There is a nonzero real vector \(a=(a_1,a_0)\) such that the
polynomial \(a_1p_1+a_0p_0\) vanishes at the interior node of the
regular mode. The same argument uses the divided mode at an affine
resonance. For \(f=td^2(a_1p_1+a_0p_0)\) the integral of the matrix
form (5) there, with measure \(t\,dX/2=dx/2\), equals
\(-H\langle f_x^2-\mathcal V f^2\rangle_x\le0\), where
\(\mathcal V=(16G-2)/Q-2(Q_x/Q)^2\). This follows by completing the
square on either side of the node using the regular solution of
\(Y_{xx}+\mathcal V Y=0\). All terms added below that are of the
form \(\mathscr D T=(tT)'/t\) have zero mean by their endpoint values.

Apply the [Jacobi identities](ORDER_HIGHER.md) at \(n=1,\ \mu=8\).
Here \(16m-2=12b\). For the mixed and constant entries put
\(p=p_i p_j,\ \kappa=(\lambda_i+\lambda_j)/2,\)
\(D_p=\tfrac12\int_{-1}^1d^3p\,dX\) and
\(I_p=D_p(X+1)-\int_{-1}^X d^3p\,dX\). After adding
\(\mathscr D(\Delta I_p)\), \(\Delta=b(8-\kappa)-z(4+\kappa)\),
these entries are
\[
 16m d^3p e+\Delta(D_p+wI_p/d)
 -Hw(10d^2d'p+d^3p'/2)-9Hd^2p w^2 .
\]
For the top entry set
\[
 C=16d^3(3X^2+1),\qquad Z_0=16Xd^3,\qquad
 N=m(16d^3p_1^2+3C).
\]
Adding \(\mathscr D(HCw-zdZ_0)\) gives
\(Ne-zZ_0w-9Hd^2p_1^2 w^2\).
These transformations use \(w'=(3me+z)/H+(Xw-w^2)/d\).

## 2. A correction using the assumed mean

Use \(\chi=0\) for \(.55\le H/b\le.80\) and \(\chi=3\) for
\(.80\le H/b\le1.04\). Write \(N_c=N-\chi\). Take the even
degree-eight polynomials \(A,B\) in the [verifier](one_comparison.py)
under MULTIPLIERS. With \(T_1=(dA')'\) and \(T_2=(dB')'\) they satisfy
\[
 \begin{aligned}
 bT_1-(2m-L)A-(2m+L-J)B+N_c &= U_0=-\tfrac{124869}{139425}P_4,\\
 bT_2-LA+(L+2J)B &= V_0=\tfrac{3477}{1950}P_4 ,
 \end{aligned}
\]
where \(P_4\) is the Legendre polynomial normalized at 1.
In particular \(U_0-2V_0=-(41472/9295)P_4\), the resonant part
of \(N\). Both nonzero terms are retained. Put
\[
 \begin{gathered}
 g=N_c-2m(A+B),\qquad l=-L(A-B),\qquad j=-JB,\\
 C_u=U_0+zT_1+HwA',\qquad C_v=V_0+zT_2+HwB',\\
 D(y)=e^y-1-y,\qquad
 \Psi=g D(u)+lD(v-u)+jD(-u-2v)+C_u u+C_v v.
 \end{gathered}
\]
Exact polynomial checks give \(g,l>0,\ 0<j<20\) on \([-1,1]\).

The following correction has zero mean by the two log equations
and integration by parts twice with \(Q=Hdt^2\).
\[
 \Omega=-A(2G-2+P/G)-B(2G-P/G+K/(GP^2))
       +H[\mathscr D(dA')u+\mathscr D(dB')v].
\]
Replace \(K\) in that formula by \(K_1\) at fixed fields and
denote the result by \(\Omega_0\). Expansion using the two polynomial
identities gives
\[
 \Omega_0=\Psi-N_c e,\qquad
 \Omega=\Omega_0+j(1-e^{-k})e^{k-u-2v}.
\]
The integrated log equations imply
\(\langle e^{k-u-2v}\rangle_x=(2-4\langle G\rangle_x)/J
=1-4m\langle e\rangle_x/J\le1\). Thus
\(\langle\Omega_0\rangle_x\le20\delta/(1-\delta)<.0015\).
The following function has strictly negative mean.
\[
 \boxed{\quad \Omega_0-\chi(e-bh_0)-.0015
           =\Psi-Ne+\chi b h_0-.0015 .\quad}                  \tag{1}
\]
This is where the assumed lower bound on the mean enters. Add
(1) times positive weights \(\eta_i\), with \(\eta_1=1\), to
the two diagonal entries from §1. This cancels the top \(Ne\).
For the chosen nonzero vector the new integrated form is strictly
negative. We next verify that the corrected form after further
total derivatives is positive definite pointwise.

## 3. Interval certificate

The [integer certificate](one_comparison_coefficients.txt) uses
ten consecutive closed intervals in \(H/b\) with cuts
\[
 .55,\ .60,\ .65,\ .70,\ .75,\ .80,\ .85,\ .90,\ .95,\ 1,\ 1.04 .
\]
For each symmetric entry add
\(\mathscr D(bH(\alpha w^2+\beta w^3)+H d r w+d c)\).
The eleven lines of each block, divided by \(10^8\), give
\(\alpha,\beta,r,c\) for \((1,1)\), \(r,c\) for \((0,1)\), and
\(\eta_0,r,\alpha,\beta,c\) for \((0,0)\). Each polynomial has
five Chebyshev coefficients of successive degrees of one parity,
starting at zero or one. The diagonal \(\alpha\) is odd and
\(\beta\) even. Set both to zero off the diagonal. For each
entry \(r\) has parity \(i+j\) and \(c\) the opposite. Normalize
\(\beta(1)=-\alpha(1)/3\) by adjusting the constant. Multiply
\(r_{11}\) by \(-3/50\) and each \(c\) by one factor \(-3/50\)
for each occurrence of index 1.

At fixed \(X,w,e,v\) the matrix after these additions is affine
in \(H\) on **every** interval. This uses the same constants and
polynomials at both ends of that interval. It suffices to prove
positivity at both endpoints. Reflection conjugates the matrix
by \(\operatorname{diag}(-1,1)\), so \(0\le X<1\) suffices.

For each of the 20 endpoint matrices use [the supporting
quadratic](ORDER_TWO.md#3-logarithmic-multipliers-and-elimination-of-v)
in \(v\) with \(a=l-2j,\ \Gamma=(2/l+1/j)/18\). For clarity, the
lower bound used for \(\Psi\) is
\[
 \begin{aligned}
 &-\Gamma C_v^2+[C_u+\Gamma(2aC_v-C_v^2)]e\\
 &+\frac{l+j-\Gamma a^2+(g-C_u-l-j)q(e)}{1+e}e^2\\
 &+\frac{[2\Gamma(a e-C_v(1+e))+2u-4.96b]_+^2}{4\Gamma(1+e)},
 \quad q(e)=(1+e)(e-\log(1+e))/e^2,\quad q(0)=1/2 .
 \end{aligned}
\]
Indeed \(\Psi_{vv}\ge3l^{2/3}j^{1/3}/(1+e)\ge1/(2\Gamma(1+e))\).
Minimizing this supporting quadratic based at zero subject to
\(v\le4.96b-2u\) gives the bound. Endpoint interpolation takes
place on the original matrix before using this inequality.

The verifier uses the [exact polynomial generator](verify_order_higher.py)
and [interval checker](verify_order_higher.cpp) in a temporary
directory. The changes include the two order-one polynomials,
the \(U_0,V_0\) shifts at every occurrence of \(C_u,C_v\), (1),
and the phase and logarithm bounds in §1. Only the fixed-parameter
test is used. The diagonal singular term is removed and bounded
as in [the matrix certificate](ORDER_TWO.md#4-the-matrix-certificate).
The outward binary64 calculation starts with 256 slabs per endpoint.
It tests all Bernstein controls in \(w,e\) by interval Schur
complements and covers both closed children of every subdivision.
See [the arithmetic and logarithm bounds](ORDER_TWO.md#5-finite-verification-and-rigidity).

All matrices pass. This contradicts the integrated sign in §2,
proving the theorem. The computation uses strict positive signs
throughout the box, with no exception required at the homogeneous
parameters.

## Replay and scope

Run with Python 3, SymPy, python-flint, enabled assertions and
a C++17 compiler with strict IEEE binary64 arithmetic.

~~~sh
python3 -B one_phase.py
python3 -B one_disk.py
python3 -B one_capture.py
python3 -B one_comparison.py --jobs 4
~~~

The [comparison replay](one_comparison_replay.txt) covers 1,169,422
visits in the first five intervals and 2,927,202 in the last five.
The polynomial search is unnecessary for replay. The matrix verification is computer-assisted.
[Lean](LEAN_PROJECTION.md#7-order-one-and-two-rational-certificates)
checks the mean deduction conditional on the integrated signs and
correction estimate. The [extended comparison](ONE_WIDE.md) lowers
the threshold for the full counts to \(K_1(1-.006b^2)\).
