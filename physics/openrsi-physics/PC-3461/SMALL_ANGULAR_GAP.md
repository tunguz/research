# How many profiles have a small angular gap?

Fix any closed band \(J\) in \(0<K<32/729\). Keep axes ordered,
\(\Lambda=-1,c=1\), on \([0,1]\). Put \(N=n+1\) at nodal order
\(n\). As in [the angular gap estimate](ANGULAR_GAP.md), set
\[
 \begin{gathered}
 k_L=Q'(0),\quad k_R=-Q'(1),\quad
 m_0=(2-k_L-k_R)/6,\quad a_0=(k_L-k_R)/2,\quad G_0=m_0+a_0(2x-1),\\
 K_0=8m_0(m_0^2-a_0^2)(1-2m_0)((1-m_0)^2-a_0^2),\qquad
 \delta=1-K/K_0 .
 \end{gathered}
\]
The comparison \(G_0\) is affine with the same slopes. At the
upper homogeneous root \(1/3<m<1/2\) of
\(K=8m^3(1-m)^2(1-2m)\), define
\[
 \gamma=\sqrt{3m-1},\qquad \omega=\tfrac12\sqrt{25-35m},
 \qquad d(K)=\pi\gamma/\omega,\qquad \varepsilon=e^{-Nd(K)}.
\]

**Theorem.** There are numbers \(b>0,n_J\) independent of the
angular level in \(J\) such that for every \(n\ge n_J,\ K\in J\)
and every
\[
                      0<\delta_*\le b N\varepsilon              \tag{1}
\]
there are **exactly four ordered non-affine profiles** of that
order at \(K\) with \(\delta=\delta_*\). There is one for each
choice of the sign of \(W(0)=G'''(0)/G(0)\) and of the smaller
slope axis. All are regular in these two continuous coordinates
\(K,\delta\). They belong to the components reaching Kerr.

More precisely the entire region \(\delta\le bN\varepsilon\)
at this order, adjoining only the two resonances on the affine
locus, consists of two disjoint strips over \(J\). Each admits
coordinates \(K\) and the signed square root of
\(\delta/(N\varepsilon)\), with the sign taken at the smaller
axis. At each fixed \(K\) each strip crosses one resonance.
The cutoff in (1) is existential. At larger gaps this argument
does not count all solutions.

**Consequence for all orders.** With an absolute \(b_0>0\),
every profile on every detached component would have to satisfy
\[
                     \delta\ge b_0 N e^{-Nd(K)}.                  \tag{2}
\]
This follows by taking a band with ends inside the two known
[small](TAIL_FACES.md) and [large](NEAR_EXTREMAL.md) angular
strips for high orders. At the finitely many other orders use
[fixed-order separation](INTERIOR_SEPARATION.md) and decrease
\(b_0\). At high orders any such profile also satisfies a reverse
bound up to a constant by [the extreme estimate](ANGULAR_GAP.md).
The count in (1) applies to **all profiles**, without knowledge
of their component.

## 1. Excluding the middle of the slope range

Orient so that \(k_L=\kappa\le k_R\), and set
\(\mathfrak r=\log(k_R/\kappa)\).
The [long-interval theorem](FIXED_K_TAIL.md) bounds
\(\mathfrak r-Nd(K)\) above. We first treat sequences with
\[
                    Nd(K)-\mathfrak r\longrightarrow+\infty .
\]
We will show, along any such sequence with \(n\to\infty\),
\[
                          \delta\asymp\kappa+N\varepsilon .        \tag{3}
\]
Constants implicit in comparisons are uniform on the band.
For the count only the lower bound by \(N\varepsilon\) is needed.

Take the two outward proper-distance coordinates \(s\) from
the central crossing as in
[the two-sided matching equations](FIXED_K_TAIL.md#5-the-two-sided-matching-equations).
Use inward or outward volume distance as appropriate, \(dx/ds=q=\sqrt Q\)
in the direction of travel. Let \(q_c\) be the value at the crossing
in the **unit interval** normalization. Write
\(r=Q_x/q,\ v=(\log G)_s\) in each oriented coordinate and
\[
        \Gamma=(q^2G_{xx}/G,\ q^3 W),\qquad
        A=|\Gamma(0)| .
\]
Reversal changes just the sign of the second entry. Denote the
two times to the outer cuts by \(T_L,T_R\). The matching estimates
(9), (10), (13), (16) and the bounds on the scaled central amplitude
in the cited proof give
\[
 \begin{split}
 T_R+T_L&=N\pi/\omega+O(1),\qquad
 \gamma(T_R-T_L)=\mathfrak r+o(1),\\
 A^2&\asymp e^{-\gamma\min(T_L,T_R)},\qquad
 q(s)\asymp q_c e^{\gamma s},\quad
 |\Gamma(s)|\asymp A e^{-\gamma s/2}.
 \end{split}                                                      \tag{4}
\]
Both times diverge. The last two estimates also follow by integrating
\(q_s=r q/2\) and using forward and inverse transfer for
\[
              \Gamma_s=
        \begin{pmatrix}r-v&1\\ -10G&-3r/2\end{pmatrix}\Gamma.     \tag{5}
\]
The coefficient perturbation from the upper equilibrium is integrable
with bounded integral on each wing by the cited estimates. The
equilibrium matrix is conjugate to a rotation generator minus
\(\gamma/2\) times the identity.

At each cut \(q(T_i)\asymp k_i\), and the whole volume length
of that wing, including the outer regular piece, is comparable to
\(k_i\). This follows by integrating \(q\) in (4) and applying the
regular outer chart after rescaling to unit inward slope. Thus
\(k_R\asymp1,\ q_c\asymp e^{-\gamma T_R}\), and in particular
\[
                            q_c A^2\asymp\varepsilon .            \tag{6}
\]
The argument allows \(T_L>T_R\) by a bounded amount.

On each full unit block of the right wing before its cut the
[linear estimate for deviations from affine functions](ANGULAR_GAP.md#2-the-estimate-on-a-long-segment)
gives
\(\int_s^{s+1}(G-G_0)^2\,d\sigma\gtrsim|\Gamma(s)|^2\)
in proper distance. Its proof needs only a compact family of
coefficients with \(G\) bounded below, so applies up to the
central crossing too. Multiplying by the minimum \(q\) there
and using (4)–(6) gives a volume contribution at least
\(c\varepsilon\) per block. There are order \(N\) disjoint blocks.
There is a separate lower bound of order \(\kappa\) coming
from the left end. In its inward unit-slope variable \(x/\kappa\)
the profile converges on a fixed short interval to
\((1-2\gamma^2)/3+\gamma^4 x/\kappa\), by
[the outer limit](FIXED_K_TAIL.md#one-long-side-or-two).
This means convergence along subsequences with \(K\) converging.
Its slope is bounded below by a positive constant, whereas \(G_0\)
is nonincreasing. The squared distance on this short rescaled
interval is therefore bounded below. For example, integrate the
squared differences on two separated subintervals.
Returning to volume proves the second bound. Comparison (3) of
[the gap proof](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap)
transfers both lower bounds to \(\delta\), since \(K/K_0\)
is bounded below on \(J\).

### The upper bound in (3)

Take \(C\) large and fixed. The volume length on the left is
\(O(\kappa)\). If \(C\kappa\ge1\) the upper bound follows from
\(\delta\le1\). Otherwise, on \(C\kappa\le x\le1\), measured
from the left, we have
\[
                |G_{xx}|\lesssim\sqrt\varepsilon\,x^{-5/2}.
\]
Indeed up to the right cut \(q\asymp x\) there by (4) and
\(|\Gamma|\lesssim\sqrt{\varepsilon/q}\). On the last piece
the same estimate follows by regular mode transfer as in
[the one-sided proof](ANGULAR_GAP.md#3-matching-the-upper-bound),
since \(k_R\asymp1\). Integrate twice from the right endpoint and
denote the tangent there by \(l\). Its coefficients are bounded
by the unit-slope germ bounds. Therefore
\(\|G-l\|_1\lesssim\kappa+\sqrt\varepsilon\), using \(G<1\)
on the omitted part. The affine projection fixes \(l\), giving
\[
 |G-G_0|+x|G_x-G_{0,x}|
          \lesssim \kappa+\sqrt{\varepsilon/x}
                       \qquad(x\ge C\kappa).
\]
Integrating the difference of the \(Q_{xx}\) equations from the
left gives
\[
 |Q_x-Q_{0,x}|+|Q-Q_0|/x\lesssim\kappa+\sqrt{\varepsilon x}.
\]
Use \(Q=O(x^2),\ Q_x=O(x),\ G_x=O(1/x)\) in this range,
and \(P=2G(1-G)+Q_xG_x+QG_{xx}-QG_x^2/G\).
Termwise comparison gives
\[
          |P-P_0|\lesssim\kappa/x+\sqrt{\varepsilon/x}.
\]
Both \(P,P_0\) are uniformly bounded on the omitted part.
The integrals of the squared deviations of \(G,P\) are
\(O(\kappa+\varepsilon\log(1/\kappa))=O(\kappa+N\varepsilon)\).
Use comparison (4) of the gap proof to conclude (3).

## 2. A uniform signed parameter near either resonance

For bounded \(Nd-\mathfrak r\) use the left inward mode value
in the unit-slope gauge,
\[
               \lambda=\kappa^3 W(0)
            =-\tfrac{10}3\big[K/(2gp)-2(1-g)(p-g)\big],
                   \qquad g=G(0),\ p=P(0).
\]
Here and below \(p\) in this formula is an endpoint value.
We first show that for some fixed \(\eta>0\), each sufficiently
large \(n\) has an analytic graph over \(K\in J,|\lambda|<\eta\)
at the positive extreme, with one profile per pair. Its zero
section is the resonance with \(k_L<k_R\). Every sequence in
this extreme with \(\lambda\to0\) eventually lies on it.

In fact the [uniform analytic test](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
has equation \(\Phi(K,A)+\varepsilon c_n(K,A)=0\) in the log
data \(A=(\log g,\log p)\). The limiting stable root with
\(\lambda=0\) is the constant upper half-line. It is unique
since any affine half-line with bounded \(G\) is constant.
The gradients of \(\Phi,\lambda\) in \(A\) are independent at
this root by the
[affine intersection test](INTERIOR_SEPARATION.md#3-uniformity-for-unbounded-orders).
The common cut in the band construction can be taken strictly
away from these roots. The implicit function theorem with
uniform bounds on a compact band gives the graphs, which agree
on overlaps by local uniqueness. A putative sequence outside
them with \(\lambda\to0\) would limit to the same constant shot.
The argument applies also with a larger fixed extreme width by
choosing that cut farther out. On a smaller common rectangle
the graph functions have uniformly bounded derivatives of any
fixed finite order in \(\lambda\), by the bounded holomorphic
continuations in the band and
[passage estimates](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
Here \(K\) is real and held fixed in taking bounds. In particular
the time length after subtraction of \(N\pi/\omega\) has these
bounds. To see this last point, use the divided phase equation
at the affine point, with its length derivative bounded away
from zero and all higher derivatives bounded on fixed smaller
neighborhoods, and differentiate implicitly.

For any sequence with \(Nd-\mathfrak r\) bounded, the
[one-sided estimate](ANGULAR_GAP.md#2-the-estimate-on-a-long-segment)
gives
\[
 \kappa\asymp\varepsilon,\qquad
       \delta\asymp N\varepsilon\lambda^2.                        \tag{7}
\]
The constants may depend on the bound for \(Nd-\mathfrak r\).
Thus on the graphs
\[
             F_n(K,\lambda)=\delta/(N\varepsilon),\qquad
              F_n(K,0)=F_{n,\lambda}(K,0)=0,\qquad
              F_{n,\lambda\lambda}(K,0)\ge c>0 .                 \tag{8}
\]
Two-sided bounds alone would not imply uniform monotonicity on
the two sides. We next control a third derivative.

## 3. Uniform bounds after differentiating

We prove on a possibly smaller common rectangle that
\[
                   |\partial_\lambda^j\delta|
                        \le C N\varepsilon,\qquad 0\le j\le3.     \tag{9}
\]
The detail here is that direct differentiation of the formula
in the two slopes would lose the exponentially small scale.

Parametrize the profile by the left piece, the long middle, and
the right piece of the one-sided construction. Use fixed rescaled
coordinates on the pieces. On the middle use \(t=T z\), \(0\le z\le1\),
where \(t\) is proper distance from the left cut and
\(T=N\pi/\omega+O(1)\). Write \(B=O_3(b)\) when \(B\) and its
first three \(\lambda\)-derivatives **at these parameters** are
bounded by \(C b\). Volume derivatives such as \(G_x\) are
formed first. Weight bounds on the middle can be evaluated at
\(t_0=zN\pi/\omega\) since \(t-t_0=O_3(1)\).

Here are the required differentiated estimates. The analytic
contraction on the slightly tilted time segment, with fixed
\(K\), gives by Cauchy's inequalities
\[
 \Gamma=O_3(e^{-\gamma t/2}),\qquad
 r-2\gamma=O_3(e^{-\gamma t/2}+e^{-\gamma(T-t)}) .
\]
These are the weights of
[the finite passage](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
The common complex neighborhoods are used only to estimate
derivatives at real data. In unit left slope,
\(q=\sqrt Q\) at the left cut is positive with bounded logarithm
and derivatives. Integration of \((\log q)_t=r/2\) gives
\(\log q-\gamma t=O_3(1)\) there and through the middle.
The factor \(T\) in integrals in \(z\) has bounded relative
derivatives. The middle volume length and the right-end scale
are comparable to \(\varepsilon^{-1}\), with derivatives
\(O(\varepsilon^{-1})\). The right piece is the regular
unit-slope chart times this scale. Its time length and germ
parameters have bounded derivatives by the analytic terminal
section inverse. Thus the total length also has these bounds.
After dividing by it to restore unit volume,
\[
 \kappa\asymp\varepsilon,\qquad
 q\asymp\varepsilon e^{\gamma t}\ \text{in the middle},\qquad
 x=O_3(y),\quad y=x+\kappa .
\]
In the middle \(y\asymp\varepsilon e^{\gamma t}\) by integrating
\(q\) and adding \(\kappa\). The positive volume measure on all three pieces has derivatives
bounded by a constant times itself. On the middle this follows
from the log estimate for \(qT\). On the end pieces one may use
the volume distance from the axis divided by its distance to
the cut. This avoids differentiating a vanishing density there.
It follows that integral bounds below can be differentiated
through order three when the same bounds hold on the integrands
in this sense.

By \(q^2G_{xx}=G\Gamma_1\), on the middle
\[
                 G_{xx}=O_3(\sqrt\kappa\,y^{-5/2}) .
\]
On the left this is the regular germ estimate. On the right
\(\Gamma(T)=O_3(\sqrt\kappa)\) controls the unit-slope inward
mode at the end and \(G_{xx}\) throughout the right piece. Indeed
the terminal end chart has \(\Gamma_e(r,0)=0\) with a nonzero
mode derivative, so its mode coordinate is a smooth bounded
factor times a component of \(\Gamma(T)\) on local charts. The
regular germ is affine when this coordinate is zero. This proves
the displayed estimate on all three pieces.

Repeat the two integrations from the right in
[the upper estimate](ANGULAR_GAP.md#3-matching-the-upper-bound).
The derivative bounds on the measure and \(x=O_3(y)\) give
\[
 \begin{aligned}
 G-G_0&=O_3(\sqrt{\kappa/y}),&
 G_x-G_{0,x}&=O_3(\sqrt\kappa\,y^{-3/2}),\\
 Q-Q_0&=O_3(\sqrt\kappa\,y^{3/2}),&
 Q_x-Q_{0,x}&=O_3(\sqrt{\kappa y}),&
 P-P_0&=O_3(\sqrt{\kappa/y}).
 \end{aligned}                                                   \tag{10}
\]
For instance in the tangent remainder \(\int_x^1 (z-x)G_{xx}(z)\,dz\)
the distance and its first three parameter derivatives are bounded
by a constant times \(z+\kappa\). The affine projection of this
remainder has coefficients \(O_3(\sqrt\kappa)\). The \(Q\)
estimates follow by integration from the common left data.
For the last bound use the reconstruction of \(P\) in §1.
The actual and comparison \(G,P\) remain uniformly positive with
bounded parameter derivatives.

For clarity use \(v=\int_0^x L,\ f=6G/L,\ j=J_1/L\), where
\(L=P/G,\ J_1=K/(GP^2)\). Compare \(f,j\) with \(f_0,j_0\) at
the **same** \(v\), as in
[the quadratic comparison](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap).
The difference of the \(v\) coordinates at equal \(x\) is
\(O_3(\sqrt\kappa)\) by integration. Inversion of the reference
coordinate preserves this estimate by its uniform smooth bounds.
Use also \(K=(2-4m_0)/\int (GP^2)^{-1}dx\) and its affine analogue.
It follows that
\[
 K-K_0=O_3(\sqrt\kappa),\qquad
          f-f_0,\ j-j_0=O_3(\sqrt{\kappa/y}).
\]
The comparison is evaluated along the moving real path
\(v=v(x)\). In particular \(dv=L\,dx\) has bounded relative
derivatives on the same three pieces.

The Taylor expansion of
\(\int(f^3 j/216)^{1/6}\,dv=K^{1/6}\)
around the affine densities has remainder bounded through
three derivatives by \(C\int\kappa/y\,dx=O(N\kappa)\), using
the integral remainder with its two difference factors.
The exact linear term divided by \(K_0^{1/6}\) is
\[
 -\frac{(2a_0)^2}{6K_0}
     \int(f-f_0)(v)\int_0^v(v-u)(j-j_0)(u)\,du\,dv .
\]
This is the bilinear cancellation in the same comparison.
It is \(O_3(\kappa)\) since both differences are
\(O_3(\sqrt{\kappa/y})\) and \(\int y^{-1/2}dx\le2\).
All upper limits of these nested integrals are fixed in the
piece parameters. Dividing by the uniformly positive bounded
reference and taking the sixth power proves (9).

## 4. Counting the profiles

By (8)–(9), after decreasing \(\eta\) once, the graphs have
\(F_{n,\lambda\lambda}\ge c/2\) for \(|\lambda|\le\eta\).
In particular \(F_n\) is strictly increasing on the positive
side and strictly decreasing on the negative side with a common
positive lower bound on both outer edges. The signed square
root is analytic and a regular coordinate through zero, by
factoring out \(\lambda^2\).

There is a common positive lower bound for \(F_n\) outside the
two graphs at all sufficiently high orders. Otherwise take
a sequence with \(F_n\to0,\ n\to\infty\) and reflect for
\(k_L\le k_R\). If \(Nd-\mathfrak r\) is unbounded above,
a subsequence tending to infinity contradicts (3). Otherwise
(7) forces \(\lambda\to0\), and §2 puts the sequence inside
the graph. Choose \(b\) below this lower bound and the two
edge bounds. Each signed half of each graph then contributes
exactly once at any prescribed value in (1). Reflection
multiplies the sign at the ordered left axis by \((-1)^{n+1}\),
so both signs are still represented once for each orientation.
The two graphs are disjoint since \(k_R/k_L\) tends uniformly
to infinity on the positive extreme and to zero on its reflection.
This proves the theorem.

The [leading coefficient](GAP_COEFFICIENT.md) identifies the normalized
gap using the oscillation amplitude. The [algebra checks](verify_small_angular_gap.py)
supplement these written proofs. They do not verify the analytic
estimates or compute the cutoffs in Lean.
