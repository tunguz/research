# Explicit upper bounds for odd angular maxima

Use the negative-\(\Lambda\) normalization of [the transition diagram](TRANSITION_DIAGRAM.md)
with ordered axes. Write \(M_n\) for the supremum of the angular
constant \(K\) on non-affine profiles of order \(n\), and put
\[
 l=n+3,\quad L_*=\log(3l),\quad
 b_n=\frac{10}{3l(l+1)-8},\quad K_n=\mathcal K(b_n),
 \quad \mathcal K(b)=8m^3(1-m)^2(1-2m),\quad m=(1-b)/3.
\]

**Theorem.** For every odd \(n\ge9\), set
\[
 d_n=
 \begin{cases}
 2800/l^4,&9\le n\le197,\\
 12000L_*/l^4,& n\ge199,
 \end{cases}
 \qquad b=b_n(1-d_n),\qquad U_n=\mathcal K(b).
\]
Then
\[
 \boxed{K_n<M_n\le\max_{i\le n}M_i<U_n<K_{n+1},\qquad
        0<\log(M_n/K_n)<8b_n^2d_n.}
\]
Every \(K\in[U_n,K_{n+1})\) admits exactly the non-affine orders
\(n+1,n+2,\ldots\), each with both signs. The bounds \(U_n\) are
explicit exclusion thresholds. No change of topology there is claimed.

These inequalities bound the odd maxima without locating them exactly.
They give a finite onset and explicit constants for an upper error
of order \(\log(l)/l^8\). The [asymptotic theorem](HIGH_ORDERS.md)
gives the sharper leading term \(21125/(108l^9)\) with an unspecified
onset. The argument below is independent of the exact intermediate
even-order maxima. Combined with the [low](ORDER_MAXIMA.md),
[intermediate](FINITE_EVEN.md) and [large](EFFECTIVE_EVEN.md)
even-order theorems, the feasible non-affine orders form a consecutive
infinite tail at every \(0<K<32/729\). The count of components
at a fixed order is a separate question.

The estimates use the [certified upper bounds on length](MEDIUM_PHASE.md)
and the phase contraction from [the large even-order proof](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions).
The finite checks are in [the arithmetic companion](verify_effective_tail.py).
All the analytic and interval arguments here are outside Lean.

## 1. Phase estimates with a shifted reference

Suppose a regular mode, including a possible affine resonance,
of order at most \(n\) occurs at **any** \(K\ge U_n\).
Throughout \(b\) denotes the shifted reference above, with
\(b_{n+1}<b<b_n\) and \(b<0.019\). This is checked for the finite
range, and follows for \(l\ge200\) from
\(d_n<1/l<1-b_{n+1}/b_n\). Put
\[
 \ell=\int_{-1}^1\frac{dx}{\sqrt Q},\qquad H=(\pi/\ell)^2,\qquad
 h=H/b,\quad \delta=1-h .
\]
For \(n<55\) take \(A,C,k\) from the last applicable row of the
[length table](MEDIUM_PHASE.md) at \(\max(n,10)\), using the order-10
row also at 9. For \(n\ge55\) use
\(A=0.54915,\ C=5.642,\ k=0.043895589\) from
[the upper strip](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).
We have \(U_n>k\) in each case. The length estimates then give
\[
     h>h_0=\frac{1}{b[A(n+1)+C/3.14159]^2}.
\]

Write \(\langle\cdot\rangle_x\) for uniform mean on \([-1,1]\).
Let \(F=G/m,\ e=F-1,\ \langle e\rangle_x=b\sigma^2,\ \sigma\ge0\).
By [the mean and smoothed estimates](PHASE_LOWER.md),
\[
 \sigma^2\le 1/(1-b),\qquad
 \langle e^2/F\rangle_x\le2.5 b^2\sigma^2,\qquad
 \delta\ge (1-b)(\tau\sigma^2-v\sigma),
 \quad v=1.73bS,\quad \tau=1-4.44b-7.8bS .
 \tag{1}
\]
Here \(S\) is any upper bound on \(\sqrt{\log(1+4/b)}\).
For the extension up to \(b=0.019\), the original smoothed proof
works with \(\bar F\le1.02\), \(E=\sqrt{1.02\eta}\) and
\(\bar N\le2.019\eta\). The companion repeats the three coefficient
comparisons, exactly as in [the medium-order argument](MEDIUM_PHASE.md#smoothed-lower-length-estimate).

We have \(\langle|e|\rangle_x\le1.6 b\sigma\) by Cauchy–Schwarz
and \(\|e\|_{2,x}^2\le7.5 b^2\sigma^2/(1-b)\) since \(F<1/m\).
The Dirichlet kernel calculation of
[the initial bounds](EFFECTIVE_EVEN.md#1-initial-bounds) gives
\[
 |\delta|\le\left\|Q/(b(1-x^2))-1\right\|_\infty
 \le q(\sigma)=(1-b)\sigma
          \left(\sigma+\sqrt{10(1/12+1.6 b\sigma/4)}\right).
 \tag{2}
\]
Indeed the kernel \(h_x(y)\) there has mean \(1/2\), variance \(1/12\)
and \(0\le h_x\le1\). Its centered square times \(F\) has mean at
most \(1/12+\langle|e|\rangle_x/4\). Integration of the resulting
pointwise bounds on \(Q\) yields the first inequality.

In the phase coordinates
\(\theta=\sqrt H\int_{-1}^x dy/\sqrt Q,\ X=-\cos\theta\),
we have \(dx/dX\ge(1-q(\sigma))/h\) whenever \(q(\sigma)<1\)
by the argument for (6) in [the phase construction](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions).
Define
\[
 a=((1-b)e-b\delta)/H.
\]
Using \(dX/2\) for its norm and the exact mean of \(e\) above,
\[
 \|a\|_{2,X}^2
 \le\frac{7.5(1-b)\sigma^2+\delta^2-2(1-b)\delta\sigma^2}
           {(1-q(\sigma))h} .                                   \tag{3}
\]

## 2. Spectral tests

The transformed mode equation has energy \(E=10/(3H)\) and potential
\(35(\cot^2\theta/4+1/6)+V\). The exact contraction after (10) of
[the phase construction](EFFECTIVE_EVEN.md#3-phase-coordinates-and-the-trial-functions)
gives \(\|V\|_{2,X}\le(35/6)\|a\|_{2,X}\).
Use the reference basis \(Y_j\), orthonormal for \(d\theta\),
with energies \(E_j=(j+3)(j+4)-8/3\), and put
\[
 p_j=\sqrt{2/\sin\theta}\,Y_j,\qquad
 K'_j=\|p_j^2\|_{2,X},\qquad g_j=E-E_j .
\]
If every \(g_j>0\) for \(0\le j\le n\), it suffices to show
\[
 \|V\|_{2,X}\left\|\left(\sum_{j=0}^n z_j p_j\right)^2\right\|_{2,X}
             <\sum_{j=0}^n g_j z_j^2                              \tag{4}
\]
for all nonzero vectors \(z\). Indeed the left side bounds the
perturbation of the quadratic form on \(\sum z_jY_j\).
The resulting strict negativity after subtracting \(E\) times
the squared norm contradicts the [nodal interval argument](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix),
since some nonzero combination vanishes on all the interior zeros
of the true mode.

Two sufficient tests for (4) are
\[
 \|V\|_{2,X}\sum_{j=0}^n K'_j/g_j <1,\quad\text{or}\quad
 \|V\|_{2,X}^4
 \sum_{i,j,k,m=0}^n
 \frac{\langle p_i p_j p_k p_m\rangle_X^2}{g_i g_j g_k g_m}<1.  \tag{5}
\]
For the first, use
\(\|p_i p_j\|_{2,X}\le\sqrt{K'_i K'_j}\) and weighted
Cauchy–Schwarz on the coefficients. For the second, expand the
fourth moment and use Cauchy–Schwarz on the ordered quadruples,
with weights \(g_i g_j g_k g_m\).

## 3. Finite verification through order 197

For odd \(9\le n\le197\), take \(S\) to be the first multiple of
\(0.1\) from \(2.3\) to \(3.9\) for which the degree-31 Taylor
sum of \(\exp(S^2)\) exceeds \(1+4/b\). Use closed intervals
\(r\le\sigma\le s\) starting at \(r=0\). For the right endpoint
take \(\max(1/l^2,1.08r)\) rounded up to the next multiple of
\(10^{-10}\), then take this endpoint as the next \(r\). We stop
at \(1.01\) or when the lower bound in (1) excludes the rest.

For each interval let \(\delta_0\) be the minimum of the quadratic
in (1) on \([r,\infty)\). If \(\delta_0>1-h_0\) the remaining
range is excluded. Otherwise check \(q(s)<1\) and put
\[
 D=\min(q(s),\max(|1-h_0|,|\delta_0|)),\qquad
 W=\left(\frac{35}6\right)^2
 \frac{[7.5(1-b)+2\max(0,-\delta_0)]s^2+D^2}{(1-q(s))h_0}.
\]
Then \(|\delta|\le D\), \(\|V\|_{2,X}^2\le W\) by (3) and
\(g_j\ge10/(3b(1-\delta_0))-E_j\).
The [rational replay](verify_effective_tail.py) checks these latter
lower bounds are positive, then applies (5) with the upper bounds on
the inverse gaps. It uses the [diagonal kernel integrals](verify_basis_norms.py)
and [quartic moments](verify_quartic.py) from the finite even-order
calculation. Both are elementary polynomial integrals since
\(p_j\) is a constant times \((1-X^2)^{3/2}P_{j+3}'''(-X)\).
Positive rounding is upward throughout, including square roots.

The squared first test passes on 8,889 intervals with upper bound
\(0.9930499377\). The second test passes on the remaining 30 with
upper bound \(0.5457395688\). This proves exclusion on the entire
finite range.

## 4. The half-line from order 199

Here \(l\ge200\), \(3/l^2\le b\le10/(3l^2)\).
We have \(h_0>0.982\) by the same length bound as
[the large even-order calculation](EFFECTIVE_EVEN.md#1-initial-bounds).
Use the exact \(S=\sqrt{\log(1+4/b)}\le\sqrt{2L_*}\),
so \(bS<0.0003\). The original [smoothed bound](PHASE_LOWER.md)
allows \(\tau=0.76\) in (1), giving \(\sigma<0.155\) and
\(|\delta|<0.018\). From (2)–(3),
\(q(\sigma)\le1.08\sigma,\ \|a\|_{2,X}\le3.3\sigma\).
The [uniform reference bound](EFFECTIVE_EVEN.md#uniform-bounds-on-the-reference-basis)
gives \(K'_j\le4.5\sqrt{L_*}\) for \(j\le n\).
Thus \(\|V\|_{2,X} K'_j\le87\sqrt{L_*}\,\sigma\).

Write \(G_*=E-E_n\). Since
\(E/E_n=1/((1-d_n)(1-\delta))\ge1+d_n+\delta\) by the
arithmetic-geometric mean inequality, we have
\[
 G_*\ge l^2\big(11000L_*/l^4+0.72\sigma^2\big).
\]
In fact \((1-b)0.76>0.75\), and completing the square uses
\((1.73bS)^2/(4\cdot0.03)\le1000 L_*/l^4\).
The \(j=n\) contribution to the first test in (5) is at most
\(87/(2\sqrt{11000\cdot0.72})<0.49\).
If \(\sigma=0\) every contribution vanishes.
Otherwise the harmonic estimate in
[the spectral gap calculation](EFFECTIVE_EVEN.md#5-closing-the-spectral-gap)
with \(0.72\) in place of \(0.98\) gives
\[
 \sum_{j<n}\frac1{g_j}
 \le\frac{\log(1+2/(0.72\sigma^2))+\log2}{2l}.
\]
The numerator times \(\sigma\) increases up to \(0.155\), where
the numerator is less than 5.5. The remaining contribution is at
most \(87\sqrt{L_*}\cdot0.155\cdot5.5/(2l)<0.47\), using
\(L_*<6.4\) at \(l=200\) and monotonicity thereafter.
This proves the first test in (5) on the half-line.

## 5. Consequences

The contradiction excludes every regular mode of order at most
\(n\) on \(K\ge U_n\). By [positive-level compactness](COMPACTNESS.md)
the finitely many suprema satisfy the strict bound as well.
The lower inequality \(M_n>K_n\) follows from the [odd-order sign](AFFINE_SIGN.md).
Finally on \(0<b<0.022\),
\[
 0<-\frac{d}{db}\log\mathcal K(b)
   =\frac{15b+12b^2}{(1-b)(2+b)(1+2b)}<8b.
\]
Integration from \(b_n(1-d_n)\) to \(b_n\) proves the logarithmic
bound. Each higher order occurs with both signs throughout the stated
interval by [continuation at fixed level](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

For the consequence using the even-order theorems, each even order
\(j\) has \(M_j=K_j\) and excludes all lower orders at \(K\ge K_j\).
Hence \(M_i<K_{i+1}\) at every order, including odd \(i<9\) by
[order two](ORDER_TWO.md), [order four](ORDER_HIGHER.md) and
[the next three certificates](ORDER_MAXIMA.md). At
\(K_j\le K<K_{j+1}\) only order \(j\) can therefore be undecided.
Every higher order occurs and every lower one is excluded.
Even \(j\) is absent, and odd \(j\) occurs at and just above \(K_j\).
All orders occur for \(0<K<K_0\). Thus the tail assertion holds
whether or not any single odd order has internal gaps above \(K_j\).

## Replay

Use Python with SymPy and assertions enabled.

~~~sh
python3 -B verify_diagram_strip.py
python3 -B verify_phase_lower.py
python3 -B verify_medium_phase.py
python3 -B verify_effective_even.py
python3 -B verify_effective_tail.py
~~~
