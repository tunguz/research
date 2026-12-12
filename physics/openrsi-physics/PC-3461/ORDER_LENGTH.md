# Effective proper-length bound from the nodal order

Work with a [regular AdS profile](MATCHING.md) on \([-1,1]\) and the
[mode convention including resonances](COMPACTNESS.md). Use proper
distance \(ds=dx/\sqrt Q\), \(s\in[0,\ell]\). Put
\[
 B=(\pi/\ell)^2,\qquad b_n=\frac{10}{3(n+3)(n+4)-8},\qquad
 K_2=8(12/41)^3(29/41)^2(17/41).
\]
For an order-\(n\) profile with \(K\ge K_2\) we have
\[
 \boxed{\displaystyle \ell\le\frac{2707+760n}{156}.} \tag{1}
\]
In particular if \(n\ge2\) then \(B>b_n/10\).
Here \(B=b_n\) at the corresponding homogeneous seed of order \(n\).
With \(n\ge2\) and \(K\ge K_n\), the stronger angular assumption
also gives \(B\le (1-8m_n/3)\), where \(m_n=(1-b_n)/3\).
Indeed the Green kernel argument in [the order-zero proof](ORDER_ZERO.md#1-normalization-and-a-global-bound-on-q)
applies verbatim with \(m=m_n\), giving \(Q\le(1-8m_n/3)(1-x^2)\).
Integrating \(1/\sqrt Q\) proves the upper bound. For \(n=2\) this
yields \(b_2/10<B\le9b_2/5\).

## 1. A bound on \(R=G^2P\)

Let
\[
 U=\log R,\quad H=U_s,\quad p=Q_x/\sqrt Q,\qquad
 D=6G+R/G^3+KG^3/R^2-4.
\]
The [scalar equations and energy](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
give \((Q U_x)_x=D\) and \(pH\ge D\). The weighted monotonicity
of \(U_x\) there shows that \(R\) is nondecreasing followed by
nonincreasing, allowing either part to be empty.
At a maximum of \(R\) we have \(D\le0\), also for an endpoint
maximum by the inward derivative test.

Write \(K_*=32/729\) and \(k=26/625\). We have
\(K\ge K_2>k>(49/50)^3 K_*\). Minimizing \(R/G^3+K G^3/R^2\)
over \(R\) gives
\[
 D\ge 6G+\frac{2(K/K_*)^{1/3}}{3G}-4 .
\]
Hence \(D\le0\) requires \((3G-1)^2<1/50\), so \(G<23/60\).
At such a point the minimizer satisfies
\((2K)^{1/3}G^2<(4/9)(23/60)^2<1/15\). But
\[
 D_0(g)=6g+\frac1{15g^3}+225k g^3-4>0\quad(0<g\le1). \tag{2}
\]
Thus \(R<1/15\) at its maximum. It follows that
\[
 \int_0^\ell |R_s|\,ds\le 2/15 .\tag{3}
\]

## 2. A lower bound on the potential

For \(g_c=73/175\) two more polynomial inequalities are
\[
 4-6g-\frac2{15g^3}+225k g^3>0,\qquad
 \frac{50}{45}D_0(g)>\frac{35}{4}(g-g_c)
       \qquad(g_c\le g\le1). \tag{4}
\]
To verify (2) and (4), multiply each difference by \(g^3\).
The resulting polynomials have positive endpoint values and zero
roots on their indicated closed intervals, by the [exact Sturm
checks](verify_order_length.py).

For \(G\ge g_c\), the first part of (4) says that the derivative of
\(R D=(6G-4)R+R^2/G^3+K G^3/R\) with respect to \(R\) is negative at
\(R=1/15\), hence also below it by convexity. Therefore
\(R D\ge D_0(G)/15\). Wherever \(|p|\le3\), the energy gives
\(3|R_s|\ge R D\). This and the second part of (4) imply
\[
 \frac{25}4-\frac{35}4G\ \ge\ \frac{13}5-50|R_s| .
\]
The inequality holds directly if \(G\le g_c\).

The [mode in proper distance](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
is \(Y=Q^{7/4}w\) with
\[
 Y_{ss}+VY=0,\qquad
 V=\frac{35}2G-\frac52-\frac{35}{16}p^2
   =\frac{25}4-\frac{35}4G+\frac{35}8p_s .
\]
Here \(p_s=6G-2-p^2/2\). Since \(G<1\), comparison with the
singular solution of \(p_s=4-p^2/2\) gives
\(p(s)\le\sqrt8\coth(\sqrt2 s)\). For example first put the
comparison pole at \(\delta>0\) and then let \(\delta\) decrease to
zero. Reflecting gives the corresponding upper bound on \(-p(s)\)
in terms of \(\ell-s\). In particular \(|p|\le3\) on
\([4/3,\ell-4/3]\) since \(e^{8\sqrt2/3}>35\). On this interval
we have proved
\[
 V\ge \frac{13}5 -50|R_s|+\frac{35}8p_s,\qquad V\le15 .\tag{5}
\]

## 3. Cutoffs at the ends and at the mode zeros

We may suppose \(\ell>8/3+3/2\), since otherwise (1) holds.
Let \(\chi\) be one on the central interval of (5) except within
distance \(3/4\) of its ends, where it falls linearly to zero.
Extend by zero. Then
\(\int\chi^2=\ell-8/3-1,\ \int\chi_s^2=8/3,\ \int|(\chi^2)_s|=2\).
From (3), (5) and integration by parts,
\[
 \int V\chi^2\ge
 \frac{13}5(\ell-8/3-1)-\frac{20}3-\frac{105}4 .
\]

For each of the \(n\) interior zeros \(s_i\) of \(Y\), put
\(\phi_i=\min(1,3|s-s_i|)\). Use
\(\psi=\min(\chi,\phi_1,\ldots,\phi_n)\).
Completing the square on each nodal interval gives
\(\int V\psi^2\le\int\psi_s^2\). The boundary terms vanish by the
cutoff and by simplicity of the zeros, since \(\psi(s_i)=0\) and
\(\psi\) is Lipschitz. We have
\[
 \int\psi_s^2\le\int\chi_s^2+6n,\qquad
 \int V(\chi^2-\psi^2)\le15\sum_i\int(1-\phi_i^2)\le\frac{20}3n .
\]
These estimates also hold with overlapping cutoffs. Thus
\[
 \frac{13}5(\ell-8/3-1)
 \le\frac{20}3+\frac{105}4+\frac83+\frac{38}3 n ,
\]
which is (1). For \(n\ge2\), the difference
\((157/50)^2[3(n+3)(n+4)-8]-((2707+760n)/156)^2\)
has strictly positive coefficients in \(n-2\). Using \(\pi>157/50\)
yields \(B>b_n/10\).
