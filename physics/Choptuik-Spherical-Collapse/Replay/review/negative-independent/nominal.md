# The wave discrepancy at the proposed crossings

[Fourier calculation](nominal.py) · [Fresh reconstruction](moving.py) · [Clock and section estimates](section.md) · [Controls](test_join.py)

The wave and clock must refer to **the same time polynomial**. This is important even for very accurate Newton iterates. The driver hands the exact rational coefficients of the freshly verified predecessor clock polynomial directly to the wave calculation. The signed-cut proposal is the exact interpolant of the nine supplied time ordinates. Both proofs reconstruct that polynomial by the same rational formula. The stored [new witness](pred_clock.json) is for direct checking. The reconstruction computes it afresh.

## 1. Quantity to bound

Write $u=t/R$ on the predecessor, $R=3.63\cdot10^{-6}$. At the cut write $u=2\theta-1$, where $t=-.0003624\theta$. In both cases $|u|\le1$. On the last slab put $z=500a(u)-257$, where $a$ is the proposed crossing time. With $x=2y-1$ and $T_j$ the Chebyshev polynomials, substitute $z$ in the polynomial fields for density $L$ and momentum $M$. Specifically if $b_i(u)$ is a cardinal polynomial and $c_{ikj}$ a scaled input coefficient, the result is
$$
  \sum_{ikj} b_i(u)c_{ikj} z(u)^k T_j(x).
$$
The program uses exact Vandermonde inverses, power-basis matrix products and 640-bit balls. It keeps the full amplitude degree $\deg b_i+(\#\text{time rows}-1)\deg z$. It integrates the density exactly as a polynomial with enclosed coefficients to form $Y=\int_0^y L$ and $E=Y(1)$. Use the respective target $P$ of [the section proof](section.md), with the reflected sign convention. The required quantity before division is
$$
 H(u,x)=E M+L^2P(u,Y/E).
$$
Here $P(u,X)$ is stored in modes $T_j(2X-1)$. The discrepancy is $|H|/L^2$ divided by the weight at the actual moving image. Section positivity gives $L>.218$ and $0\le Y/E\le1$ for real $u$ in the interval. The Fourier argument preserves cancellation in $H$ before taking absolute values.

## 2. Explicit complex bounds

Use $x=(w+w^{-1})/2$. For a field $F=\sum F_{ij}u^i T_j(x)$ set
$$
 m(F;d,\rho)=\sum_{ij}|F_{ij}|d^i\rho^j .
$$
This bounds $F$ on $|u|\le d$, $\rho^{-1}\le |w|\le\rho$ by the Laurent formula for Chebyshev modes. Write $e=\sum_{i>0}|E_i|d^i$. Require $E_0>e$. Compare $X=Y/E$ to $X_0$ at $u=0$ and $w/|w|$. For the latter real angular value, $X_0\in[0,1]$. Subtract $Y_0-X_0E_0=0$ to get
$$
 |X-X_0|\le b=
 \frac{e+\sum_{ij}|Y_{ij}|(d^i\rho^j-\mathbf 1_{i=0})}{E_0-e}.
$$
Indeed, at order zero the change of each mode is at most $\rho^j-1$ by the two Laurent monomials. The sum of distances of $2X-1$ from $1,-1$ is at most $2+4b$. If $2X-1=(v+v^{-1})/2$ with $|v|\ge1$, that sum is $|v|+|v|^{-1}$, so $|v|\le Z=1+2b+2\sqrt{b(1+b)}$. Hence an absolute bound for the numerator is
$$
 (E_0+e)m(M;d,\rho)+m(L;d,\rho)^2 m(P;d,Z).
$$
In the last term the second argument controls the modes of the target. Compute this formula twice. Denote the bound for $(d,1)$ by $B$ and the one for $(1,\rho)$ by $C$. They control different errors, so the proof never needs both enlargements at the same time.

## 3. Aliasing with a uniform remainder

Let $J$ be interpolation in $u$ in powers $0,\ldots,m-1$ on the $m$ roots of unity. Let $I$ interpolate the $2n$ angular samples with frequencies $-n+1,\ldots,n$ and with the Nyquist mode taken as a cosine for even data. Then
$$
 \|H-JIH\|_\infty
 \le \frac{2B\,d^{-m}}{1-1/d}
      +\frac{4mC\,\rho^{-n}}{1-1/\rho}.
$$
The norm concerns the unit amplitude disk and the real angles. At fixed real angle, analyticity on the $d$-disk and Cauchy's formula bound the coefficient of order $j$ by $B/d^j$. The sampled interpolant replaces each omitted power by its residue modulo $m$, costing at most twice its magnitude. At an amplitude sample, the Laurent coefficients in angle are bounded by $C\rho^{-|j|}$. The positive and negative tails from $n$ on cost at most twice their combined mass under angular interpolation. The Nyquist cosine has modulus at most one on the real circle. Finally the amplitude interpolant of radial errors has at most $m$ coefficients, each bounded by the largest sample error. Apply this to $H-JH+J(H-IH)$. All these estimates apply on closed domains.

| Section | $m$ | $d$ | $2n$ | $\rho$ | Uniform remainder in $H$ |
|---|---:|---:|---:|---:|---:|
| Predecessor | 48 | 32 | 4096 | $9/8$ | $\le10^{-62}$ |
| Negative cut | 64 | 8 | 4096 | $9/8$ | $\le2.23225\cdot10^{-57}$ |

On each phase root evaluate the three Chebyshev series by the DFT of their symmetric Laurent coefficients. Index zero gives $x=1$, so the component of $Y$ there gives $E$. The target is converted by $T_{j+1}=2xT_j-T_{j-1}$ using integer rows, then evaluated at each complex image by ball polynomial evaluation. Form $H$ before transforming back. Reflection in angle is exact, as is conjugation of the angular cosine coefficients under conjugation of $u$. The inverse angular DFT includes the normalization $1/(2n)$. The forward phase DFT at positive roots requires $1/m$. Double the angular coefficients strictly between indices zero and $n$. The resulting real coefficients represent $JIH$ in $u^iT_j(x)$. The program checks the imaginary enclosures contain zero. Its justification for retaining only real parts is the real input and the two symmetries. In particular no heuristic smallness threshold is needed for dropping imaginary terms.

## 4. Division in physical coordinates

Use $41/.218^2$ for a universal upper bound on the cost of division by $L^2$ and the weight. At the cut this times the sum of all absolute coefficients plus the tail gives a **weighted** discrepancy below $4.70\cdot10^{-22}$. No additional factor 41 is needed on this number.

For the predecessor use the same universal cost for the tail and for orders at least four, charging the tail to the constant and the higher powers to $|u|^4$. For each order below four evaluate the signed radial polynomial on 8192 angular cells as in [the angular interpolation lemma](section.md), including the second derivative chord error. Compute $L,Y,E$ on each cell over the entire time window and phase interval, so that the range covers the proposed time. At fixed label $y$, every nominal $Y/E$ in the window and every actual image at crossing lies in that enclosure multiplied by $\exp([-2,2]10^{-9})$, intersected with $[0,1]$. This covers the use of the true weight in the secant argument. Rounding out the dyadic image and taking the least polygon value at its ends and all interior knots suffices. Divide the local absolute numerator at that order by the positive nominal density squared and this weight floor, then maximize over cells.

Thus for $|t|\le r\le R$ the output is bounded by $\sum_{j=0}^4 c_j(r/R)^j$, with outward coefficients in [moving.json](moving.json). Safe rounded upper bounds on the five $c_j$ are
$$
 8.70\cdot10^{-39},\quad 4.53\cdot10^{-22},\quad
 1.824\cdot10^{-15},\quad 6.410\cdot10^{-13},\quad 2.828\cdot10^{-16}.
$$
The join uses all printed digits from the generated data. These coefficients refer to the normalized phase and include both kinds of Fourier remainder. They are not the unscaled Taylor coefficients of an exact solution.
