# Phase bounds from order 10

Use the negative-\(\Lambda\) normalization of [the transition diagram](TRANSITION_DIAGRAM.md)
and write
\[
 \ell=\int_{-1}^1\frac{dx}{\sqrt Q},\qquad H=(\pi/\ell)^2,\qquad
 b_n=\frac{10}{3(n+3)(n+4)-8},\qquad K_n=K_{\rm hom}((1-b_n)/3).
\]
All terminating decimals are exact rationals. The analytic argument
uses the previous phase inequalities. The new [rational checks](verify_medium_phase.py)
change the ranges on which those inequalities are applied.

## Bounds for the length

For each row and **any** regular mode of order \(i\) at \(K\ge k\),
including affine resonances, we have
\[
                       \ell<A\pi(i+1)+C .
\]
Since \(k<K_N\), a consequence for \(n\ge N,\ i\le n,\ K\ge K_n\)
is the lower bound in the last column.

| \(N\) | \(k\) | \(A\) | \(C\) | \(H/b_n\) exceeds |
|---:|---:|---:|---:|---:|
| 10 | 0.043837 | 0.566 | 5.860 | 0.821 |
| 12 | 0.0438633 | 0.5615 | 5.815 | 0.850 |
| 18 | 0.04388705 | 0.5537 | 5.731 | 0.904 |
| 26 | 0.04389325 | 0.55095 | 5.686 | 0.930 |
| 36 | 0.04389495 | 0.54995 | 5.665 | 0.952 |

The order-18 row also gives \(H/b_n>0.916\) for \(n\ge22\).
To verify any such lower bound \(h\), the polynomial
\[
 3(n+3)(n+4)-8-10h[A(n+1)+C/3.14159]^2
\]
has positive coefficients in \(n-N\), taking \(N=22\) for the
extra bound.

### Replaying the drift estimate

Use [the proof of the upper length bound](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion)
with the following replacements. As there, \(g=G,\ R=G^2P\),
\(p=Q_x/\sqrt Q\), and
\[
 D=6g-4+R/g^3+Kg^3/R^2,\qquad D_r(g)=6g-4+r/g^3+kg^3/r^2 .
\]
At the maximum of \(R\) we have \(D\le0\). Since
\(k>(32/729)\rho^3\), minimization in \(R\) gives
\(D\ge6g-4+2\rho/(3g)\), so \(g\le g_{\max}\) there. For
\(r=r_{\max}\) the minimizer of \(D\) is below \(r\) there and the
tangent to \(D_r\) at \(g_0\) has negative slope with positive value
at \(g_{\max}\). Thus \(R<r_{\max}\) everywhere.

| \(N\) | \(\rho\) | \(g_{\max}\) | \(g_0\) | \(r_{\max}\) | \(g_-\) | \(g_c\) |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.999553 | 0.3404 | 0.3400427 | 0.0519 | 0.326 | 0.34265 |
| 12 | 0.999753 | 0.3386 | 0.338379 | 0.05127 | 0.328 | 0.34015 |
| 18 | 0.9999338 | 0.33606 | 0.3358519 | 0.05032 | 0.3305 | 0.33669 |
| 26 | 0.999981 | 0.33479 | 0.3347529 | 0.04991 | 0.3318 | 0.33523 |
| 36 | 0.9999939 | 0.33416 | 0.3341078 | 0.04967 | 0.332 | 0.3344 |

Take \(p_0=1.7\) and the same polynomial \(B_0\), piecewise affine
low-frequency derivative of \(\Gamma\), and 18 weight intervals
through \(R=0.0495\) as in that proof. Multiply those 18 weights by
the indicated scale and take the last weight on
\(0.0495<R\le r_{\max}\). Use the listed frequency \(\Omega\)
and high-frequency shift \(S\). The last two columns give the
terminal interval counts, including discarded boxes.

| \(N\) | \(\Omega\) | \(S\) | Scale | Last weight | Low \(g\) intervals | High boxes |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 1.844 | 0.12 | 1.1 | 30 | 214 | 1,337 |
| 12 | 1.84 | 0.09 | 1.1 | 30 | 233 | 1,595 |
| 18 | 1.834 | 0.06 | 1 | 55 | 331 | 4,072 |
| 26 | 1.8309 | 0.06 | 1 | 55 | 385 | 4,166 |
| 36 | 1.8287 | 0.06 | 1 | 70 | 407 | 4,211 |

Use the central interval \([g_-,g_c]\) in the low-\(|p|\) test
without drift. For \(g\le g_-\) the lower bound
\(6g-4+2\rho/(3g)\) is positive and decreasing. For \(g\ge g_c\)
the inequalities \(D\ge D_r(g)>0,\ RD\ge rD_r(g)\) in each
weight interval with right endpoint \(r\) follow as in (18)
of the earlier proof. For clarity, \(D_r(g_c)>0,\ D_r'(g_c)>0\)
and \(2kg_c^6>r^3\). The upper bound
\(6g-4+2r/g^3-kg^3/r^2\) on the derivative of \(RD\) in \(R\)
at \(r\) is negative at \(g_c\). Check separately in each row
that \(3kg_c^2>(6-6r)r^2\), so it is decreasing up to \(g=1\).
The high-frequency positive range starts at
\((4+S)/12>g_c\).

With these inputs the same degree-17 matrix positivity and
reciprocal-\(p\) tests certify the drift inequality (19) there.
The variation of the weight primitive is at most twice its integral
up to \(r_{\max}\). The bound on the intercept is therefore
\[
 2.6868+\frac4{p_0}
 \left(\sum_{j=0}^7\frac{u^j}{2j+1}+\frac{u^8}{17(1-u)}\right)
  +2\int_0^{r_{\max}} M(v)\,dv<C,\qquad u=S/p_0^2.
\]
The script loads [the earlier verifier](verify_diagram_strip.py)
anew for every row and recomputes all parameter-dependent
polynomials before making the interval and integral checks.

## Smoothed lower length estimate

For \(0<b\le0.0141,\ m=(1-b)/3,\ K\ge K_{\rm hom}(m)\), use
\(\langle G/m-1\rangle=b\sigma^2\), with \(\sigma\ge0\), and
\(S_b=\sqrt{\log(1+4/b)}\). We have
\[
       H/b\le1-(1-b)(0.67\sigma^2-1.73bS_b\sigma).
\]
Indeed the proof in [the smoothed estimate](PHASE_LOWER.md)
works with \(\bar F\le1.015,\ E=\sqrt{1.015\eta}\) and
\(\bar N\le2.015\eta\). The bounds \(1.28\) on the centered
weight and \(4.44,\ 7.8,\ 1.73\) for the three errors in
\(\overline{WF}\) still hold. The rational checks repeat those
comparisons with the enlarged constants. Since \(bS_b\) is
increasing and \(S_{0.0141}<2.38\), the coefficient
\(1-4.44b-7.8bS_b\) exceeds 0.67. This proves the displayed
inequality. It includes \(b=b_n\) at every \(n\ge12\).

The arithmetic is reproducible with `python3 -B verify_medium_phase.py`.
The analytic estimates and interval argument are outside Lean.
