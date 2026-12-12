# Interlacing of all slope thresholds near the upper bound

We use the [exact affine variation](AFFINE_SIGN.md), [one-sided end coordinates](NEAR_EXTREMAL.md#4-one-long-side), [slope theorem](EXTREMAL_SLOPES.md) and [bounded-ratio thresholds](RATIO_THRESHOLDS.md) to remove the restriction to bounded slope ratios in the high-level order count. Throughout, the axes are ordered,
\[
 r=|\log(k_R/k_L)|,\quad
 t=-\tanh(r/2),\quad
 \Omega=\sqrt{10/3},\quad
 \gamma=\sqrt{3m_{\rm up}(K)-1},\quad
 \omega=\sqrt{25-35m_{\rm up}(K)}/2.
\]
Here \(m_{\rm up}\in(1/3,1/2)\) solves \(K_{\rm hom}(m_{\rm up})=K\). We take the positive log ratio when differentiating on the affine curve. Reflection gives the other direction. Write \(r_{a,n}(K)\) for the positive affine resonance ratio when \(K<K_n\) and \(r_{\max,n}(K)\) for the largest ratio on the compactified order-\(n\) fiber, taken as zero at \(K=M_n\).

**Theorem.** For \(K\) sufficiently close to \(K_*=32/729\) from below, uniformly over all orders with \(K\le M_n\),
\[
 \boxed{r_{\max,n}(K)<r_{a,n+1}(K).} \tag{1}
\]
At \(K<K_n\) we also have \(r_{a,n}(K)<r_{\max,n}(K)\) by [the sign theorem](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip). Along \(K\uparrow K_*\), \(n\gamma\to\infty\),
\[
 \begin{aligned}
 r_{a,n+1}(K)-r_{a,n}(K)&\sim\pi\gamma/\Omega,\\
 \boxed{\displaystyle
 r_{\max,n}(K)-r_{a,n}(K)
       \sim\frac{169\sqrt{30}\,\pi}{16000}\,\gamma^5 .} \tag{2}
 \end{aligned}
\]
In particular, at **every** prescribed slope ratio, even if it varies arbitrarily with \(K\), the non-affine orders form an unbroken tail. Only its first order can differ from the count of two profiles of opposite signs at the given ordered ratio. That first count uses [the signed list](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip). The least non-affine order satisfies
\[
 N_r(K)\ \sim\
 \frac{\Omega}{\pi\gamma}
 (1+3t^2)^{1/4} T_t,\qquad
 T_t=\int_0^\pi(1+t\cos v)^{-1/2}dv . \tag{3}
\]
For \(r\to\infty\) a more precise form is \(\pi\gamma N_r(K)/\omega=r+\log16+o(1)\).

Conversely prescribe \(r\to\infty,\ r=o(n)\). Write \(K_{a,n}(r)\) for the affine resonance level, \(M_n(r)\) for the maximum at that ratio with the resonance adjoined, and \(\gamma_a=\gamma(K_{a,n}(r))\). These levels exist, tend to \(K_*\), and
\[
 \begin{aligned}
 \gamma_a&\sim\Omega r/(\pi n),\qquad
 \log\frac{K_{a,n+1}(r)}{K_{a,n}(r)}\sim 15\,\gamma_a^4/n,\\
 \boxed{\displaystyle
 \log\frac{M_n(r)}{K_{a,n}(r)}
        \sim\frac{507}{320}\,\frac{\gamma_a^8}{n}.} \tag{4}
 \end{aligned}
\]
The adjacent log gap for \(M_n(r)\) therefore has the same leading term as for \(K_{a,n}(r)\). For bounded \(r\) the corresponding asymptotics use [the tilt-dependent coefficient](RATIO_THRESHOLDS.md). The [algebra checks](verify_ratio_interlacing.py) include the constants.

## 1. Phase and normalization on every high affine resonance

Use unit left slope, so the left volume coordinate starts at \(x=0\). If we began in the normalized interval \([-1,1]\), this change replaces the old \(x,Q\) by \((x+1)/k_L,\ Q/k_L^2\), respectively. The new right slope is \(e^r\), and the derivatives \(G'''/G\) acquire the factor \(k_L^3\). The variable \(s\) of [the sign calculation](AFFINE_SIGN.md#2-a-cubic-integral-in-the-symmetric-coordinate) is unchanged. Write \(b=b_n(t)\) for the affine coefficient **before** rescaling. Put
\[
   2S=T_t/\sqrt b,\qquad
   \omega_b=\sqrt{\Omega^2-35b/6}.
\]
We work along arbitrary affine resonances with \(b\to0\), so \(S\to\infty,\ n\to\infty\). The latter follows also from \(b_n(t)\ge b_n(0)>0\) at fixed order. Normalize the linear mode by \(w(0)=1\) in this volume gauge and write \(\mathcal Y=Q^{7/4}w\). It solves
\[
 \mathcal Y''+\big(\omega_b^2-\tfrac{35}4 z^2\big)\mathcal Y=0,\qquad
 \mathcal Y\sim(s/2)^{7/2}\quad(s\downarrow0), \tag{5}
\]
with \(z\) from (4) of [AFFINE_SIGN.md](AFFINE_SIGN.md), positive on \((0,S)\). In particular \(z\le1/s\) there by \(z'\le-z^2\). On fixed bounded subintervals from zero we have \(z=1/s+O(b s)\), since \((1/z)'=\sqrt{1+2b/z^2+d^2/z^4}\) with \(|d|\le b\). This follows by integrating while \(1/z\le2s\), which the estimate preserves for small \(b\). Thus on each fixed interval \(\mathcal Y,\mathcal Y'\) tend to the regular solution and derivative for \(b=0,\ z=1/s\). At zero use the integral equation obtained by factoring \(s^{7/2}\) as in [the endpoint estimates for the modes](RATIO_THRESHOLDS.md#2-the-mode-and-its-variation-at-fixed-ratio). Its nonsingular coefficient changes by \(O(b)\) on that interval.

On \(1\le s\le S\), remove the free rotation of frequency \(\omega_b\) from \((\mathcal Y,\mathcal Y'/\omega_b)\). The new coefficient is bounded by \(C/s^2\). Hence the pair has norm bounded above and below, and in the rotating frame changes by \(O(1/L)\) on \([L,S]\), uniformly for \(L\ge1\). It follows that for a real constant \(\theta_*\) and \(C_Y>0\), independent of tilt and order,
\[
      2\omega_b S=n\pi+\theta_*+o(1),\qquad
      \frac1n\int_0^{2S}\mathcal Y^2\,ds\ \longrightarrow\ C_Y . \tag{6}
\]
Indeed lift the angle of \(\mathcal Y-i\mathcal Y'/\omega_b\) from \(-\pi/2\) at zero. At \(S\) its value is \(n\pi/2\), by midpoint parity and positive angle crossings at each zero. The correction to \(\omega_b s\) at \(L\) tends at fixed \(L\) to that of the limiting solution, whose correction has a limit as \(L\to\infty\) by the same integrable bound. This proves the first formula. For the second, use the same rotation approximation on \([L,S]\), integrate the square of the first component, and reflect. Its limiting mean square is half the squared limiting norm, which is positive by the inverse propagator bound.

### The universal first variation

Let \(\dot W_i\) be the derivative of \(G'''/G\) at the left axis in unit left-slope normalization, for a fixed-ratio deformation on the additional sheet. Denote by \(\sigma\) the common relative derivative of the two slopes in the **fixed interval** normalization. With \(m=(1-b)/3,\ a=bt\), set
\[
 B_*=\frac1{\sqrt2}\left(m-a+(-1)^{n+1}(m+a)e^{-r/2}\right).
\]
Then uniformly as \(b\to0\),
\[
  \sigma=(\mathcal C+o(1))\,\frac{B_*\,\dot W_i}{n},\qquad
  \mathcal C=\frac{6\mathcal A}{5\Omega^{10}},\qquad
  \mathcal A=\frac{1300\sqrt2}{3\sqrt3\,\pi}. \tag{7}
\]
This includes the exact zero when \(B_*=0\). To see it, apply (7) of [the exact variation](AFFINE_SIGN.md#3-removing-the-singular-terms-from-the-weight). In that quotient use \(\dot W_i\mathcal Y\) for the varied mode and the displayed \(B_*\) for the left coefficient. Indeed \(Y\) there changes by \(k_L^{-1/2}\) in unit slope normalization, while the coefficient of \(s^{-1/2}\) in the parity projection of \(G/Q^{1/4}\) changes by \(k_L^{1/2}\), leaving the quotient unchanged. A varying axis normalization adds no term to \(\dot W_i\) at the affine base, where the original mode vanishes. By linearity the formula extends at \(\dot W_i=0\).

In the notation of (6)–(7) of that proof, \(D\to25/27\) since \(A\to1/3,\ I\to1/27\) by the affine formulas. The numerator
\(\int_0^{2S}\mathcal W\mathcal Y^3\,ds\) also tends to a universal finite limit. Both factors have matching parity about \(S\). On the left half, \(f\sim s^{-1/2}\) in the normalization of that proof, and \(f\to s^{-1/2}, f'\to-\tfrac12 s^{-3/2}\) locally for \(s>0\) by (6) there and \(z=1/s+O(bs)\). In detail \(f'/f=-1/(2s)+O(bs)\) near zero, uniformly on any fixed initial interval as \(b\to0\). The coefficient pair \(C_1,C_2\) tends to \(65,0\), and the product with \(\mathcal Y^3\) is uniformly integrable near zero by (5). On the tail use \(H\ge z^2+|d|\) by \(b\ge|d|\), so \(zf\le-2f'\) and \(|\mathcal W|\le C(-f')\). Consequently the tail from \(L\) to \(S\) has absolute integral at most \(C f(L)\) by (6) and its proof. The limit superior is \(O(L^{-1/2})\). These convergences and the denominator in (6) prove (7) with a universal coefficient.

To evaluate it, take odd \(n\), \(t=0\) and the unit transverse derivative in the chart of [HIGH_ORDERS, (22)](HIGH_ORDERS.md#4-the-transverse-curvature). This deformation has zero ratio by reflection. In the original interval its log variation is \(\eta_l+\mathrm{constant}\), \(l=n+3\) even and \(\eta_l=\sqrt{2l+1}\,P_l\). Thus
\[
  \dot W_i=(2b)^3\eta_l'''(-1)
     \sim-\Omega^6\sqrt{2l}/6,\qquad
  B_*\to\sqrt2/3
\]
by the endpoint derivative of the Legendre polynomial. Its \(\log K\) derivative is asymptotic to \(\mathcal A l^{-9/2}\), and the slope factor \(b\,\partial_b\log K_{\rm aff}\sim-15 b^2/2\), with \(b\sim\Omega^2/l^2\). Equating the two expressions using (3) of [the sign proof](AFFINE_SIGN.md#1-the-fourth-primitive-with-fixed-boundary-data) gives exactly (7).

## 2. Spacing of the affine resonances

Let \(\mathfrak b(\gamma,r)\) be the unique admissible positive \(b\) of the affine profile at given \(K,r\), without prescribing resonance. The formula for \(K_{\rm aff}\) is strictly decreasing from \(K_*\) to zero in \(b\) for each \(t\). Its expansion at \(b=0\) gives
\[
 \mathfrak b=\frac{\gamma^2}{\sqrt{1+3t^2}}\,(1+O(\gamma^2)),
 \qquad
 \gamma\,\partial_\gamma\log\mathfrak b=2+O(\gamma^2),
 \qquad
 |\partial_r\log\mathfrak b|\lesssim e^{-r}. \tag{8}
\]
Indeed \(\log(K_*/K_{\rm aff})=(15/4)(1+3t^2)b^2+O(b^3)\) while \(\log(K_*/K)=(15/4)\gamma^4+O(\gamma^6)\). Divide by \(\gamma^4\) and solve analytically for \(b/\gamma^2\) near its positive limiting value. The estimates hold with bounded analytic coefficients in \(t\) up to both limiting tilts, since \(|t_r|\lesssim e^{-r}\).

Write \(F(\gamma,r)=\omega_{\mathfrak b}T_t/\sqrt{\mathfrak b}\). At affine resonances near the upper bound (6) reads
\[
                   F(\gamma,r)=n\pi+\theta_*+o(1).
\]
As \(r\to\infty\), \(T_t\sim r/\sqrt2\) and \(dT_t/dr\to1/\sqrt2\). In fact substituting \(u=\tan(v/2)\) gives
\[
 T_t=\frac2{\sqrt{1-t}}
       \int_0^\infty\frac{du}{\sqrt{1+u^2}\sqrt{e^{-r}+u^2}}.
\]
The derivative of the integral tends to \(1/2\) by rescaling \(u=e^{-r/2}v\) after differentiating, and integrating the limit \(\tfrac12(1+v^2)^{-3/2}\) by dominated convergence. Thus the integral is asymptotic to \(r/2\), and the prefactor has exponentially small derivative. By (8), uniformly as \(\gamma\to0,\ r\to\infty\),
\[
 F\sim\Omega r/\gamma,\qquad
 F_r\sim\Omega/\gamma,\qquad F_\gamma\sim-\Omega r/\gamma^2 . \tag{9}
\]
In particular on the resonant curve \(n\gamma\to\infty\) is equivalent to \(r\to\infty\) as \(\gamma\to0\). At fixed \(K\) subtract (6) for consecutive resonances and use the mean value theorem in \(r\). This proves the first row of (2).

At prescribed \(r\to\infty,\ r=o(n)\), the Dirichlet bound \(E_n(t)\ge35/6+\pi^2(n+1)^2/T_t^2\) gives \(b_n(t)\to0\). Thus the affine point is admissible and \(K_{a,n}(r)\to K_*\). By (6), (9), \(\gamma_a\sim\Omega r/(\pi n)\), also for the next order. Subtracting (6) now with \(r\) fixed gives
\(\gamma(K_{a,n+1}(r))-\gamma_a\sim-\gamma_a/n\).
The middle formula in (4) follows by \(d\log K/d\gamma\sim-15\gamma^3\).

## 3. The one-sided extremum at fixed \(K\)

Take \(\gamma\to0,\ n\gamma\to\infty\). In the [one-sided chart](NEAR_EXTREMAL.md#4-one-long-side) around \(\mu=\nu=0\), the positive log ratio on the order circle is a function of the left-axis parameter
\[
              \nu=(F_i-\log m_{\rm up})/\gamma^{3/2}.
\]
Here \(F_i\) is the axis value of \(\log G\), and \(\mu\) is determined by the scalar matching equation. Use subscripts \(a,\max\) for the affine point and the maximum of the ratio. Both \(\nu_a,\nu_{\max}\) tend to zero by [the one-sided slope limit (3)](EXTREMAL_SLOPES.md#1-one-long-side), and throughout the shrinking interval between them
\[
 r_{\nu\nu}\longrightarrow -4 C_0/15,
             \qquad C_0=3\Omega/\pi . \tag{10}
\]
For the value of \(C_0=3\Omega^2 A_0^2\) of [the end analysis](NEAR_EXTREMAL_LIMIT.md#the-limit-and-its-regularity-in-the-axis-parameters), the regular oscillator there is
\(Y(s)=\pi^{-1}\int_0^\pi e^{i\Omega s\cos v}\,dv\),
by its equation and initial data. Thus
\[
 \sqrt{s/2}\,Y(s)=(\pi\Omega)^{-1/2}
              \cos(\Omega s-\pi/4)+o(1).
\]
Indeed the part away from endpoints with a smooth cutoff is \(O(s^{-1})\) by one integration by parts. Near zero use \(u=2\sin(v/2)\), so the phase is \(\Omega s(1-u^2/2)\) and the amplitude is smooth with value one. Rescale by \(\sqrt{\Omega s}\). The tail beyond \(L\) in this variable is \(O(1/L)\) by integration by parts, uniformly by bounded sup norm and total variation of the rescaled amplitude. The remaining integral tends as \(L\to\infty\) to \(\int_0^\infty e^{-ix^2/2}dx=\sqrt{\pi/2}\,e^{-i\pi/4}\) by the Gaussian integral with positive damping tending to zero and the same tail estimate. The other endpoint gives the conjugate term. This verifies the constant in (10).

We also use
\[
         \frac{d r_{a,n}}{d\gamma}\sim \frac{\pi n}{\Omega} . \tag{11}
\]
Here one needs a derivative, which does not follow merely by differentiating the error in (6). Instead apply the [complex parameter argument for (15)](EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime). That argument gives uniform bounded holomorphic extensions of
\[
      r-\pi(n+1)\gamma/\omega
\]
in the tangential coordinate and \(\chi=\gamma/d\) about 1, with \(d\) the real base value. It applies on the whole small arc near the affine vertex. The affine point is selected on that arc by
\[
       \lambda_i=G_{xx}(0)/(m_{\rm up}d^{3/2})=0
\]
in unit left-slope coordinates. This function is uniformly holomorphic there, by regular germ dependence and the general-scale bounds with powers of \(d\) in the axis parameters. Explicitly the homogeneous input has \(G_{xx}(0)=0\), and the perturbed axis values differ by \(O(d^{3/2})\), so the analytic germ formula gives this bound also for the numerator on the complex neighborhoods. At \(\chi=1\) its tangential derivative tends to \(\Omega^4/2\) by [the initial-value mode estimate](NEAR_EXTREMAL_LIMIT.md#the-transported-mode-at-a-fixed-positive-time), using \(\nu\) as tangential coordinate and bounded \(\mu_\nu\). Hence this additional equation has a uniform implicit inverse there. Substitution of its solution into the offset above gives \(O(1/d)\) for the derivative of the offset in \(\gamma\), proving (11) since \(n\gamma\to\infty\).

To relate (7) to \(r_\nu\) at fixed \(K\), compute the transverse derivative with the same \(\dot W_i=\partial_\nu W_i\) as on this arc, while holding the ratio fixed. Indeed the two directions differ by a vector tangent to the affine curve, which has zero derivative of \(W_i\). The coordinates \(r,W_i\) are regular by [local completeness](BIFURCATION.md) and the positive change of axis scale. Using \(3Q_x W+10G_{xx}=0\) at the axis and the derivative of \(\lambda_i\) just established gives
\[
   \partial_\nu W_i\sim-\tfrac59\Omega^4\gamma^{3/2},
   \qquad B_*\longrightarrow 1/(3\sqrt2).
\]
The second assertion uses \(r_{a,n}\to\infty\). By the chain rule and (3) of [the sign theorem](AFFINE_SIGN.md#1-the-fourth-primitive-with-fixed-boundary-data) we obtain
\[
 \begin{aligned}
 r_\nu(\nu_a)
   &=-\sigma\,(b\,\partial_b\log K_{\rm aff})\,
                         \frac{d r_{a,n}/d\gamma}{d\log K/d\gamma}\\
   &\sim \frac{\pi\mathcal A}{9\sqrt2\,\Omega^7}\gamma^{5/2}
        =\frac{13\sqrt{10}}{100}\gamma^{5/2}. \tag{12}
 \end{aligned}
\]
Here \(b\,\partial_b\log K_{\rm aff}\sim-15\gamma^4/2\) by (8) and the analytic expansion preceding it, and \(\sigma\) in the first line is (7) for the indicated fixed-ratio variation. Using (10), (12) and \(r_\nu(\nu_{\max})=0\), the gain in the ratio is asymptotic to \(15 r_\nu(\nu_a)^2/(8C_0)\). This proves the second row in (2).

Now fix \(r\to\infty,\ r=o(n)\). At \(\gamma=\gamma_a\) the maximum ratio exceeds \(r\) by the amount in (2). Decreasing \(\gamma\) reaches equality at the unique maximum level for this prescribed ratio by [the strict monotonicity and slice theorem](EXTREMAL_SLOPES.md#6-varying-k-at-a-prescribed-ratio). This happens before \(\gamma_a/2\) is reached, by the leading one-sided asymptotic \(r_{\max,n}\sim\pi n\gamma/\Omega\). Throughout that interval \(d r_{\max,n}/d\gamma\sim\pi n/\Omega\) uniformly by (15) of the slope theorem. Thus
\[
 \gamma_a-\gamma(M_n(r))
     \sim \frac{\Omega}{\pi n}
             \frac{169\sqrt{30}\,\pi}{16000}\gamma_a^5 .
\]
The derivative of \(\log K\) gives the last formula of (4).

## 4. Interlacing and the least feasible order

If (1) failed arbitrarily near the upper bound, take a sequence of failures with \(K\uparrow K_*\). Then \(n\to\infty\) by the fixed-order gaps, and \(K\le M_n<K_{n+1}\) by [the high-order maxima and adjacent gaps](HIGH_ORDERS.md#order-ranges). For \(n\gamma\to\infty\), (2) excludes a failure since \(\gamma^5=o(\gamma)\). After subselection the only remaining case is \(n\gamma\) bounded. In that case \(r=r_{\max,n}(K)\) remains bounded by [the bounded-deficit ratio limits](EXTREMAL_SLOPES.md#5-all-orders-sufficiently-near-the-upper-bound), including the single point at the top. By strict monotonicity the level is \(K=M_n(r)\). For bounded \(r\),
\[
             M_n(r)<K_{a,n+1}(r)
\]
for large orders by [the bounded-ratio gain and spacing](RATIO_THRESHOLDS.md), since the log gain is \(O(n^{-9})\) and the next log gap is bounded below by a positive multiple of \(n^{-5}\). The next affine level decreases strictly in \(r\). Hence \(r<r_{a,n+1}(K)\), proving (1) in all cases.

The order spaces represented at \(K\) with their resonances adjoined form a tail by the high-order maxima. Their maximum ratios increase strictly by (1) and tend to infinity by [the interior ratio theorem](FIXED_K_TAIL.md) at this fixed \(K\). Thus any prescribed finite \(r\), with no uniform bound required, first occurs at a least compactified order. All higher orders satisfy \(K<K_n\) and \(r<r_{a,n}\), giving exactly two non-affine points of opposite signs by [the signed counts](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip). If the least compactified order gives only an affine point, omit that order. This proves the unbroken tail assertion for non-affine profiles.

For bounded \(r\), (3) follows directly from [the bounded-ratio count](RATIO_THRESHOLDS.md#6-counts-and-first-order-at-fixed-ratio) and \(\log(K_*/K)\sim15\gamma^4/4\). If \(r\to\infty\), then \(N_r\gamma\to\infty\) by the bounded-deficit ratio limits. The order preceding \(N_r\) also has \((N_r-1)\gamma\to\infty\), so it has \(K<K_{N_r-1}\). By (2) its maximum ratio is attained at a non-affine profile. Consequently
\[
             r_{\max,N_r-1}(K)<r\le r_{\max,N_r}(K).
\]
The expansion \(r_{\max,n}=\pi(n+1)\gamma/\omega-\log16+o(1)\) in [the long regime](EXTREMAL_SLOPES.md) gives the stated additive asymptotic. It implies (3) using \(T_t\sim r/\sqrt2\) and \(|t|\to1\). This covers all relative rates by subsequences. It does not give an explicit lower cutoff in \(K\).
