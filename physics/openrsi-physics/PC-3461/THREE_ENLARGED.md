# Capture from two volume bounds at order three

Take \(\Lambda=-1,\ c=1\), ordered axes, \(x\in[-1,1]\),
\(l=6,\ \lambda=42,\ b=5/59,\ m=18/59,\ \alpha=2(1-m),\
\beta=2(1-2m),\ K_3=m^3\alpha^2\beta\). Write
\[
 E=(G/m-1)/b,\quad \sigma^2=\langle E\rangle_x+r,\quad
 k=\log(K/K_3),\qquad 0\le r\le10^{-4}.
\]
Subscript \(x\) denotes the volume measure \(dx/2\).

**Capture theorem.** Every regular order-three profile, including
affine resonances, satisfying
\[
          k\ge-r b^2,\qquad \sigma\le .055,\qquad \|E\|_{2,x}\le.045
\]
lies in the [attached disk](THREE_PATH.md). The proof needs no
estimate of the individual mode coefficients in the volume coordinate.

**Global consequence.** At \(r=10^{-4}\), the
[volume confinement theorem](THREE_VOLUME.md) gives both size
bounds on the entire superlevel. Thus the attached disk exhausts
that superlevel, and its angular and slope-ratio counts apply to
all order-three profiles there. In particular the unique maximizing
profile has negative sign and \(M_3=C_3\). This leaves the topology
below \(K_3\exp(-10^{-4}b^2)\) undetermined by this argument.

**Enlarged chart.** In the normalized phase parameters \(s,Z\) of
the attached disk, \(\Gamma=k/b^2\) extends holomorphically to
\(\rho=(|s|^2+|Z|^2)^{1/2}<R=.056\) with \(|\Gamma|<120R^2\).
The real capture proof ends with \(\rho<.049\). On the annulus
\(.022\le\rho\le.049\) the angular value is below the cutoff.

## 1. Centering and the spectral correction

Use [the projected equations and iteration](PHASE_CHART.md#1-variables-and-projected-equations)
with \(F=\log(1+bE)/b,\ U=\log(G^2P/(m^3\alpha))/b,\ \kappa=k/b\),
\(v_s=U-3F,\ j_s=3F-2U+\kappa\). Unmarked norms use \(dX/2\),
\(X=-\cos\theta,\ d=1-X^2,\ t=dx/dX,\ g=t_\theta/t,\ h=1-\delta\).
Set \(w=4\sqrt d/\pi,\ p=\sqrt3 X,\ \eta=\sqrt{13}P_6(X)\).
Write \(s=\langle pF\rangle,\ Z=\langle\eta F\rangle\), and
\(F_\perp\) for the projection off degrees \(0,1,l\).

The norm factors below use [the simultaneous bounds](FIVE_ENLARGED.md#1-the-bounds-for-one-iteration)
with one more row \(P_*\) for \(\|F_\perp\|_2\). Every number
multiplies \(R\). The potential bound \(V_*\) is derived. Include
also the condition that the norm of the pair of input moments of
\(F\) be less than \(R\) on the complex ball. On each iteration
the output moments are the prescribed parameters.

| Quantity | Symbol | Complex ball | Real start |
|---|---|---:|---:|
| \(\|F\|_2,\ \|F_\theta\|_2/l\) | \(F_2,F_a\) | 1.272, 1.144 | 1.6, 3.7 |
| \(\|F\|_\infty/\sqrt l\) | \(F_m\) | 2.843 | 110 |
| \(\|U\|_2,\ \|U\|_\infty/\sqrt l\) | \(U_2,U_m\) | 3.127, 3.943 | 7.8, 27 |
| \(\|\sqrt d U_\theta\|_\infty\) | \(U_z\) | 11.228 | 21 |
| \(\|v_s\|_2,\ \|j_s\|_2\) | \(v_2,j_2\) | 3.446, 4.409 | 4.3, 9.4 |
| \(\|g\|_\infty,\ \|g/\sqrt d\|_2\) | \(g_m,g_d\) | 1.005, .711 | 2.2, 1.56 |
| \(|\kappa|,\ \|V\|_2\) | \(\kappa_m,V_*\) | .508, 7.266 | .04, 13.5 |
| \(|\delta|\) | \(\Delta\) | .276 | 1 |
| \(\|v_s\|_\infty/\sqrt l,\ \|j_s\|_\infty/\sqrt l\) | \(v_m,j_m\) | 6.907, 8.236 | 380, 380 |
| \(\|g\|_2,\ \|U_\theta\|_2\) | \(g_2,U_a\) | .616, 7.145 | 1.36, 35 |
| \(|\langle F\rangle|,\ \|F_\perp\|_2\) | \(C_m,P_*\) | .53, .579 | 1.6, 1.6 |

Use the [centered phase input](LOW_EVEN.md#2-a-centered-phase-chart)
\[
 \widetilde a=(1-b)(E-\langle w E\rangle)/h+\langle w g^2\rangle,
 \qquad E=(e^{bF}-1)/b.
\]
This agrees with \(a\) on actual solutions and at fixed points by
the unchanged constant equation. Put
\[
 h_*=(1-\Delta R)^{-1},\quad M_f=b F_m\sqrt l R,\quad
 e_f=(1-M_f/3)^{-1}.
\]
Use \(y=1\) for the complex chart or a bound on \(\rho/R\) for
a real fixed point. Since the centering map has norm at most
\(1.05\) and kills constants, an upper bound for
\(\|\widetilde a\|_2/R\) is
\[
 a_*=1.05(1-b)h_*
 \left[\sqrt{P_*^2+y^2}+b e_f F_2F_m\sqrt l R/2\right]
                   +1.28g_m g_2R .
\]
In the \(g\) update use \(a_*+g_m g_2 R\) with the three
inverse factors \(\sqrt{2/3},1/\sqrt3,1/2\) as before.
The potential estimate is \(35a_*/6+35g_m g_2R/4\).

For the [simple eigenvalue test](PHASE_CHART.md#2-the-simple-eigenvalue)
keep \(S<.84,\ K_3'<1.283\) from the earlier chart. In gap-scaled
coordinates the coupling to the reference mode now satisfies
\[
 \sum_{i\ne3}\frac{|\langle V e_3 e_i\rangle|^2}{|E_i-E_3|}
 \le \frac{\|Ve_3\|_2^2}{12}\le\frac14\|V\|_2^2 .
\]
Here \(E_i\) denotes the spectral energy. The smallest gap is 12,
the first inequality uses Bessel and the second uses the
[reference basis bound](verify_basis_norms.py) \(\sup e_3^2<3\).
Estimate the scalar equation on \(|\tau|=12(1-\nu)\) by
\[
 \tau_*=1.283V_*+\frac{V_*^2 R}{4(\nu-.84 V_*R)},\qquad
 |\tau|\le\tau_* R,\quad
 |\delta^+|/R\le\tau_*/(\lambda-8/3-\tau_*R).
\]
With \(\nu=.91\) on the complex ball and \(\nu=.84\) in the real
estimates, the denominators are positive and
\(\tau_* R<12(1-\nu)\). For a real profile these estimates persist
on the segment of potential multiples from zero. Thus the unique
root on the larger contour has the correct index, and agrees with
the root for the smaller contour once the complex ball bounds hold.

## 2. Retaining cancellation between the two fluxes

Write \(R_s(q)=(\exp(bq)-1-bq)/b^2\), and use the scaled sources
\[
 \begin{aligned}
 N&=2mR_s(F)+\alpha R_s(v_s),\\
 B&=N+4mR_s(F)+\beta R_s(j_s),\\
 D&=2\delta U/h+gU_\theta-B/h,\qquad
 J=N/h-\lambda\delta F/h-gF_\theta .
 \end{aligned}
\]
Use the estimates \(N_2,B_1,B_2\) of
[the enlarged chart](FIVE_ENLARGED.md#1-the-bounds-for-one-iteration)
for \(\|N\|_2/\sqrt l,\ \|D\|_1,\ \|D\|_2/\sqrt l\) in units of
\(R^2\), and \(N_1=e_*[(2/3)F_2^2+\alpha v_2^2]/2\)
for \(\|N\|_1/R^2\). Here
\(e_*=(1-b\sqrt l R\max(F_m,v_m,j_m)/3)^{-1}\) on the complex ball.
The same norms and scaling are used below.

For \(i\ge2,\ i\ne l\) put
\[
 \mu_i=i(i+1),\quad R_i=(\lambda-\mu_i)^{-1},\quad
 T_i=\frac{(\lambda-2)R_i}{\mu_i-2},\quad r_0=\alpha/[b(\lambda-2)]=.41,
 \qquad A_{q,i}=3r_0T_i-q/(\mu_i-2).
\]
The [original norms](THREE_PATH.md#1-complex-chart) for these
multipliers still apply. Also for \(C_i=r_0T_i-R_i\) we have

| Multiplier | \(L^1\to L^2\) and \(L^2\to L^\infty\) bound |
|---|---:|
| \(C_i\) | .349 |
| \(A_{1,i}-3R_i\) | .826 |
| \(A_{2,i}-3R_i\) | 1.079 |

Indeed square each entry and sum with weights \(2i+1\) through
\(N_0=512\). For the rest use \(3/i^2,9/i^2,9/i^2\), respectively,
from \(|R_i|\le2/i^2,\ |T_i|\le140/i^4\). For a tail bound
\(c/i^2\) the additional squared norm is at most
\(3c^2/(2N_0^2)\). We also check
\(\sup_i\sqrt{\mu_i}|C_i|<.38\).

In the update
\[
 (F_\perp^+)_i=(r_0/h)T_i D_i+R_i J_i
\]
the source \(N/h\) consequently has multiplier
\(-C_i-r_0\delta T_i/h\). The bounds .349 and .38 for the
first term are less than \(r_0\cdot.900\) and
\(r_0\cdot.681+.11\), respectively. The remaining part of \(J\)
only needs \(\|F_\perp\|_2\) in its shift term. Put
\[
 J_0=h_*\lambda\Delta P_*/l+g_m F_a,\qquad r_*=r_0 h_*.
\]
Thus for the complex ball the bounds on
\(\|F_\perp^+\|_2,\ \|F_\perp^+\|_\infty/\sqrt l,\
\|(F_\perp^+)_\theta\|_2/l\), in units \(R^2\), are
\[
 f_2=.900 r_*B_1+J_0/2,\quad
 f_m=.900 r_*B_2+1.2J_0,\quad
 f_a=(.681 r_*B_2+.11h_*N_2)/\sqrt l+.55J_0 .
\]
Here \(B_i\) are the separate triangle bounds on the summands
in \(D\), including the \(h_* N_i\) allowance for \(N/h\).

For \(3F^+-qU^+\) on the same degrees, \(q=1,2\), the multiplier
of \(N/h\) is \(-A_{q,i}+3R_i-3r_0\delta T_i/h\).
With \((m_1,m_2)=(.638,.693),\
(d_1,d_2)=(.826-.638,1.079-.693)\) and
\(M_q=m_q+3r_0\Delta R h_*\cdot.900\), the factors bounding
the \(L^2\) and scaled sup norms are
\[
 P_q=M_q B_1+d_q h_* N_1+1.5 J_0,\qquad
 P'_q=M_q B_2+d_q h_* N_2+3.6 J_0 .
\]
This accounts only once for the common source in the two fluxes.

Use [the remaining output formulas](FIVE_ENLARGED.md#2-simultaneous-estimates-for-the-four-complementary-inverses)
with the order-three constants from [the attached disk](THREE_PATH.md).
Specifically the \(U\) inverse factors remain .674 and .62.
The bound for the constant of \(F^+\), divided by \(R^2\), is
\[
 c_f=\frac{3y}{l^2\sqrt{13}R}+
 \frac{\Delta/R+1.28(1+\Delta R)g_2^2}{1-b}
 +.29 f_2+1.28 e_f b F_2^2/2 .
\]
The low-mode error of \(U^+\) has factor
\(u_e=(b/\alpha)[2N_1+(1+\Delta R)g_m F_a l]\).
Use \(P_q,P'_q\) above, keeping the degree-\(l\) term separate as in
that proof. The additional row \(P_*\) takes the output \(f_2R\).
With \(t_m=(1-\pi g_m R)^{-1},\ t_d=g_2 t_m/\sqrt2\)
we obtain
\[
 |\Gamma^+|/R^2\le 7.51(c_f+t_d F_2+t_m e_*b F_2^2/2)
              +t_m e_*(3F_2^2+2v_2^2+j_2^2)/2 <120 .
\]
Every output factor is strictly less than the corresponding complex
input factor. For parameters in any smaller ball the prescribed
pair of moments is also strictly interior. The holomorphic fixed
point argument therefore applies. The small real solutions from
local bifurcation solve the centered equations, and their parameter
map is locally invertible as in [the order-three chart](THREE_PATH.md).
The identity theorem gives agreement on the whole overlap, and the
same continuation of the omitted equations on this larger ball.

## 3. Real bounds and conversion of the volume norm

Write \(f=bF,\ u=bU,\ v=bv_s,\ j=bj_s,\ e=bE,\ T=\langle e\rangle_x\)
and \(c_b=(5+4b)/((2+b)(1+2b))\). The zero-shift zero-mean case is
the homogeneous seed by equality in the entropy identity.
For the other cases repeat the [shifted mean argument](FIVE_ENLARGED.md#3-initial-estimates-for-real-candidates)
with \(s_0=.055,\ t_0=.89,\ 2<c_b<2.2\). Then
\(\sigma^2\ge(1-1/(3c_b))r,\ |T|\le b\sigma^2\).
The shift charge satisfies \(b r/\sigma<.001\). The integrated
estimates in that argument hold, replacing the first flux constant
5.13 by 5.22 since \(2.5(2+b)<5.22\). In particular
\[
 \|f\|_{2,x}^2\le c_b b^2\sigma^2,\quad
 (\|v\|_{2,x},\|j\|_{2,x},\|u\|_{2,x})\le(4,8.8,7.3)b\sigma,\quad
 \langle N\rangle_x\le5.22\sigma^2,\quad\langle B\rangle_x\le6\sigma^2 .
\]
By [the volume kernel comparison](FIVE_JACOBI.md#3-projection-with-the-volume-measure)
the relative errors for \(Q/(b(1-x^2)),h,ht\) are below
\[
 (1-b)\left[s_0+\sqrt{4c_b(1/12+.4bs_0)}\right]\sigma<.90\sigma.
\]
Hence \(Q/(b(1-x^2)),h>.95\) and \(t_0<t<1/t_0\).

Let \(M=\max(\|f\|_\infty,\|v\|_\infty,\|j\|_\infty)\).
The [endpoint estimate](ELEVEN_CAPTURE.md#2-uniform-control-of-the-exponential-remainders)
gives a nonlinear cost at most
\[
 \frac{12b\sigma^2}{.95}\big[1+\log(2/(b\sigma)^2)+M\big]
 <(.77+.06M)\sigma,
\]
since \(2/(bs_0)^2<\exp(12)\) and the bound divided by \(\sigma\)
increases up to \(s_0\). Using \(1.49^2>c_b\), the same linear terms
and means yield
\[
 \|f\|_\infty\le(20.8+.06M)\sigma,\qquad
 \|u\|_\infty\le(5.1+.06M)\sigma,\qquad M\le(72.7+.3M)\sigma.
\]
Thus \(M<4.25,\ \|f\|_\infty<1.18,\ \|u\|_\infty<.305\)
and \(1+e>.30,\ \exp(u)<1.45\).
Use \(A=1.45\) in [the mean-square calculation](FIVE_JACOBI.md#1-variables-and-preliminary-estimates)
to get \(\langle e^2\rangle_x\le3.41 b^2\sigma^2\).
The two-ended estimates, potential and flux bounds of
[the earlier capture](THREE_PATH.md#2-capture-for-small-means)
now apply with
\[
 A_0=\sqrt{(1-b)^2\cdot3.41+.90^2+2\cdot .90s_0}/.95,\qquad
 W=A_0/t_0^{3/2}.
\]
These give the real starting column in §1, including
\(\|V\|_2\le(35/6)A_0\sigma/\sqrt{t_0}\).

On the same genuine profile repeat §§1–2 with four changes.

1. At every pass use
   \[
   y=\min\left(F_2,\frac{.045}{\sqrt{t_0} R(1-M_f/2)}\right).
   \]
   Indeed \(|bF|\le M_f<2\) implies
   \(|E|\ge(1-M_f/2)|F|\) by the quadratic upper bound on
   \(e^{-z}\) for \(z\ge0\). Then
   \(\rho\le\|F\|_2\le\|E\|_{2,x}/[\sqrt{t_0}(1-M_f/2)]\).
   Initially \(y\) may exceed one. These updates only estimate an
   existing solution, without assuming it is part of the chart.
2. Cap \(e_*\) at 9, using 9 alone if the geometric estimate is
   unavailable. This follows from
   \(2(\exp(4.25)-1-4.25)<9(4.25)^2\) and the power series.
   Also bound \(a_*\) above by
   \(h_*\sqrt{[(1-b)^2\,3.41(s_0/R)^2+\Delta^2+2\Delta s_0^2/R]/t_0}\)
   using \(|T|\le b\sigma^2\).
3. Use the smaller of the source estimates and
   [the real mass estimates](FIVE_ENLARGED.md#4-repeated-estimates-for-the-same-real-profile)
   with \(5.22\) and \(6\) for the mass constants. For \(N_1\)
   take also \(5.22(s_0/R)^2/t_0\), and for \(N_2\) use the square
   root of the product of the scaled sup and \(N_1\).
   To avoid any subtraction of mass estimates, handle the two
   fluxes by the ordinary triangle inequality. Add
   \(h_*N_2/\sqrt l\) to \(J_0\), use \(d_1=d_2=0\) and omit
   the \(.11 h_*N_2\) term in \(f_a\).
4. Keep the starting \(\kappa_m\) bound. In each row take the
   smaller of the previous and the updated upper bound.

After 24 passes the 19 factors are strictly inside their complex
bounds and \(\rho<.049\). The solution is therefore the unique
fixed point at these parameters.

## 4. Annulus

Use the exact homogeneous coefficients through degree 36 from
[the attached disk](THREE_PATH.md#3-curvature-exclusion-and-topology),
with \(A_i\) the sum of absolute coefficients at degree \(i\)
after normalization. The enlarged chart bound gives
\[
 120R^2+\sum_{i=1}^{36} A_i R^i<120 R^2+.082<.49,\qquad
 \sum_{i=3}^{36} A_i R^{i-3}<2 .
\]
The Schwarz remainder estimate on a line, with order 37,
therefore gives
\[
 \Gamma(s,Z)\le .304^2/48-4.26\rho^2+
       \sum_{i=3}^{36} A_i\rho^i+.49(\rho/R)^{37}
\]
by the same first- and second-degree estimates. The sum of terms
from degree 3 through 36 is also bounded by \(2\rho^3\). The right side
is convex in \(\rho^2\) and strictly below \(-10^{-4}\) at .022
and .049. Thus every candidate has \(\rho<.022\). The charts
agree here, proving membership in the earlier disk.

The [rational verifier](three_enlarged.py) requires python-flint
and enabled assertions. It checks the kernel constants, the chart,
the real estimates and the annulus. See the [replay](three_enlarged_replay.txt).
The [Lean annulus argument](lean/ThreeAnnulus.lean) derives the
Schwarz bound and exclusion from chart and polynomial assumptions.
The [peak](lean/ThreePeak.lean) and [upper connectivity](lean/ThreeTopology.lean)
arguments also have conditional Lean proofs. The analytic chart,
the volume capture and the numerical inputs remain external.

~~~sh
python3 -B three_enlarged.py
~~~
