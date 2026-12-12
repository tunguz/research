# The maximum at a prescribed slope ratio

Fix any finite \(R>0\). Keep the axes ordered and let \(\mathfrak r=\log(k_R/k_L)\) vary over \([-R,R]\), where \(k_R,k_L>0\) are the inward slopes of \(Q\). We refine the [fixed-ratio arc theorem](EXTREMAL_SLOPES.md#6-varying-k-at-a-prescribed-ratio). Write
\[
 \begin{aligned}
 l&=n+3,\qquad \lambda=l(l+1),\qquad b=10/(3\lambda-8),\qquad m_n=(1-b)/3,\\
 t&=-\tanh(\mathfrak r/2),\qquad
 D_t=\left(\pi^{-1}\int_0^\pi(1+t\cos v)^{-1/2}\,dv\right)^2,\\
 C(t)&=\frac{15}{4}D_t^2(1+3t^2),\qquad K_*=32/729.
 \end{aligned}
\]
Let \(K_{{\rm res},n}(t)\) be the value on the [affine resonance of tilt \(t\)](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant), and \(M_n(\mathfrak r)\) the highest level at the prescribed ratio with this resonance adjoined. Both are defined on the full specified range for large \(n\). Use
\[
 \mathcal A=\frac{1300\sqrt 2}{3\sqrt3\,\pi},\qquad
 Z_l(t)=\frac12\left(\frac{(-1)^l}{\sqrt{D_t(1+t)}}+
                          \frac{1}{\sqrt{D_t(1-t)}}\right).
\]

**Theorem.** There is a positive even analytic function \(\mathcal H(t)\) on \((-1,1)\), defined from the limiting Jacobi problem in Section 1 with \(\mathcal H(0)=320/\pi^2\), such that
\[
 \boxed{\displaystyle
 l^9\log\frac{M_n(\mathfrak r)}{K_{{\rm res},n}(t)}
  =\left(\frac{10}{3}\right)^2\,\frac{1}{2\mathcal H(t)}
       \left(\frac{2 C(t)\mathcal A}{25}\right)^2
               Z_l(t)^2\,(1+o(1)) .} \tag{1}
\]
The relative error tends to zero uniformly for bounded \(\mathfrak r\), including arbitrarily small nonzero ratios. When \(Z_l=0\), exactly at even \(n\) and zero ratio, the left side is exactly zero. At zero ratio and odd \(n\) the limit reduces to \(21125/108\).

For all sufficiently large \(n\) the maximal profile at the prescribed ratio is unique. It is non-affine except at even \(n\) and zero ratio. When non-affine it has
\[
       \operatorname{sgn} W(-1)=
       \begin{cases}
       -1 & n\ \text{odd},\\
       -\operatorname{sgn}\mathfrak r & n\ \text{even}.
       \end{cases}
\]
Moreover
\[
 \begin{aligned}
 \log(K_*/M_n(\mathfrak r))&=b^2 C(t)+O(l^{-6}),\\
 \log(M_{n+1}(\mathfrak r)/M_n(\mathfrak r))&\sim
                 \frac{400 C(t)}{9} l^{-5}. \tag{2}
 \end{aligned}
\]
In particular the maxima are eventually strictly increasing at a fixed ratio, uniformly on this range. Section 6 gives the exact counts, including the two signs, and the first feasible order asymptotic. The proof supplies no numerical onset index or classification for a ratio growing with \(n\).

The [symbolic companion](verify_ratio_thresholds.py) checks the angular normalization, spectral variation and homogeneous integrals. The argument has three ingredients. We use the fixed-ratio chart with a uniform nonzero second derivative at its affine point. For the first derivative we use the [spectral variation formula](ADS_PENCIL.md#4-a-test-on-infinitesimal-profile-variations) and the [sharp angular bound](ADS_ANGULAR.md). Its leading integral comes from both endpoints and is normalized by the [homogeneous first variation](HIGH_ORDERS.md#4-the-transverse-curvature).

## 1. Uniform coordinates at the affine resonance

In this note \(t\) always labels the ratio, including at non-affine profiles. At the affine point put
\[
 Q_0=\bar b(1-x^2)(1-tx),\qquad G_0=(1-\bar b)/3+\bar b\,t x,\qquad
 \bar b=b_n(t),\qquad \sigma=\bar b/D_t .
\]
Use the phase coordinate \(y=-\cos\theta\) of [PHASE_COORDINATES.md](PHASE_COORDINATES.md#1-the-phase-coordinate), \(x=X(y)\), \(j=X'\), \(A=1-y^2\). For this affine profile
\[
 Q_0(X)=\sigma A j^2,\qquad
 j(-1)=D_t(1+t),\quad j(1)=D_t(1-t).
 \tag{3}
\]
The endpoint values follow by differentiating the first equality. The phase map is independent of \(\bar b\) and analytic in \(t\) on fixed small complex neighborhoods of any compact subinterval of \((-1,1)\), with \(j,1/j\) uniformly bounded in any fixed smooth norm. This follows by the angular integral and inversion as in [the affine phase argument](BOUNDED_DEFICIT.md#local-continuation-at-an-affine-vertex). All analytic parameter estimates below are local on such neighborhoods, which can be shrunk finitely many times. Subscripts \(x,y,\theta\) denote the corresponding derivatives. When estimates on the \(x\) interval are extended to complex \(t\), use the affine path \(x=X(y)\) with \(y\) real, \(\partial_x=j^{-1}\partial_y,\ dx=j\,dy\). In norm estimates the measures use moduli, so the \(L^p\) norms in \(x\) and \(y\) are uniformly equivalent.

Here is the fixed-ratio version of [the implicit chart (27)](BOUNDED_DEFICIT.md#local-continuation-at-an-affine-vertex). Replace its last equation with
\[
         p(1)-p(-1)=\mathfrak r,\qquad p=\log j .
\]
For a general profile \(Q(X)=b(1+\xi/l)A j^2\), so this is precisely the required ratio. The same limiting linearized kernel argument holds, including at \(t=0\). With \(h,\xi\) fixed at zero, the linearized \(B\) is a cubic vanishing at both endpoints. Fixing the ratio fixes the tilt to first order, and \(T=\pi\) fixes the remaining scale by (25) of [the limiting oscillator proof](BOUNDED_DEFICIT.md#the-two-affine-endpoints). Thus \(\dot B=0\) and the same reconstruction gives zero kernel. The compactness of normalized variations and bounded implicit inverses in that proof apply without change, since the new scalar row is bounded linear in \(p\).

Use \(\eta(y)=\sqrt{2l+1}\,P_l(y)\) for the normalized Legendre polynomial, with averages in \(y\) denoted by \(\langle\,\cdot\,\rangle\). The signed transverse coordinate is
\[
       z=h-h_{A,l}(t,\xi),\qquad
       h=\left\langle\eta\sqrt j\,F\right\rangle,\qquad
       F(y)=b^{-1}\log(G(X(y))/m_n).
\]
Here \(h_{A,l}\) uses the exact affine profile at tilt \(t\) with \(\bar b=b(1+\xi/l)D_t\). This is the affine factor removed in the cited chart, now with no inversion for the tilt needed. Again \(h_{A,l}\to0\) with derivatives by uniform smoothness of the affine coefficients. The factored equation solves for \(\xi=O(l^{-1/2})\) with derivatives. Thus the additional sheet has smooth coordinates \((t,z)\) on a neighborhood of \(z=0\) of size independent of \(l\) for \(t\) in our compact interval. At \(z=0\) its profiles are the indicated affine resonances. For clarity about the order, at \(t=0\) the chart contains the homogeneous resonance with \(\xi=0\), and the connected affine curve stays of order \(n\) by local completeness. Alternatively the affine eigenvalue estimate in Section 2 places the order-\(n\) resonance in this chart because \(\xi=l(\sigma/b-1)=O(l^{-1})\), and the divided mode selects it by [the local affine proof](BOUNDED_DEFICIT.md#local-continuation-at-an-affine-vertex). Uniformity follows by a finite cover, and \(z\) has the same definition on the overlaps. The chart constructions agree as germs along the entire affine interval by the local inverse at each point.

Write
\[
          \mathcal T_l(t,z)= b^{-2}\log(K_*/K).
\]
All the profiles in the chart and this scalar have uniform holomorphic estimates in the norms of [the analytic system](BOUNDED_DEFICIT.md#2-an-analytic-system-with-a-compact-limit). For the level one may solve the scalar equation (14) there in its target \(\tau\). Indeed the only target dependence of its right side is through \(k_{\rm tar}\) inside the quadratic exponential remainder. Its derivative in the target tends uniformly to zero since that argument tends uniformly to zero and \(\partial_\tau k_{\rm tar}=-b^2\). The right side is bounded for bounded targets, with its bound at zero uniform. A contraction on a sufficiently large fixed target disk follows.

### The limiting curvature

We use
\[
       \partial_z^2\mathcal T_l(t,0)\longrightarrow\mathcal H(t)>0.
       \tag{4}
\]
Here is an intrinsic definition and verification. For \(t\ne0\), use the limiting problem (13) of [the slope calculation](EXTREMAL_SLOPES.md#a-monotonicity-property-of-the-limiting-jacobi-equation). Let \(\mathfrak r_0(\tau,\kappa)\) be its limiting ratio near the affine point \(\tau=C(t),\kappa=0\), with the corresponding tilt sign. The construction there is analytic by the turning-time inverse with \(\tau\) also free. Both \(\partial_\tau\mathfrak r_0\) and \(\partial_\kappa\mathfrak r_0\) are nonzero, and they have opposite signs since the affine endpoint is the extremum in the indicated ratio direction on the limiting circle. Define
\[
       \mathcal H(t)=-\frac{32}{\pi}
                \frac{\partial_\kappa\mathfrak r_0}
                     {\partial_\tau\mathfrak r_0}(C(t),0).
\]
Indeed \(\kappa=16h^2/\pi\) and \(h-z\to0\). The [limiting equations and compactness](BOUNDED_DEFICIT.md#passage-to-the-limit) show that \(\mathcal T_l\) near each such point converges on the real domain to the level solving \(\mathfrak r_0(\tau,16z^2/\pi)=\mathfrak r\). For detail, the uniform implicit estimates keep the solutions for small real \(z\) in the local neighborhood of that affine vertex, with \(\xi\to0\). Every subsequential limit in the varying norms is a limiting solution there. The ratio fixes the level uniquely by this last implicit equation, including at \(z=0\). The analytic bounds give derivative convergence on smaller neighborhoods. Thus (4) holds for \(t\ne0\), and the limiting curvature is even by reflection.

At \(t=0\), the uniform bounds in this chart extend the analytic limit across zero. Indeed every subsequence has a further locally convergent subsequence of the bounded scalar holomorphic functions, by Cauchy estimates and compactness, and the values for real \(t\ne0\) uniquely determine the limit. To evaluate the curvature at zero compare the small chart of [the smallest circles](EXTREMAL_SLOPES.md#the-smallest-circles) on its fixed-ratio line. Its scaled transverse coordinate \(Z\) has \(dZ/dz=1\) at the homogeneous point. There \(F=0,\ j=1\), both projections onto \(\eta\) have identical differential, and both affine subtractions have zero differential by the elementary affine expansion at zero. The coordinate change along this line has uniformly bounded second derivative, since \(Z\) uses the projection onto \(\eta\) of the same phase log \(F\), with the small-chart affine subtraction evaluated using its bounded parameters \(t_{\rm chart}/b=3\langle y F\rangle,\ a=\xi/l\). These stay in their uniform analytic neighborhoods for small \(z\). For each fixed large \(l\) the two germs are on the same additional sheet by local completeness. In the small chart the scaled gradient tends to zero and the transverse curvature of the scaled deficit tends to \(320/\pi^2\). This proves (4) at zero and uniform convergence on compact tilt intervals.

## 2. The mode and its variation at fixed ratio

For the normalized regular mode at the resonance take \(v(\theta)\) proportional to \(Q_0^{7/4}W\), using the divided mode on the affine locus. Normalize \(\int_0^\pi v^2\,d\theta=1\). By [the affine Liouville transform](BIFURCATION.md#4-the-admissible-part-of-each-curve),
\[
 \begin{aligned}
 -v_{\theta\theta}+35\mathcal U_t v&=\frac{10}{3\sigma}v,\qquad
 \mathcal U_t=D_t\left(\frac{B_x^2}{16 B}-\frac{B_{xx}}{12}\right)(X),\\
 B(x)&=(1-x^2)(1-tx),\qquad
 \mathcal U_0=\frac1{4\sin^2\theta}-\frac1{12}.
 \end{aligned}
\]
The difference \(\mathcal U_t-\mathcal U_0\) is uniformly bounded and analytic in the tilt, by the simple zeros and the phase map in (3), since the coefficients of the inverse squares agree. Write \(L=l+1/2,\ c_i=\lambda-i(i-1)\) and
\[
       V_i(\theta)=
       \frac{(\sin\theta)^{i+1/2}\eta^{(i)}(-\cos\theta)}
            {\sqrt{2 c_1\cdots c_i}},
       \qquad i=0,1,2,3 .
\]
Use the empty product at \(i=0\). The Legendre recurrences give
\[
 \|V_i\|_2=1,\qquad
  -V_i''+\frac{i^2-1/4}{\sin^2\theta}V_i=L^2 V_i
 \tag{5}
\]
in \(d\theta\), by differentiation and integration by parts. In particular \(V_3\) is the normalized unperturbed eigenfunction at index \(n\), with energy \(\lambda-8/3\) in the \(\mathcal U_0\) equation. The gaps to adjacent energies have size comparable to \(l\). Choose the sign of \(v\) near \(V_3\). We have
\[
 \frac{10}{3\sigma}=\lambda-8/3+O(1),\qquad
 \sigma=b(1+O(l^{-2})),\qquad
 \|v-V_3\|_2=O(l^{-1}).
 \tag{6}
\]
Indeed min–max gives the energy statement for real \(t\). Projection off \(V_3\) and inversion with norm \(O(1/l)\) give the eigenfunction estimate. For the analytic extensions, set \(v\) initially to \(V_3\) plus a perpendicular correction and use the parallel projection to solve for the energy correction. The perpendicular equation contracts a ball of radius \(C/l\) by the same gap estimate, uniformly since its potential perturbation is bounded on the complex neighborhoods. Then normalize by the analytic square root near one. This proves (6) also on those neighborhoods and identifies the affine inputs in Section 1 there.

We will need, for \(V=v,V_3\), the estimates
\[
 \begin{split}
 \|V\|_\infty+l^{-1}\|V'\|_\infty+l^{-2}\|V''\|_\infty&\lesssim1,\\
 \|(v-V_3)'\|_2+l^{-1}\|(v-V_3)''\|_2&\lesssim1 .
 \end{split} \tag{7}
\]
In the first row the same bounds hold for \(V_i\) on \(c/l\le\theta\le\pi-c/l\) for any fixed \(c>0\). We include their elementary verification and the endpoint limits used later. On the central third the squared norm \(|V|^2+|V'/L|^2\) has bounded integral by normalization and integration by parts with a smooth cutoff in a larger middle interval. The cutoff derivative term is absorbed by Cauchy–Schwarz. Its logarithmic derivative in modulus is bounded by \(C/(l\sin^2\theta)\) by the displayed equations. Integration from the middle gives the uniform bound up to distance \(c/l\) from either endpoint. The equation then bounds the second derivative there.

At an end use \(u=L\theta\) or \(u=L(\pi-\theta)\). With \(a=i+1/2\) (use \(i=3\) for \(v\)), a regular solution is \(u^a f(u)\), where
\[
        (u^{2a}f')'=u^{2a}\mathcal B_l(u) f,\qquad
        \mathcal B_l(u)\longrightarrow-1
\]
uniformly on each fixed bounded \(u\)-interval. This follows from \(1/\sin^2\theta=1/\theta^2+O(1)\) at zero and the reflected expansion at \(\pi\). The two integrations from zero give a unique regular solution with \(f(0)\) specified and \(f=f(0)(1+O(u^2))\) near zero, uniformly. For example the integral operator for the nonconstant part has sup norm \(O(c^2)\) on \([0,c]\). The already proved bound at \(u=c\) for small fixed \(c>0\) therefore bounds \(f(0)\). The differentiated equation now gives the remaining endpoint estimates in the first row of (7). In particular for \(i=2\) the quantity \(V_i/\sqrt{\sin\theta}\) is \(O(\sqrt l)\) within \(1/l\) of the endpoints. We also have
\[
        \|A\eta_y\|_\infty\lesssim l,\qquad
        \|\eta\|_\infty\lesssim\sqrt l
\]
by the estimates for \(i=1,0\). At the right endpoint the coefficient \(f(0)\) for \(V_i\) tends to \(1/(2^i i!)\) by
\(\eta^{(i)}(1)=\sqrt{2l+1}(l+i)!/[2^i i!(l-i)!]\).
Thus \(V_i(\pi-u/L)\) has a single limit along all orders on compact \(u\)-intervals with this regular normalization. The convergence follows by the same integral equation near zero and ordinary continuous dependence elsewhere. It holds also through two derivatives in \(u\) for \(i=2,3\), by the integrated equation and the powers of \(u\).

Finally let \(w=v-V_3,\ U=(35/4)\csc^2\theta\). Then \(\|(-\partial_\theta^2+U)w\|_2=O(l)\) by (6) and the bounded perturbation. Pairing with \(w\) gives \(\|w'\|_2=O(1)\). Squaring the operator norm and integrating by parts gives
\[
 \|(-\partial_\theta^2+U)w\|_2^2=
 \|w''\|_2^2+\int_0^\pi \big(2U|w'|^2+(U^2-U'')|w|^2\big)\,d\theta .
\]
Here \(U^2-U''\ge0\), and the regular endpoint powers justify the integrations. This proves (7).

### The fixed-ratio derivative

Dots denote \(z\) derivatives at \(z=0\), keeping \(t\) fixed. For the first variations of profiles use fixed \(x\) before pulling back to the affine \(X\). The two slopes have the same relative derivative \(d\), so
\[
    \dot Q=d Q_0+\varphi,\qquad
    \varphi(\pm1)=\varphi_x(\pm1)=0,\qquad
    \psi=\varphi/Q_0.
\]
The regular order-\(n\) mode varies smoothly on the additional sheet after dividing out its axis amplitude. This also follows from [the local analytic mode construction](BIFURCATION.md#3-existence-regularity-and-local-uniqueness) since \((t,z)\) is a smooth chart on that sheet. In [the infinitesimal test (13)](ADS_PENCIL.md#4-a-test-on-infinitesimal-profile-variations), \(ds=d\theta/\sqrt{\sigma}\), so
\[
      d=-\frac15\int_0^\pi \psi
          \big(5v^2-4\sigma(v^2)_{\theta\theta}\big)\,d\theta .
          \tag{8}
\]
The boundary terms vanish by the regular powers. The identity extends analytically in \(t\). By the [sharp angular comparison](ADS_ANGULAR.md), the derivative of \(\log K\) equals that of the affine comparison at the changing two slopes, since the gap has a minimum of zero at this profile. That comparison holds tilt fixed and changes \(\bar b\) with relative derivative \(d\). Consequently
\[
      \dot{\mathcal T}_l(t,0)=
       -b^{-2}\bar b\,\partial_{\bar b}\log K_{\rm aff}(\bar b,t)\,d
       =(2 C(t)+O(l^{-2}))\,d . \tag{9}
\]
Here \(K_{\rm aff}(\bar b,t)\) denotes the value at \(m=(1-\bar b)/3,\ a=t\bar b\) in the angular bound. Indeed its explicit polynomial gives
\(\log(K_*/K_{\rm aff})=(15/4)(1+3t^2)\bar b^2+O(\bar b^3)\)
with a differentiated Taylor expansion, and \(\bar b=\sigma D_t\) by definition. The same expansion gives \(\log(K_*/K_{{\rm res},n}(t))=b^2 C(t)+O(l^{-6})\).


## 3. Approximating the varying warp and the clamped primitive

We prove the following approximation in the norm needed in (8). Set
\[
     \Psi_l(y)=\frac{6m_n}{\lambda(\lambda-2)}A\eta_{yy}.
\]
Then for some analytic coefficient \(a_l(t)\to1\) uniformly,
\[
       \int_0^\pi |\psi-a_l(t)\,j^{-1/2}\Psi_l|\,d\theta
                       =o(l^{-5/2}). \tag{10}
\]
The proof uses the flux equation twice. A first, rough bound on (8) controls the low moments. The improved projection of the log variation then gives the sharper endpoint terms.

### The first bound

Write
\[
   D=(\log G)^{\displaystyle\cdot},\qquad
   V=(\log(G^2P))^{\displaystyle\cdot},\qquad
   F_0=\log G_0,\quad U_0=\log(G_0^2 P_0),\quad L_0=P_0/G_0 .
\]
These are local symbols, with \(P_0\) the affine angular function. By the uniform analytic estimates in Section 1,
\[
   \|D\|_2+\|V\|_\infty\lesssim b,\qquad
   \|D\|_\infty\lesssim b\sqrt l,\qquad
   \|\dot Q\|_{C^1}\lesssim b. \tag{11}
\]
Indeed the \(F\) estimate in [the bounded-deficit chart](BOUNDED_DEFICIT.md#uniform-estimates-on-the-maps) is uniform in \(L^2\) and \(O(\sqrt l)\) in sup norm, while the corresponding scaled \(U\) is bounded in sup norm. In switching derivatives from fixed \(y\) to fixed \(x\) subtract \(F_{0,x}\dot X,U_{0,x}\dot X\) in the unscaled logs. These are \(O(b)\), since \(F_{0,x},U_{0,x}=O(b)\) in every fixed smooth norm and \(\dot X\) is bounded. The Dirichlet equation \(\dot Q_{xx}=6G_0D\) gives the last bound. It also gives \(d=O(1)\) by the slopes. All these quantities have the same estimates on the smaller complex parameter neighborhoods, with the convention after (3).

By the log flux and concavity equations the exact linearized identities are
\[
 \begin{aligned}
 (Q_0 D_x+\dot Q F_{0,x})_x
     &=(2G_0-3L_0)D+L_0 V,\\
 V_{xx}&=u_1 V_x+u_2 D_x,\quad
 u_1=-2U_{0,x}+3F_{0,x},\quad u_2=3U_{0,x}-6F_{0,x}.
 \end{aligned} \tag{12}
\]
The coefficients \(u_i\) are \(O(b)\) in fixed smooth norms. One integration by parts writes
\[
    V_x=c+u_1 V+u_2D-
                \int_{-1}^x (u_{1,x} V+u_{2,x}D)\,dx,
\]
where \(c\) is a scalar constant. By (11) another integration shows \(V\) differs from an affine function by \(O(b^2)\) uniformly. Using \(2G_0-3L_0=-10/3+O(b)\) and \(L_0=4/3+O(b)\), combine (12) with \(\dot Q_{xx}=6G_0D\) to get
\[
       \varphi_{xx}=-\tfrac35(Q_0D_x)_x+E,\quad
       E=\tfrac45 V-dQ_{0,xx}
           -\tfrac35(\dot Q F_{0,x})_x
           +b(g_1 D+g_2 V), \tag{13}
\]
where \(g_i\) are uniformly bounded in fixed smooth norms. In particular \(E\) is an affine function plus \(O(b^2)\) in \(L^2\). Its zeroth and first \(x\)-moments are \(O(b^2)\). In fact both moments of \(\varphi_{xx}\) vanish by the clamped conditions. Those of \((Q_0D_x)_x\) are zero and \(\int Q_{0,x}D\,dx\), respectively. Here and below the endpoint fluxes vanish by regularity. Thus the affine part has coefficients \(O(b^2)\), and
\[
 \|E\|_2\lesssim b^2,\qquad
 \|V-\tfrac54 d Q_{0,xx}\|_\infty\lesssim b^2 .
 \tag{14}
\]
For the sup estimate use the previously established uniform closeness of \(V\) to an affine function. The fixed affine moment matrix is invertible also for the complex paths, since polynomial integrals depend only on the endpoints.

Integrate (13) twice from the nearer endpoint, using \(\varphi=\varphi_x=0\) there. For the first term use
\[
       \int^x Q_0 D_x=Q_0 D-\int^x Q_{0,x}D ,
\]
where a missing lower limit denotes the chosen endpoint. Since \(|Q_0|\asymp b A\), \(|Q_{0,x}|\lesssim b\) and the shorter integration path has length \(O(A)\), (11) and (14) give
\[
      \|\psi\|_\infty\lesssim b\sqrt l,\qquad
      |d|\lesssim b\sqrt l,\qquad
      \|V\|_\infty\lesssim b^2\sqrt l . \tag{15}
\]
For \(d\) use (8) and (7). This first improvement uses neither an asymptotic formula for the eigenfunction nor a cancellation of its oscillations.

### Isolating the Legendre coefficient

In the affine phase variable set \(D_*=\sqrt j\,D(X)\), \(B_1=\langle\eta D_*\rangle\). We claim
\[
       B_1/b=1+o(1),\qquad
       D(X)=B_1 j^{-1/2}\eta+D_{\rm rem},\qquad
       \|D_{\rm rem}\|_2=O(b/l). \tag{16}
\]
Indeed differentiating \(h=\langle\eta\sqrt j F\rangle\) gives \(1+o(1)\) since \(h=z+h_{A,l}(t,\xi)\). The extra terms beyond \(B_1/b\) are the degree-\(l\) coefficients of
\(\sqrt j(\dot p F/2+F_{0,x}\dot X/b)\) at the affine input. They are \(O(1/l)\) by the uniform weighted derivative norm there. For \(\dot p\) this bound follows by differentiating the \(j_*\) formula of [the analytic system (12)–(13)](BOUNDED_DEFICIT.md#2-an-analytic-system-with-a-compact-limit), with the estimate (5) there and uniform holomorphic bounds. The affine coefficients are uniformly smooth, and \(\dot X_y=j\dot p\) is bounded. For any such function \(f\), integration by parts gives \(|\langle\eta f\rangle|\le\|\sqrt A f_y\|_2/\sqrt\lambda\). This proves the first assertion.

To prove the last, write \(\mathcal D f=-(A f_y)_y\). Conjugating the first equation (12) by \(\sqrt j\) gives
\[
     \sigma(\lambda-\mathcal D)D_*=
       \sqrt j\, L_0 V + E_1,\qquad \|E_1\|_2\lesssim b^2 .
       \tag{17}
\]
For details, the conjugation of \((Q_0 D_x)_x\) has leading term \(-\sigma\mathcal D D_*\) plus a bounded multiplier times \(\sigma D_*\) by \(Q_0=\sigma A j^2\) and smooth \(j,1/j\). Equation (6) gives \(\sigma\lambda=10/3+O(b)\). The remaining derivative of \(\dot QF_{0,x}\) is \(O(b^2)\) by (11). By (14) the first term of (17) is a uniformly smooth function of size \(O(b|d|)\) in each fixed smooth norm plus \(O(b^2)\) in \(L^2\). Invert off degree \(l\) in the orthonormal Legendre basis. The multiplier is \(O(1)\) through degrees \(i\le l/2\) and \(O(l)\) elsewhere off \(l\). Above \(l/2\) the smooth term has \(L^2\) tail \(O(b|d|/l)\) by its weighted derivative norm. Thus the error bound is \(O(b|d|+lb^2)=O(b/l)\) by (15). This proves (16).

### A sharper primitive

We have, for any uniformly smooth bounded coefficient \(g\),
\[
       \left\|\int^x gD\right\|_\infty\lesssim b/l
\]
from either endpoint. In fact the error in (16) has this \(L^1\) bound, and a primitive of \(\eta\) is \(-A\eta_y/\lambda\), bounded by \(C/l\) by (7) and its proof. Apply this to the primitive formula for \(V_x\) after (12), and use (15) for the \(V\) terms. A second integration now gives that \(V\) is affine up to a uniform \(O(b^2/l)\) error. In (13) every term besides the affine part of \(E\) has a primitive from either endpoint of size \(O(b^2/l)\). This includes \((\dot QF_{0,x})_x\), since \(\dot Q=Q_0(\psi+d)\) with (15). The two moments of \(E\) are \(O(b^2/l)\) as well, by the same primitive estimate applied to \(\int Q_{0,x}D\,dx\). Since a bound on a primitive from an endpoint bounds both moments by integration by parts, the affine part itself is \(O(b^2/l)\). We obtain
\[
       \left\|\int^x E\right\|_\infty\lesssim b^2/l . \tag{18}
\]

We can therefore replace \(\varphi\) in (10) by the primitive of \(-\tfrac35 Q_0D_x\) from the nearer endpoint, at cost \(O(b/l)\) uniformly after division by \(Q_0\). In this last expression replace \(D\) by \(D_{\rm mod}=B_1 j^{-1/2}\eta\). The cost in \(L^1(d\theta)\) after division is \(O(b\sqrt{\log l}/l)\). Indeed by (11), (16) the remainder has this norm in \(d\theta\) by Cauchy–Schwarz on angular distances at least \(l^{-2}\) from both endpoints, using \(dy=\sin\theta\,d\theta\), and the elementary sup bound \(O(b\sqrt l)\) on the omitted tails. Integration by parts as after (14) adds at most a constant times the same norm. Near either end in inward \(y\)-distance \(r\), the averaging term is bounded by \(C r^{-1}\int_0^r |D_{\rm rem}|\,dy\). Its \(L^1(dr/\sqrt r)\) norm is bounded by twice that of \(D_{\rm rem}\) by reversing integration.

It remains to identify this model primitive to the required accuracy. Set
\[
       \varphi_0=\frac{6m_n B_1}{\lambda(\lambda-2)}
                         A^2 j^{3/2}\eta_{yy}.
\]
Then \(\varphi_0/Q_0=(B_1/\sigma) j^{-1/2}\Psi_l\). Using \((A^2\eta_{yy})_y=-(\lambda-2)A\eta_y\),
\[
 \begin{aligned}
 \partial_x\varphi_0&=-\frac{6m_n B_1}{\lambda}A\sqrt j\,\eta_y+
       \frac{9m_n B_1}{\lambda(\lambda-2)}
                            A^2 j^{-1/2} j_y\eta_{yy},\\
 -\tfrac35 Q_0\partial_x D_{\rm mod}
    &=-\tfrac35\sigma B_1 A\sqrt j\,\eta_y+
       \tfrac3{10}\sigma B_1 A j^{-1/2}j_y\eta.
 \end{aligned}
\]
The difference of the leading scalar coefficients is \(O(b^3)\) by (6). The primitive of the difference of the two rows is \(O(b^2 A/l)\). To see this, use \(A\eta_{yy}=-\lambda\eta-A_y\eta_y\) in the second term of the first row. After multiplication by \(dx=j\,dy\) it suffices to use
\[
       \left|\int^y g A\eta_y\right|\lesssim A\sqrt l,\qquad
       \left|\int^y g A\eta\right|\lesssim A/l
\]
for smooth bounded multipliers \(g\), integrating from the nearer endpoint. For the first bound integrate by parts once. For the second use the primitive \(-A\eta_y/\lambda\) and its sup bound. Division by \(Q_0\) proves (10) with \(a_l=B_1/\sigma\to1\) by (6) and (16). All estimates in this section hold on the smaller complex neighborhoods. In particular (8) can be used there by analytic continuation from the real parameter domain.


## 4. The two endpoint contributions

For a smooth multiplier \(g=g(y)\) define
\[
      I_l[g]=-\frac15\int_0^\pi g\,\Psi_l
                  \big(5 V_3^2-4b(V_3^2)_{\theta\theta}\big)\,d\theta .
\]
Equations (7), (8) and (10) give
\[
                d=a_l(t) I_l[j^{-1/2}]+o(l^{-5/2}). \tag{19}
\]
For the replacement of \(v\) by \(V_3\) note that \(\|\Psi_l\|_{L^2(d\theta)}\lesssim b\sqrt{\log l}\), by \(\Psi_l=6m_n\sqrt{2/(\lambda(\lambda-2))}\,V_2/\sqrt{\sin\theta}\) and the endpoint estimates of Section 2. The difference of the bracketed factors in (8) and \(I_l\) has \(L^2\) norm \(O(l^{-1})\), by (6)–(7) and the product rule. This proves (19).

We now show that for a real constant \(B_*\) independent of parity,
\[
             l^{5/2}I_l[g]
                =B_* \big(g(1)+(-1)^l g(-1)\big)+o(1) . \tag{20}
\]
The error is uniform over bounded \(C^1\) families of \(g\), including complex-valued ones. On the right endpoint segment \(0\le L(\pi-\theta)\le H\) at fixed \(H\), the convergence after (7) applies to \(V_2,V_3\) and the derivatives required for the bracket. Since \(b L^2\to10/3\) and \(l^2\sqrt{2/(\lambda(\lambda-2))}\to\sqrt2\), the scaled integral there tends to a fixed coefficient \(B_*(H)\) times \(g(1)\), independent of parity. Indeed with \(u=L(\pi-\theta)\) the singular factor from \(1/\sqrt{\sin\theta}\) leaves only \(u^{-1/2}\) after scaling, integrable at zero. At the other endpoint the reflected integrand contributes the same coefficient times \((-1)^l g(-1)\) by Legendre parity.

Here are estimates for the omitted interior. Put \(\rho=\min(\theta,\pi-\theta)\), and take \(H\ge1\). On \(\rho\ge H/L\) each \(V_i\) for \(i=2,3\) and each \(V_i'/L\) is a sum of waves \(e^{\pm iL\theta}\) with bounded coefficients whose derivatives are bounded by \(C/(L\rho^2)\). This follows directly by removing the constant rotation from (5) in the two coordinates \(V_i,V_i'/L\) and using their bounds. Replace \(V_3''/L^2\) by \(-V_3\) with pointwise error \(O((L\rho)^{-2})\) by (5). The resulting cubic products of waves have frequencies \(\pm L,\pm3L\), all nonzero. In absolute value the amplitude of each term after removing the \(O(l^{-2})\) prefactor in \(\Psi_l\) is at most \(C\rho^{-1/2}\), and its derivative at most
\[
            C(\rho^{-3/2}+L^{-1}\rho^{-5/2}).
\]
Integration by parts in each wave therefore bounds the interior contribution to \(l^{5/2} I_l[g]\) by \(C H^{-1/2}\), including the boundary terms. The replacement error is at most \(C H^{-3/2}\) in this scaling by direct integration. The estimates apply also to any subinterval of this interior. Consequently the coefficients \(B_*(H)\) are Cauchy as \(H\to\infty\), by taking differences on the right endpoint alone. This proves (20).

### Normalizing the constant without a Bessel integral

Take \(t=0\) and \(l\) even. The first variation in the normalized mode coordinate of [HIGH_ORDERS, (22)](HIGH_ORDERS.md#4-the-transverse-curvature) has \(l^{9/2}d_l\to\mathcal A\) for the logarithmic level. At the homogeneous point the first differential of that unscaled mode coordinate in our \(z\) direction is \(b\). Indeed in both phase and volume coordinates the base log vanishes identically, the phase Jacobian is one and the affine projection has zero derivative in degree \(l\). Here the affine subtraction in the older chart has zero differential as well. The differential of the logarithmic level in its tilt coordinate vanishes. Thus
\[
       \dot{\mathcal T}_l(0,0)=-d_l/b,\qquad
       l^{5/2}d\longrightarrow
              -\frac{3\mathcal A}{10\cdot2C(0)}
              =-\frac{\mathcal A}{25}
\]
by (9). Since \(j=1\), (19)–(20) give \(B_*=-\mathcal A/50\). Inserting (3) into (19) gives the general tilt derivative
\[
       l^{5/2} d=-\frac{\mathcal A}{25} Z_l(t)+o(1) . \tag{21}
\]

The error in (21) tends to zero with its first tilt derivative on each real compact subinterval of \((-1,1)\), by the complex-neighborhood estimates and Cauchy bounds. To detail the analytic continuation in this use of (19), all terms for real \(t\) are evaluated along the **affine** \(X(y)\). The log variations at fixed \(x\) used in (11) are the analytic \(y\)-chart derivatives minus the stated coordinate variation. The Dirichlet primitive for \(\dot Q\) with those data is analytic by integration along \(X(y)\). The linearized equations (12)–(13) can equivalently be used after two integrations by parts so that the unknowns \(D,V\) enter continuously in the resulting integrals. These identities extend holomorphically by the identity theorem, and give their ordinary interior derivatives by the integrated equations. The endpoint identities used for primitive estimates likewise follow from their integrated real forms. For (8), division of \(\varphi\) by \(Q_0\) is bounded near the ends by the \(C^1\) estimate, and the mode factors are supplied analytically by Section 2. Thus the estimates leading to (21) on fixed small complex neighborhoods do not require continuing an arbitrary nonlinear profile in its spatial variable.

For \(l\) odd both \(d\) and \(Z_l(t)\) vanish at \(t=0\) by reflection, and \(|Z_l(t)|\gtrsim |t|\) on a compact interval. Hence the error in (21) is \(o(|t|)\) in that case by the derivative estimate. For \(l\) even \(Z_l\) is bounded below by a positive constant. We have therefore proved (21) with a relative \(o(1)\) error at all nonzero leading coefficients, uniformly even for varying ratios tending to zero.

## 5. Maximization

Combining (9) and (21) gives
\[
 \partial_z\mathcal T_l(t,0)=
       -l^{-5/2}\frac{2 C(t)\mathcal A}{25}
                         Z_l(t)\,(1+o(1)).
\]
The derivative is exactly zero if \(Z_l=0\). By (4) and uniform bounds on third derivatives there is a unique local minimum in a fixed small \(z\)-interval, attained at \(z_*\) satisfying
\[
     z_*=-\frac{\partial_z\mathcal T_l(t,0)}{\mathcal H(t)}(1+o(1)).
\]
This is the global maximum of \(K\) at the prescribed ratio. Indeed for any fixed \(0<\kappa<K_*\) the [fixed-ratio arc theorem](EXTREMAL_SLOPES.md#arc-classification-and-threshold) gives just one critical point on its arc over \(K\ge\kappa\) for all sufficiently large orders, and this local maximum has \(K\to K_*\) uniformly. The reduction in the scaled deficit from \(z=0\) to \(z=z_*\) is
\[
       \frac{(\partial_z\mathcal T_l(t,0))^2}{2\mathcal H(t)}
                   (1+o(1))
\]
by Taylor's formula. Multiplying by \(b^2\) and using \(b^2 l^4\to100/9\) proves (1), with the exact equality case. Equation (2) follows from the affine expansion after (9), the \(O(l^{-9})\) gain and subtraction at consecutive orders.

On either half of this chart \(\operatorname{sgn}W(-1)=(-1)^n\operatorname{sgn}z\). Indeed it holds at the homogeneous tilt by the first variation of the degree-\(l\) mode and the sign of \(\eta'''(-1)\), as in [the deletion rule](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection). The sign cannot change under continuation along the affine interval at small nonzero signed \(z\), since the axis value never vanishes on a non-affine profile. The local definitions of \(z\) agree and the interval is connected. As \(\operatorname{sgn}z_*=\operatorname{sgn}Z_l(t)\) when nonzero, this proves the stated sign rule.

## 6. Counts and first order at fixed ratio

Fix \(\kappa>0\) below \(K_*\) and \(|\mathfrak r|\le R\). For all sufficiently large orders let \(K_a=K_{{\rm res},n}(t)\) and \(M=M_n(\mathfrak r)\). These satisfy \(\kappa<K_a\le M\). The following counts are for **non-affine** ordered profiles at the prescribed ratio.

* At each \(\kappa\le K<K_a\) there are two, one of each sign of \(W(-1)\).
* If \(K_a<M\), there is one at \(K_a\), two for \(K_a<K<M\), and one at \(M\). All these non-affine profiles have the sign of the maximizer.
* If \(K_a=M\) there is none at \(M\). There are none above \(M\) in either case.

In fact the compactified arc has one regular transverse intersection with the affine family. On each side of its single maximum \(K\) varies strictly monotonically up to the endpoints at \(\kappa\). Removing the affine point and using continuity of the sign gives the list.

For \(K\) sufficiently near \(K_*\) the feasible orders at each such prescribed ratio are an unbroken tail. Low orders are uniformly excluded there by [the fixed-order gaps](BRANCH_TOPOLOGY.md), and (2) gives strict increase for the rest. Let \(N_{\mathfrak r}(K)\) denote the least feasible non-affine order. Uniformly for bounded ratios,
\[
       N_{\mathfrak r}(K)\sim
       \left(\frac{100\,C(-\tanh(\mathfrak r/2))}
                       {9(1-K/K_*)}\right)^{1/4}
              \qquad(K\uparrow K_*).
\]
This follows by applying (2) at the first order and its predecessor, with equality at the affine-only maximum skipped. The exact count on the strip need not have a threshold uniform as \(\kappa\downarrow0\) or \(R\to\infty\).
