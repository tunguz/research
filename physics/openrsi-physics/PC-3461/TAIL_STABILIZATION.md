# Stabilization of the high-order AdS graphs at fixed \(K\)

Fix \(0<K<K_*=32/729\). We continue the analysis of [FIXED_K_TAIL.md](FIXED_K_TAIL.md), including its notation, with ordered axes. The log slope ratio is \(\mathfrak r=\log(k_R/k_L)\).

**Theorem.** There are nonnegative integers \(m_+(K),m_-(K)\) such that for all sufficiently large \(n\), the entire order-\(n\) fiber with its affine resonances adjoined is a smooth compact one-dimensional manifold, consisting of
\[
 \boxed{\displaystyle 1+2(m_+(K)+m_-(K))\text{ circles}.}
\]
One circle contains the two resonances. The other circles occur in reflected pairs. On the positive-\(\mathfrak r\) side exactly \(m_\pm(K)\) of these additional circles have the corresponding sign of \(W(-1)\). The other side follows by reflection, which multiplies this sign by \((-1)^{n+1}\). In particular the number of circles is eventually independent of the order. Removing the resonances cuts the distinguished circle into two open intervals. After reflection, the distinguished circle becomes a circle at even orders and an interval at odd orders, with \(m_++m_-\) further circles in either case.

The proof reduces the two integers to counting components of a small negative level of a single analytic function on a bounded two-dimensional region. It does **not** prove they vanish. The threshold here can depend on the fixed value of \(K\).

## 1. Limit data at the smaller axis

Let \(\gamma,\omega\) denote the constants of [the fixed-\(K\) tail theorem](FIXED_K_TAIL.md), and set
\[
 t_n=\pi(n+1)/\omega,\qquad a_n=\gamma t_n,\qquad \varepsilon_n=e^{-a_n}.
\]
Choose \(H>0\) large. We require that \(|\mathfrak r|\le a_n-H+1\) be in the interior uniqueness range of that theorem for all large \(n\). We treat \(\mathfrak r\ge a_n-H\). Here the left axis has smaller slope, normalized to one. Write \(A\) for its pair of log data \((\log G,\log P)\) and \(\mathscr C\) for the set of limits of all such data along sequences \(n\to\infty\) with \(\mathfrak r\ge a_n-H\), including the resonances. This is a compact set by [the axis bounds](COMPACTNESS.md#1-uniform-axis-bounds) and a diagonal sequence argument.

Use the coordinates \((r,p,\Gamma)\) of [FIXED_K_TAIL.md, (1)–(4)](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile) on the energy shell near the upper equilibrium
\[
 E_+=(2\gamma,0,0).
\]
Travel from left to right. The following uniform properties hold.

* Outside bounded pieces at either end every profile in this extreme region is as close to \(E_+\) as desired for sufficiently large \(n\), with the bound on the end lengths depending on the desired closeness.
* From the right in inward orientation the limit is the affine half-line [FIXED_K_TAIL.md, (6)](FIXED_K_TAIL.md#one-long-side-or-two). The data in \(\mathscr C\) give regular left half-lines converging to \(E_+\) as \(s\to+\infty\).

Indeed, a sequence with a crossing of \(r=0\) far from both ends is impossible by [the two-sided time estimates](FIXED_K_TAIL.md#5-the-two-sided-matching-equations), which would give \(a_n-|\mathfrak r|\to+\infty\). Thus the single long side analysis applies. The sign of \(\mathfrak r\) selects the positive constant state, since \(q_s=r q/2\) for \(q=\sqrt Q\). Uniformity follows by contradiction along a sequence of violating points. The half-line limits inherit the corresponding bounds at fixed distances from the axes. The right limit is affine by the decaying mode argument at negative inward \(r\), just as in [the tail proof](FIXED_K_TAIL.md#one-long-side-or-two).

Fix the terminal section \(p=-p_0\) and affine end segment of [FIXED_K_TAIL.md, Section 2](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing). Choose \(p_0\) small, then a common sufficiently large \(s_0\) measured from the left axis. On an open neighborhood of \(\mathscr C\), the left trajectory exists to \(s_0\), with analytic functions
\[
 r_i(A),\quad p_i(A),\quad \Gamma_i(A),\quad q_i(A)>0
\]
at that time. Only \(q_i\) is asserted positive. The first three data are uniformly close to \(E_+\), by the uniform property and compactness. Use a bounded open set \(\mathcal O\) containing \(\mathscr C\) with closure strictly inside this neighborhood. All constructions can be made on an open neighborhood of \(\overline{\mathcal O}\).

Let \(\lambda(A)=G_{xx}(0)\) at the left axis of unit slope. Then
\[
 \Gamma_i(A)=\lambda(A)\,v_i(A),\qquad v_i(A)\ne0,
\]
where \(v_i\) is analytic. In fact \(\lambda\) cuts out the affine locus transversely by [the axis jet formula](COMPACTNESS.md#4-fixed-k-slices). The quotient extends by the regular mode equation, with \(W(0)/\lambda=-10/3\) and \(g_2=q^2 G_{xx}/G\). It is nonzero at every positive time by the homogeneous linear system for \(\Gamma\). Its clockwise angle has a single specified real lift from the limit zero at the left axis. For the divided vector the starting angle is approached on the positive side as time increases. This lift is analytic in the real data locally, and the starting convention fixes it globally on our neighborhood.

## 2. A scalar analytic function independent of \(n\)

In the regular coordinates near \(E_+\), set \(u=r-2\gamma\). The equations have linear diagonal blocks
\[
 u_s=-2\gamma u+\cdots,\qquad
 p_s=\gamma p+\cdots,\qquad
 \Gamma_s=M_+\Gamma+\cdots ,
\]
and the remainders are respectively
\[
 O(u^2+|p|+|\Gamma|),\qquad
 O(|up|+p^2+|\Gamma|^2),\qquad
 O((|u|+|p|+|\Gamma|)|\Gamma|).
\]
We use two boundary problems at these small data.

First, given \(r(0)=r_i,\ \Gamma(0)=\Gamma_i\), there is a unique small forward solution on \([0,\infty)\) and it tends exponentially to \(E_+\). Its initial \(p\) is an analytic function \(P_s(r_i,\Gamma_i)\), with \(P_s(r,0)=0\). The subscript on \(P_s\) denotes the stable graph. To see this, integrate \(u,\Gamma\) forwards and \(p\) backwards from infinity using the three linear kernels. The same sup norm contraction as in [FIXED_K_TAIL.md, (9)](FIXED_K_TAIL.md#the-central-boundary-problem) applies. The backward integral is necessary for any bounded \(p\). The weighted contraction dividing \(u,\Gamma\) by \(e^{-\gamma t/2}\) and \(p\) by \(e^{-\gamma t}\) gives the stated decay and analytic dependence, also on fixed complex neighborhoods. The property at \(\Gamma=0\) follows since \(p=\Gamma=0\) is invariant.

The sought analytic function on the left axis plane is
\[
 \Phi(A)=p_i(A)-P_s(r_i(A),\Gamma_i(A)). \tag{1}
\]
It vanishes on \(\mathscr C\). The stable graph is invariant by uniqueness on all future time intervals. In the neighborhood of \(E_+\) the signed difference \(P=p-P_s(r,\Gamma)\) therefore obeys a scalar equation
\[
 P_t=(\gamma+\chi(r,p,\Gamma))P,\qquad
 |\chi|\lesssim |r-2\gamma|+|p|+|\Gamma|. \tag{2}
\]
Indeed the right side of the differentiated difference vanishes on the analytic graph and is divisible by \(P\). Its linear coefficient at the equilibrium is \(\gamma\), since \(p_t\) has no other linear terms and the graph has zero derivative there, also evident from the integral equation.

Second, on a long finite interval prescribe the same \(r_i,\Gamma_i\) and \(p(T)=-p_0\). For the time \(t=0\) at \(s_0\) this is the passage to the terminal section. There is a unique small solution by the same forward and backward contraction, with uniform estimates
\[
 |r-2\gamma|+|p|+|\Gamma|\lesssim e^{-\gamma t/2}+e^{-\gamma(T-t)},
 \qquad |\Gamma(t)|\lesssim|\Gamma_i|e^{-\gamma t/2}. \tag{3}
\]
Here one uses the weights of [the central boundary problem](FIXED_K_TAIL.md#the-central-boundary-problem) with constant reference \(r_c=2\gamma\), allowing also a small initial value of \(u\). All the kernel estimates remain true, with \(e^{-2\gamma t}\) for the initial \(u\) term. The same estimates hold on small complex neighborhoods of the data and the length, by the same time rescaling.

On fixed initial time intervals the limit as \(T\to\infty\) is the stable solution just constructed. On intervals measured backwards from \(T\) it is the affine end trajectory \(r_e,p_e,0\) of the tail proof. This follows by (3) and the two uniqueness statements for these limits. The convergence is uniform on \(\overline{\mathcal O}\) by compactness. In particular
\[
 \int_0^T\chi\,dt\longrightarrow
 \int_0^\infty \chi_{\rm in}(A,t)\,dt+\int_{-\infty}^0\chi_e(\sigma)\,d\sigma
 =:J(A),
\]
with the integrands taken on the two limiting solutions. The omitted middle tends to zero uniformly when both cutoff lengths grow, by (3). Thus the condition \(p(0)=p_i(A)\) is **exactly**
\[
 \Phi(A)+e^{-\gamma T}c(A,T)=0,\qquad
 c(A,T)=[p_0+P_s(r(T),\Gamma(T))]\exp\left(-\int_0^T\chi\,dt\right),
 \qquad c(A,T)\longrightarrow p_0 e^{-J(A)}>0 . \tag{4}
\]
All limits of this section hold with first derivatives in \(A\) and the bounded additive length change \(T\mapsto T+u_0\). Indeed the holomorphic estimates for (3) on fixed neighborhoods bound the relevant integrals there as well. Real convergence and uniform second derivative bounds give convergence of first derivatives by taking difference quotients. The limits are analytic in \(A\) by the exponentially converging integral formulas.

## 3. The exact tests near the extreme

We now eliminate the length \(T\) analytically. This step uses the order, including when the affine data make the undivided mode zero. Propagate \(v_i(A)\) by the homogeneous matrix equation for \(\Gamma\) on the finite passage in Section 2. Denote the resulting nonzero vector by \(\widehat\Gamma(t)\), so \(\Gamma(t)=\lambda(A)\widehat\Gamma(t)\).

### A phase test valid on the affine locus

At the terminal section let the regular end surface be given by
\(\Gamma_e(r,\lambda_e)\) as in [FIXED_K_TAIL.md, Section 2](FIXED_K_TAIL.md#the-end-surface), with \(\lambda_e\) the unit-slope outer \(G_{xx}\). Replace \(\lambda_e\) by the signed radial variable
\[
 z_e=\lambda_e\left|\frac{\Gamma_e(r,\lambda_e)}{\lambda_e}\right|.
\]
This is analytic with positive derivative at zero. The unit vector \(\Gamma_e/z_e\) is analytic through zero. Choose its angle lift \(\vartheta_e(r,z_e)\) so that the final angle for this divided vector is zero at the outer axis. The lift is fixed by the finite end transport and the axis ratio as in [the tail proof](FIXED_K_TAIL.md#the-end-surface). Write \(\widehat\vartheta(T)\) for the angle of \(\widehat\Gamma(T)\) with its lift from the initial axis. The order-\(n\) end test is
\[
 z_e=(-1)^{n+1}\lambda(A)|\widehat\Gamma(T)|,\qquad
 \widehat\vartheta(T)=\vartheta_e(r(T),z_e)+(n+1)\pi . \tag{5}
\]
Indeed a divided vector starts at angle zero, crosses multiples of \(\pi\) positively and ends at a multiple of \(\pi\) approached from below. For \(\lambda\ne0\), (5) matches its angle and length on the regular surface with the required \(n\) interior zeros.

If \(\lambda=0\) then \(\Gamma\equiv0\). The scalar profile is affine and the point at the terminal section lies on the affine segment of the regular surface. The divided vector solves the linear system on this affine background with the regular left initial mode. Condition (5) at \(z_e=0\) matches it to the line \(\partial_{\lambda_e}\Gamma_e(r,0)\), which is precisely the regular right mode line. In fact differentiating the regular family at the affine point gives this nonzero regular mode by (4) of [the tail proof](FIXED_K_TAIL.md#one-long-side-or-two), since the background vector vanishes. The linear system there is equivalent to the mode equation, by eliminating the first coordinate with \(G>0\). Thus the condition selects exactly the affine resonances of order \(n\). This also verifies the order count at \(\lambda=0\).

### Length and slope

For some analytic phase \(\psi(A)\), (5) takes the exact form
\[
 \omega T+\psi(A)+o(1)=(n+1)\pi . \tag{6}
\]
The error tends to zero in \(C^1\) in \(A,T\), uniformly on \(\overline{\mathcal O}\). Here is the argument fixing the lift and the estimates. On the stable half-line from Section 2 let \(\widehat\Gamma_{\rm in}\) denote the propagated \(v_i(A)\). The vector
\[
 V(A)=\lim_{t\to\infty}R_{-\omega t}S^{-1}e^{\gamma t/2}\widehat\Gamma_{\rm in}(t)
\]
exists, is analytic and is nowhere zero. Indeed the perturbation of the constant rotation in these coordinates is integrable with an exponential bound, also on complex data neighborhoods. Its fundamental matrix and inverse converge. Splitting the long interval into two fixed ends and the middle as in [the rotating transfer](FIXED_K_TAIL.md#the-two-finite-ends-and-the-rotating-transfer), (3) gives
\[
 e^{\gamma T/2}\widehat\Gamma(T)=D_e R_{\omega T} V(A)+o(1)
\]
with the same invertible end matrix \(D_e\) as there. The bound in complex neighborhoods, also for the vector divided by \(\lambda\), follows by applying the linear propagator to \(v_i\) and the integrable perturbation estimate. This again gives \(C^1\) control. Apply the angle lift induced by \(D_e^{-1}\) to both sides of (5). The limiting target is a constant angle plus \((n+1)\pi\), since \(r(T)\to r_e(0),\ z_e\to0\). The incoming angle is \(\omega T\) plus the lifted angle of \(V(A)\) up to a vanishing error. The latter lift can be defined directly by subtracting \(\omega t\) from the transported angle in the rotating coordinates on the stable half-line. Its derivative in time is integrably small. As in [FIXED_K_TAIL.md, Section 4](FIXED_K_TAIL.md#4-phase-and-scale-at-the-outer-axis), any multiple of \(2\pi\) in the transfer is constant on each connected neighborhood for all sufficiently large \(T\), by continuity and the uniquely small angle error. The lift from the left axis ensures agreement on overlaps. This proves (6) on the compact domain. The parity of \(n\) affects only the vanishing target error through \(z_e\).

By (6) there is a unique solution with large \(T\) for each \(A\),
\[
 T_n(A)=t_n-\psi(A)/\omega+o_{C^1}(1).
\]
Indeed the left side of (6) is strictly increasing with derivative tending uniformly to \(\omega\), and crosses the specified value. The terminal slope can be computed even off the matching locus by using the scale factor on the end surface at the trial \(r(T),z_e\), multiplied by \(q_i\exp(\int_0^T r/2)\). The same splitting of the integral of \(r-2\gamma\) as for \(\chi\) proves
\[
 \log(k_R/k_L)\ \text{at matching}=a_n+R_n(A),\qquad
 R_n\longrightarrow R \quad\text{in } C^1(\overline{\mathcal O}), \tag{7}
\]
where \(R\) is analytic. The definition uses \(T=T_n(A)\) and the scale \(k_L=1\). The limit is the sum of \(-\gamma\psi/\omega,\ \log q_i\), half the two limiting integrals of \(r-2\gamma\), and the log of the end scale factor at its affine point.

Consequently (4) becomes a single analytic condition
\[
 \boxed{\quad \Phi(A)+\varepsilon_n c_n(A)=0,\qquad
 c_n(A)=e^{-\gamma(T_n(A)-t_n)}c(A,T_n(A))
       \ \longrightarrow\ c_\infty(A)>0\quad} \tag{8}
\]
in \(C^1\) on \(\overline{\mathcal O}\). Every zero on this domain gives an order-\(n\) profile with the ratio in (7), by the two matching conditions. The initial and terminal pieces have strictly positive \(G,P,Q\) away from the axes by continuity from the compact family of limits, shrinking \(\mathcal O\) if necessary. The long passage stays in the positive log chart. Conversely every order-\(n\) profile with \(\mathfrak r\ge a_n-H\) is included in the test for all sufficiently large \(n\). Otherwise a subsequence would converge at the left axis to a point of \(\mathscr C\) and at the right to the affine half-line. All such profiles use the terminal section and remain small in the long passage by Section 1, so the uniqueness statements for the boundary problem and for \(T_n\) would include them. The homeomorphism with the corresponding subset of the axis data follows from germ uniqueness and compactness, or directly by the analytic reconstruction at fixed \(n\).

## 4. Regularity and stabilization

We record two elementary consequences of real analyticity in the plane, to handle possible singular limiting zeros.

First, on compact subsets of its domain a real analytic function \(\Phi\) satisfies
\[
 \frac{|\nabla\Phi|}{|\Phi|}\longrightarrow\infty
 \qquad\text{as}\qquad 0<|\Phi|\longrightarrow0. \tag{9}
\]
For a short proof, suppose a sequence with bounded ratio tends to a zero. In a compact box about that zero the set
\(0<|\Phi|,\ |\nabla\Phi|\le C|\Phi|\)
is definable using restricted analytic functions. By [curve selection, Lợi, Theorem 2.15](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=9) it contains a definable \(C^1\) curve tending to that zero. By [monotonicity, Theorem 2.6](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=4) its two coordinates are each monotone or constant sufficiently near the end. Hence this portion has finite length. The bound on the gradient of \(\log|\Phi|\) would give a finite variation there, contradicting convergence to a zero. This proves (9).

Second, choose \(w\in(-H,-H+1)\) so that every point of
\[
 \{\Phi=0,\ R=w\}\cap\overline{\mathcal O}
\]
which is approached by negative values of \(\Phi\) has a neighborhood with
\[
 \Phi=u\,g^j,\qquad u\ne0,\quad j\ge1,\quad
 \nabla g,\nabla R\ \text{linearly independent}. \tag{10}
\]
Indeed near a nonzero analytic germ vanishing at a point, the zero set away from that point locally has smooth analytic support with a fixed positive multiplicity. To see this, choose a nonvertical polynomial preparation as in [the local graph argument](COMPACTNESS.md#4-fixed-k-slices). Factor the Weierstrass polynomial over the field of meromorphic germs in the first coordinate. Outside the central value of that coordinate, in a sufficiently small punctured interval, the distinct roots are simple in the square-free polynomial and do not meet, by its nonzero discriminant. Their multiplicities in the original polynomial are fixed locally by the factorization, giving a unit times a power of the graph equation. At the central coordinate the only nearby zero is the central point. Thus finitely many such boxes covering the relevant compact zero set suffice, leaving only finitely many exceptional central values of \(R\). Identically zero germs cannot be approached by negative values. On each of the resulting open analytic arcs the restriction of \(R\) has only countably many critical values, since its derivative has isolated zeros or vanishes identically. Avoid all these values in choosing \(w\). At a transverse point this gives (10) after shrinking the neighborhood.

### Deformation to a fixed negative level

For any sufficiently large \(n\) truncate the positive extreme at \(\mathfrak r\ge a_n+w\). In the chosen data region its exact representation is
\[
 \Phi+\varepsilon_n c_n=0,\qquad R_n\ge w .
\]
We show this is a compact smooth one-dimensional manifold with boundary, diffeomorphic to
\[
 \boxed{\displaystyle \Phi=-\varepsilon,\qquad R\ge w,\qquad A\in\mathcal O } \tag{11}
\]
for every sufficiently small \(\varepsilon>0\). In particular the same single analytic function and fixed truncation describe the topology of all sufficiently late fibers.

Interpolate \(c_n\) linearly to \(1\), \(R_n\) to \(R\), and the small scale \(\varepsilon_n\) to \(\varepsilon\). The interpolated coefficient \(c'\) is bounded above and away from zero with bounded \(C^1\) norm, and the interpolated \(R'\) tends to \(R\) in \(C^1\). All solutions of the interpolated truncated equations stay in a compact subset of \(\mathcal O\) for large \(n\) and small \(\varepsilon\). Indeed otherwise take a limiting point \(A_*\) on the outer boundary, with \(n\to\infty,\ \varepsilon\to0\). It satisfies \(\Phi(A_*)=0,\ R(A_*)\ge w\), and is approached by negative values of \(\Phi\). Such a point must lie in \(\mathscr C\). At \(A_*\) the exact left side of (8) is positive. At any nearby point with \(\Phi<0\) it is negative for all sufficiently large \(n\). On a small segment between the two, inside the slightly larger domain of the charts, there is an exact root. The strict margin \(w>-H\) and (7) make its ratio at least \(a_n-H\) for sufficiently close points and large indices. Taking successively closer negative points gives genuine profiles with left inputs converging to \(A_*\), as claimed. This contradicts \(\mathscr C\subset\mathcal O\).

On each interpolated zero the gradient in \(A\) of the equation \(\Phi+\varepsilon' c'=0\) is nonzero, by (9) since \(\varepsilon'=|\Phi|/c'\). At the boundary \(R'=w\) it is transverse to \(\nabla R'\) by (10). In fact along any converging sequence approaching such a limiting zero, the direction of \(\nabla\Phi\) up to sign tends to the direction of \(\nabla g\), and the correction \(\varepsilon'\nabla c'\) is negligible by (9). These are uniform assertions by compactness and the preceding sequence argument.

The truncated fibers are therefore diffeomorphic throughout the interpolation. For example lift unit speed in the interpolation variable to a vector field on its zero set tangent to the truncation boundary. The nonvanishing gradient and boundary transversality give such lifts in local implicit coordinates, which can be combined by a partition of unity. Compactness gives the flow and its inverse between the two ends. This proves (11).

### Counting components and reassembling the fiber

The cut value \(a_n+w\) lies in the interior uniqueness range. Thus the extreme piece has exactly two boundary points, one of each sign of \(W(-1)\). A compact smooth one-dimensional manifold with these two boundary points consists of one interval and a finite number of circles. The interval contains an affine point because the sign changes. There is just one affine resonance at this positive ratio side for large \(n\), by the [resonance comparison](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant) and the reflected pair of ratios. Thus each other component has constant sign.

The numbers of circles of each sign are independent of large \(n\). To see the sign assertion in the deformation to (11), we check that for any of the sufficiently small perturbations used above there is at most one intersection with \(\lambda(A)=0\). At any such limiting intersection the data are affine and in \(\mathscr C\) by the same negative-value argument. The only possible affine left half-line with limit \(E_+\) is the constant upper shot, since the volume coordinate goes to infinity and \(G\) is bounded. Near this shot the restriction of \(\Phi\) to the affine curve has nonzero derivative. Indeed there \(\Gamma_i=0\), so \(P_s=0\) and \(\Phi=p_i\). In unit inward slope coordinates the affine family has
\[
 G=g+c x,\qquad Q=x+(3g-1)x^2+c x^3.
\]
At \(c=0,\ g=m\) the affine constraint \(K=K_{\rm hom}(g)\) has nonzero \(g\)-derivative. Hence \(c\) is a local coordinate at fixed \(K\), by the implicit function theorem on the affine jet formula, or by inserting \(P(0)=c+2g(1-g)\) in \(W(0)=0\). At fixed \(x\), differentiation of \(U_x\) at \(c=0\) gives \((2-m)/(m(1-m))>0\), using \(L=2-2G+(QF_x)_x\). The variation of \(g\) contributes zero since \(U_x=0\) identically for every constant \(G\). Thus \(p_i=q U_x\) has nonzero derivative also at fixed positive \(s_0\).

The exact affine intersection is strictly above the cut, with a uniform margin in \(R_n-w\), by the choice of the interior uniqueness range through \(a_n-H+1\). Therefore the unique nearby intersection persists throughout the deformation and lies in the interval component. Equivalently the two boundary signs are unchanged throughout, since no limiting affine intersection is at the cut. The circles never cross the affine curve. Their signs are thus the signs of \(-\lambda(A)\) on the circle components of (11). This gives the two integers \(m_\pm(K)\), including their independence of small \(\varepsilon\).

Reflection gives the negative-ratio extreme piece. The intervening region consists of the two arcs of [the slope-ratio theorem](FIXED_K_TAIL.md#5-the-two-sided-matching-equations). Each sign connects the corresponding boundary point of the first interval to the one of the second interval. These four arcs form a single circle containing the two affine points. Smoothness at the cuts follows from their regularity in the slope-ratio coordinate. All remaining circles are paired by reflection. On the distinguished circle, reflection exchanges the two sign arcs at even orders and fixes one point of each at odd orders, by the same slope-ratio theorem and since a fixed point must have equal slopes. This proves the theorem and the statements on the quotient.

In particular, at **each fixed \(K\)** only finitely many orders can have singular vertices, isolated points, or fixed-level components of more complicated graph type. The number of additional components is eventually fixed by (11), without an assumption of nonsingular limiting matching roots.
