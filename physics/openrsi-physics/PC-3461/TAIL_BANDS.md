# High orders on a whole band of angular constants

Put \(K_*=32/729\). As in [the fixed-level stabilization theorem](TAIL_STABILIZATION.md), the order-\(n\) space has ordered axes and includes the affine resonances. Denote reflection by \(\iota\). The constants \(m_\pm(K)\) count the additional circles at high orders in the positive extreme of the log slope ratio, distinguished by the sign of \(W(-1)\).

**Theorem.** Let \(J=[K_1,K_2]\) be any closed nondegenerate interval in \(0<K<K_*\).

1. For all sufficiently large orders, the entire order-\(n\) space on \(J\) is a compact smooth surface, possibly disconnected, with boundary the fibers at \(K_1,K_2\). Its topology with the two boundary levels marked and with reflection is eventually independent of \(n\) within each parity. In fact one common compact surface with corners, made from a negative level of a three-variable analytic function, supplies each of two end pieces. Section 3 describes the gluing.
2. There is a finite set \(E\subset J\) and there are \(c,C>0\) such that every critical value of \(K\) on these surfaces satisfies
   \[
     0<\operatorname{dist}(K,E)\le C e^{-cn}. \tag{1}
   \]
   If \(E\) is empty there are no such critical values. In particular the topology changes of all high-order fibers on this band can accumulate only at finitely many levels. The functions \(m_+(K),m_-(K)\) are constant on each interval of \(J\setminus E\), and are bounded on \(J\). For every sufficiently large \(n\), outside the exponentially small neighborhoods and also at the points of \(E\) the full order-\(n\) fiber is the list of [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md) with these integers.
3. For each \(\kappa\in(0,K_*)\) the whole order-\(n\) space over \(K\ge\kappa\) is likewise a compact smooth surface with reflection, of eventually constant topological type within each parity. Its boundary is its fiber at \(\kappa\). There is just one nondegenerate global maximum of \(K\) at \(M_n\) for these orders. All other critical levels satisfy (1) for a finite set \(E\subset[\kappa,K_*)\). Thus the number of components and all Betti numbers of the whole surface on this strip are bounded independently of the order.

The assertions concern smoothness of the **total surface**. Inside the small exceptional intervals they allow critical fibers. The topology statement matches the marked boundary levels and need not match interior values of \(K\). The subsequent [all-angle proof](FULL_PROJECTION.md#3-uniformity-in-angular-constant) uses the estimates below to rule out extra critical points uniformly on every such band for sufficiently high orders. It also gives \(m_\pm(K)=0\) at every level. We prove the statements using uniform versions of the estimates in [FIXED_K_TAIL.md](FIXED_K_TAIL.md) and [TAIL_STABILIZATION.md](TAIL_STABILIZATION.md).

## 1. Uniform analytic data at a positive extreme

Use the notation of the fixed-level proof, in particular
\[
 \mathfrak r=\log(k_R/k_L),\qquad
 d(K)=\pi\gamma(K)/\omega(K)>0,\qquad
 a_n=(n+1)d(K),\qquad \varepsilon_n(K)=e^{-a_n}.
\]
Here \(k_L,k_R\) are the positive inward slopes. The log data \(A=(\log G,\log P)\) at the left endpoint in unit-slope normalization are two real coordinates before matching. Work on a slightly enlarged compact interval \(J'\) still inside \(0<K<K_*\), with \(J\) in its interior. Choose \(H>0\) sufficiently large, as further specified below, and take the positive extreme region \(\mathfrak r\ge a_n-H\).

Let \(\mathscr C\) now be the set of limits in \((K,A)\) with \(K\in J'\) for this extreme along \(n\to\infty\). It is compact by the uniform axis bounds and a diagonal argument. The [uniform properties of these data](TAIL_STABILIZATION.md#1-limit-data-at-the-smaller-axis) follow unchanged. Indeed all the proofs used there are by sequences with \(K\) tending to an interior value and all sequences in \(J'\) admit such a subsequence. Choose common finite cuts at time \(s_0\) from the left axis and at \(p=-p_0\) on the outgoing affine end. The smallness and transversality requirements hold uniformly by compactness and [the affine end formulas](FIXED_K_TAIL.md#2-outward-passage-from-the-central-crossing). The maps of those cuts and the initial and terminal surface data are real analytic in \(K\), locally on neighborhoods of their compact domains. The terminal affine reference depends analytically on \(K\) and is selected by the indicated end and transverse cut. Uniqueness makes its local surface descriptions agree near that reference on overlaps.

Use a finite union \(\mathcal O\) of bounded open boxes covering \(\mathscr C\), with closure in the common matching neighborhood and with \(0<K<K_*\). Then on a neighborhood of \(\overline{\mathcal O}\) the exact tests from [Sections 2–3 of TAIL_STABILIZATION.md](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n) take the form
\[
 \boxed{\displaystyle
      \Phi(K,A)+\varepsilon_n(K)c_n(K,A)=0,\qquad
      \mathfrak r=a_n+R_n(K,A).} \tag{2}
\]
The functions \(\Phi,R\) are real analytic there, and
\[
 c_n\longrightarrow c_\infty>0,\quad R_n\longrightarrow R
       \qquad\text{in }C^1(\overline{\mathcal O})
       \quad\text{including derivatives in } K . \tag{3}
\]
As in that proof, every zero gives a profile with the stated order and ratio, and all profiles in the designated extreme with \(K\in J'\) are covered for large \(n\). The same exact tests apply locally beyond \(\overline{\mathcal O}\). The maps at any fixed sufficiently large \(n\) are analytic, with reconstruction also at the resonances by the divided mode. The inverse reads off \(K,A\).

Here are details for the new parameter estimates. On the long passage, take time \(t=\omega(K)(s-s_0)\) and use the phase length \(T=\omega(K)T_{\rm old}\), where \(T_{\rm old}\) is the length used in [the fixed-level proof](TAIL_STABILIZATION.md#length-and-slope). In the linear conjugation of the mode the propagator now has the form
\[
 e^{-\lambda t/2} S(K)\operatorname{Rot}_t S(K)^{-1},\qquad
 \lambda=\gamma(K)/\omega(K).
\]
Use the first column \((1,0)\) and second column \(-(M_++\gamma I/2)(1,0)/\omega\) for \(S\), with \(M_+\) in the original time. Thus \(S\) and its inverse are analytic. The other exponential rates in the passage are \(-2\lambda,\lambda\). Take small complex neighborhoods of the real \(K\) values with \(\Re\lambda\) bounded away from zero. For real times use exactly the weights of the [long boundary problem](FIXED_K_TAIL.md#the-central-boundary-problem) with rate \(\Re\lambda\). For \(T=T_0+u_0\) with \(T_0\) real large and \(|u_0|\) bounded, integrate on the linearly rescaled interval. All the kernels satisfy the same bounds up to uniform constants since the change in \(\lambda t\) at each time is bounded and the imaginary part of the rotating time is bounded. This gives the same contraction on uniform complex neighborhoods, and analytic dependence there by iteration. In the half-line contractions the same estimates apply at real \(t\) with complex \(K\), with exponential bounds uniform on the neighborhoods. The integral defining the stable phase transfer converges normally since after removing the exponential and free rotation the perturbation is integrable with an exponential tail. The finite scaled transfer and its inverse are bounded on the indicated complex neighborhoods by the same integral estimate.

In these coordinates the left side of the [phase equation](TAIL_STABILIZATION.md#length-and-slope) is \(T+\psi(K,A)+o(1)\) with target \((n+1)\pi\). The angle lifts are analytic locally, with their real lifts chosen by the regular germs. To obtain derivative bounds on the small error, take \(T=(n+1)\pi+u\) for bounded real \(u\). After removing the free rotation, the relevant real vectors and their limiting approximations have norms uniformly bounded above and away from zero, and have bounded holomorphic extensions on uniform small neighborhoods by the transfer estimates. Consequently the uniquely small error of angle has a bounded holomorphic extension locally on uniform neighborhoods, using a local logarithm of the complexified angle ratio or the two real components and arctangent. Convergence on real sets follows from the splitting proof of the fixed-level result, allowing \(K\) to converge in a compact interval. Cauchy estimates and real differences prove \(C^1\) convergence also in \(K\), without differentiating a rotation of frequency depending on \(K\) over a time of order \(n\). The implicit solution \(T=(n+1)\pi-\psi+o(1)\) has the same derivative control for the bounded correction. The remaining integrals of the decaying remainders in the formulas for \(c_n,R_n\) have uniformly bounded holomorphic extensions before this substitution by the weighted estimates. Their real limits are analytic in \(K,A\) by the normally convergent half-line integrals. This gives (3) by the same derivative argument, since the scale and length factors left after removing \(\varepsilon_n,a_n\) involve only \(\lambda\) and the bounded phase correction.

## 2. A fixed analytic cut

For gluing it is useful to cut (2) at \(R=w\) using the **limiting** function, with \(w=-H+1/2\). We give details to keep this cut fixed during the deformation. The needed interior estimates are the following, with \(K\in J'\) and both choices of sign of \(W(-1)\).

* The portion \(|\mathfrak r|\le a_n-H+2\) has exactly one profile per sign at each ratio and is parametrized regularly by \(K,\mathfrak r\).
* On this portion, the derivatives of \(A\) in \(\mathfrak r\) at fixed \(K\) are uniformly bounded.

The first assertion with the additional free \(K\) variable follows from the nonsingular [two-wing matching proof](FIXED_K_TAIL.md#existence-and-uniqueness-away-from-the-extremes) at all sufficiently large \(H,n\). For the second, if there were no uniform bound for large margins and orders we could take a sequence with \(a_n-|\mathfrak r|\to\infty,\ n\to\infty\) and unbounded derivative. In the scaled variables of that proof, keep the two reference times and amplitude scale fixed at each selected solution and vary the prescribed ratio locally. The matching Jacobians have a subsequence tending to the nonsingular matrix of (17) there. The prescribed ratio enters only the scale difference equation, with derivative of modulus one. Thus the derivatives of the two bounded time corrections, scaled amplitude and initial angle are bounded. The data at the left cut in \(r,\Gamma\) have bounded derivatives in these variables by [the three end estimates](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities). Recover the axis data using the smooth terminal surface with its signed radial coordinate. The radius has bounded derivative by the scaled nonzero mode transfer, including when the solution radius tends to zero. This proves the second assertion. We take \(H\) sufficiently large for these two bounds and then work at sufficiently large \(n\).

At the positive extreme where
\[
     -H\le\mathfrak r-a_n\le-H+1
\]
the exact profiles satisfy \(R_n=\mathfrak r-a_n\). Thus along each interior graph there
\[
       \frac{dR}{d\mathfrak r}=1+o(1)
\]
uniformly by (3) and the second assertion. There is precisely one intersection \(R=w\) per sign at each \(K\), transverse in the ratio coordinate. By uniform closeness of \(R_n,R\), all points cut out in the matching region by (2) and \(R\ge w\) have \(\mathfrak r>a_n-H\), and all exact profiles with \(\mathfrak r\ge a_n-H+1\) lie strictly inside this cut.

We will repeatedly use the following compactness observation. If
\[
 (K,A)\in\overline{\mathcal O},\qquad K\in J,\quad
 \Phi(K,A)=0,\quad R(K,A)\ge w
 \tag{4}
\]
is approached by negative values of \(\Phi\), then \((K,A)\in\mathscr C\). Indeed at this point the left side of (2) is strictly positive. At any nearby negative point it is negative for sufficiently large \(n\). Interpolating along the segment, within the slightly larger matching neighborhood, gives an exact root. Taking ever closer negative points and sufficiently large orders gives roots tending to the specified point. Their \(K\) values lie in \(J'\) and the ratio condition holds by the strict margin \(w>-H\) and (3). Thus their limit belongs to \(\mathscr C\). In particular all points in (4) approached by negative values lie strictly inside \(\mathcal O\). At such points with \(R=w\), the derivative \(\nabla_A R\) is nonzero. This follows by taking the same exact roots tending to that point, since \(dR/d\mathfrak r\to1\) there and \(dA/d\mathfrak r\) is bounded. Thus \(R=w\) is a regular analytic cut near every relevant limiting point, including on either boundary \(K=K_i\).

## 3. Total smoothness and topology

The fixed model for the entire positive extreme in \(J\) will be the surface
\[
 \mathscr S_\varepsilon=
 \{(K,A)\in\mathcal O:\ K\in J,\ R(K,A)\ge w,\ \Phi(K,A)=-\varepsilon\},
 \qquad 0<\varepsilon\ll1 . \tag{5}
\]
To pass from the exact surface (2) to (5) use \(0\le t\le1\) and
\[
 \sigma_t=(1-t)\varepsilon_n(K)+t\varepsilon,\qquad
 b_t=(1-t)c_n+t,\qquad
 \Phi+\sigma_t b_t=0 . \tag{6}
\]
The coefficient \(b_t\) is bounded above and away from zero with bounded first derivatives in \(K,A\). For sufficiently large \(n\) and small \(\varepsilon>0\), all solutions of (6) with \(K\in J,\ R\ge w\) in \(\overline{\mathcal O}\) stay in a compact subset of \(\mathcal O\). Otherwise a subsequence with \(n\to\infty,\varepsilon\to0\) would give a limiting point (4) approached by negative values, on the outer boundary, contrary to Section 2. All relevant limiting points with equality \(R=w\) have the regularity there established.

Apply the [Łojasiewicz gradient inequality, Feehan, Theorem 1](https://msp.org/gt/2019/23-7/gt-v23-n7-p02-p.pdf) to \(\Phi\) in the full space and also to each restriction to a boundary face \(K=K_i\) or \(R=w\), including the two intersections of faces. Use regular analytic coordinates on those faces near the relevant limiting points. In each case near the compact set of limiting zeros we have
\[
      |d\Phi|_{\rm face}\ \ge c_1 |\Phi|^\theta,\qquad 0<\theta<1 ,
\]
with \(c_1>0\) uniform, taking a finite cover and using continuity at regular zeros. The full space is included by omitting the face restriction. The perturbation derivative in any of these coordinates is
\[
  O\big(\sigma_t+(1-t)(n+1)\varepsilon_n(K)\big)=o(\sigma_t^\theta).
\]
Indeed the second term divided by \(\sigma_t^\theta\) is at most
\((n+1)\varepsilon_n(K)^{1-\theta}\), which tends uniformly to zero by \(d(K)>0\) on the compact band. Since \(|\Phi|\asymp\sigma_t\) on (6), the differential in the indicated variables cannot vanish at a zero. This proves smoothness and transversality to all faces throughout the interpolation, uniformly for large \(n\) and small \(\varepsilon\).

It follows that the exact positive end and (5) are diffeomorphic as compact surfaces with corners, preserving each marked face. For example on the zero set of (6) lift unit speed in \(t\) to a vector field tangent to the boundary faces. This can be done in local implicit charts using the nonvanishing derivative on the smallest face through each point, then by a partition of unity. Compactness gives the desired flow and its inverse. The face at \(R=w\) consists of two disjoint intervals running from \(K_1\) to \(K_2\), since this is true of the exact face in Section 2.

One can mark the affine locus as well. Put \(\lambda_0=G_{xx}(0)\) at the left axis in unit-slope normalization, so \(-\operatorname{sgn}\lambda_0\) records the sign of \(W(-1)\) away from this locus. At a limiting intersection of (4) with \(\lambda_0=0\), the left half-line is affine and tends to \(E_+\), hence constant. At this shot \(\lambda_0\) is a regular equation in \(A\) and the derivative of \(\Phi\) along \(\lambda_0=0\) at fixed \(K\) is nonzero by [the affine intersection test](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber). Such intersections stay away from \(R=w\). In fact the exact affine profiles are outside the interior range through \(\mathfrak r=a_n-H+2\). Near any limiting constant shot with \(R=w\), at its fixed \(K\) the affine derivative test and (3) would give nearby exact affine roots with ratio in the interior range. This is impossible. Thus one can choose the lifts for (6) tangent also to \(\lambda_0=0\) there by the same local construction. The affine arc and the two signs are preserved. In particular the two intervals of the cut face have opposite signs.

Take two copies of (5), one for the positive extreme and one for the reflected negative extreme. The rest of the band consists of two rectangles, with coordinates \(K\) and a linearly rescaled log slope ratio, one rectangle on each sign side. Indeed Section 2 describes all intermediate profiles, and their two cutting ratios depend smoothly on \(K\) on either side. The rectangle of sign \(\eta=\pm1\) joins the interval marked \(\eta\) on the positive copy to the one marked \((-1)^{n+1}\eta\) on the reflected copy, using the sign of the **reflected** profile for the latter label. The attachments respect the two boundary levels. Reflection swaps the copies and interchanges the ends of the rectangles with this same sign permutation.

This description determines the topological type, including the marked affine set and reflection. To see that no choices of attaching maps matter, use the same face-preserving identification on the positive copies of two orders of the same parity and its reflection on the other copies. On either rectangle the induced maps on the ends are increasing homeomorphisms of \(J\) fixing both endpoints. In product coordinates interpolate them linearly across the rectangle, leaving its rescaled ratio coordinate unchanged. This is a homeomorphism by strict monotonicity and compactness. Taking that coordinate in \([-1,1]\), reflection negates it and exchanges the endpoint maps, so the extension is equivariant. The glued surface is smooth along the cuts by their exact transversality in the interior graphs. This proves assertion 1.

## 4. Location of all critical values on the band

On the interior rectangles the level \(K\) is a regular coordinate, also across their attaching curves. In the positive extreme a critical point at a zero of (2) requires
\[
           |\nabla_A\Phi|\le B|\Phi|,\qquad \Phi<0, \tag{7}
\]
where \(B\) is fixed larger than the uniform bound for \(|\nabla_A\log c_n|\) from (3). Indeed the derivative in \(A\) of the first equation of (2) must vanish, since its total differential is nonzero. The same criterion applies after reflection. For every fixed \(K\), (7) stays a positive distance in \(|\Phi|\) from zero on its compact slice of \(\overline{\mathcal O}\), by the gradient inequality on that slice.

We show this last restriction is uniform except at finitely many levels, with a power bound. Here use the globally subanalytic structure, in which restricted analytic functions are definable and every definable subset of the real line is a finite union of points and intervals. See [Rainer, Sections 6.1–6.2](https://www.mat.univie.ac.at/~armin/publ/arc-smooth.pdf#page=24) also for the compact definable Łojasiewicz inequality used below. All the sets in the following argument are definable because \(\Phi\) and its derivatives are analytic on neighborhoods of the finitely many closed boxes making up \(\overline{\mathcal O}\).

Let \(X\) be the closure of the subset of \(\overline{\mathcal O}\) with \(K\in J\) satisfying (7), and put
\[
         E=\operatorname{pr}_K\bigl(X\cap\{\Phi=0\}\bigr).
\]
This is compact and definable. If it contained an open interval, then for each positive integer \(j\) the projection of (7) with \(0<|\Phi|<1/j\) in the indicated boxes and band would be dense there. Being definable it would omit only finitely many points of that interval. One could choose a single \(K\) outside the countable union of these omissions, contradicting the fixed-slice estimate. Thus \(E\) is finite.

If \(E=\varnothing\), \(|\Phi|\) has a positive lower bound on \(X\) if this set is nonempty. Hence no high-order critical values occur. Otherwise on \(X\) the continuous definable function \(\operatorname{dist}(K,E)\) vanishes wherever \(\Phi=0\), so there exist \(C_1,N>0\) with
\[
      \operatorname{dist}(K,E)^N\le C_1 |\Phi| .
\]
Applied to (2) this proves the upper bound in (1). At each of the finitely many points of \(E\) the fixed-slice estimate excludes critical points for sufficiently large orders. This proves the strict lower bound as well.

On any closed interval of \(J\setminus E\), the high-order surfaces are consequently regular over the entire interval for all sufficiently large orders. Restricting to the truncated positive end, \(K\) is also regular on the side face and on the affine arc by Sections 2 and 3. We can lift unit speed in \(K\) there by a vector field tangent to that face and to the affine arc. Compactness gives a product, preserving the two sign labels. The numbers of additional circles of each sign in the positive end are therefore constant there, and at each fixed level they equal \(m_\pm\) for all sufficiently large orders. The cut in Section 2 differs from the one in [the fixed-level proof](TAIL_STABILIZATION.md#deformation-to-a-fixed-negative-level) only within the regular interior graphs if the same sufficiently large \(H\) is chosen. Moving the cut there adds or removes only collars of the boundary points. Thus \(m_\pm\) are constant on each interval of \(J\setminus E\) and bounded on \(J\).

In fact choose one fixed sample level in every such interval. For large orders, each interval remaining after removing the closed neighborhoods in (1) contains its sample, since there are only finitely many intervals and the neighborhoods shrink to points. Apply the same product argument between that sample and any other level of the remaining interval. The fixed-level result at the samples and at \(E\) proves the claimed uniform list, completing assertion 2.

## 5. Including the upper limit

If \(\kappa\) is in the range of [the near-extremal theorem](NEAR_EXTREMAL.md), the conclusion follows directly by its disk and collar argument, since for large \(n\) one has \(\kappa<K_n\). Otherwise choose \(K_2\) in that range, with \(K_2>\kappa\). Use the band result on \([\kappa,K_2]\). At the upper boundary there is precisely one circle for large \(n\). Attach the disk over \(K\ge K_2\), with its unique nondegenerate maximum. The equivariant homeomorphism at the upper boundary between two large orders of the same parity extends to these disks. Indeed in the disk coordinates of the near-extremal theorem, reflection acts by a fixed orthogonal involution for that parity. The radial extension of the boundary homeomorphism commutes with the involution. This proves assertion 3. There is no assertion here of preserving an interior level of the attached disk by this extension.

In particular, on any strip \(K\ge\kappa>0\) **all but finitely many orders have a smooth two-dimensional total space** wherever represented. The possible lower critical levels of these orders are confined to exponentially shrinking neighborhoods of a finite set. Over the entire open range, their accumulation levels away from \(0,K_*\) therefore form a locally finite set. These statements do not give an order threshold uniform down to \(K=0\).
