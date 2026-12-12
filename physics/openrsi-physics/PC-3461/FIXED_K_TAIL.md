# The high-order AdS fibers at fixed angular constant

Use the normalized orientation of [the matching problem](MATCHING.md). Let \(k_L,k_R\) be the two positive inward slopes of \(Q\), and set
\[
 \mathfrak r=\log(k_R/k_L).
\]
For \(0<K<K_*=32/729\), let \(m\) be the **upper** homogeneous root
\[
 1/3<m<1/2,\qquad K=8m^3(1-m)^2(1-2m),\qquad
 \gamma=\sqrt{3m-1},\quad \omega=\tfrac12\sqrt{25-35m}.
\]
This root is unique by strict decrease on the indicated interval. It describes the state approached in a long region, where the normalized interval profile itself need not be homogeneous.

**Theorem.** On every compact subinterval of \(0<K<K_*\) there exist \(C,N\) such that for every \(n\ge N\) the following hold.

* If \(|\mathfrak r|\le\pi\gamma n/\omega-C\), there are exactly **two** order-\(n\) profiles with the axes ordered at that slope ratio. They are non-affine, one for each sign of \(W(-1)=G'''(-1)/G(-1)\), and on each side \(\mathfrak r\) is a regular local coordinate.
* If \(|\mathfrak r|\ge\pi\gamma n/\omega+C\), there are no such profiles, even including affine resonances.
* At odd orders the two profiles with equal slopes are both even and exhaust the even profiles of that order. At even orders the two equal-slope profiles are exchanged by reflection.

Thus any unresolved part of these high-order fibers is confined to two regions of bounded width in the log slope ratio about \(\pm\pi\gamma n/\omega\). The theorem does not assert global uniqueness at a prescribed slope ratio in these regions. It is complementary to [the bounded-deficit result](BOUNDED_DEFICIT.md), which treats the whole fiber in a different range of \(K,n\).

The [symbolic checks](verify_fixed_k_tail.py) verify the coordinate determinant, transport equation, affine orientation and frequency. We give a sequence proof to avoid any prescribed choice of the constants. Along sequences \(n\to\infty\) we may take \(K\) converging to an interior value. All the local estimates below are uniform for \(K\) near that value.

## 1. The middle of a long profile

Set \(F=\log G,\ B=\log P,\ U=2F+B,\ L=P/G,\ J=K/(GP^2)\). Use \(s\) increasing from either chosen direction, with \(dx/ds=q=\sqrt Q\) in a volume coordinate increasing in that direction. Write
\[
 r=Q_x/q,\quad v=F_s,\quad p=U_s,\quad
 Z=p^2-3pv+3v^2,\qquad D=6G+L+J-4.
\]
Then \(L=e^{U-3F},\ J=K e^{3F-2U}\). By the [logarithmic equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) and energy,
\[
 \begin{aligned}
 q_s&=r q/2,\qquad r_s=6G-2-r^2/2,\\
 F_s&=v,\qquad v_s=-2+2G+L-rv/2,\\
 U_s&=p,\qquad p_s=rp/2-Z,\qquad rp=Z+D .
 \end{aligned} \tag{1}
\]
In particular \((p/q)_s=-Z/q\), and \(Z\) is positive definite in \(p,v\). The [uniform axis bounds](COMPACTNESS.md#1-uniform-axis-bounds) and [middle estimates](COMPACTNESS.md#2-the-middle-interval-has-bounded-length) place the state \((r,F,U,v,p)\) in a fixed compact set outside short regular end pieces. Those estimates apply before using any bound on the order. The end pieces have bounded \(s\)-length. The total length tends to infinity since the mode zeros are separated by at least \(\pi/\sqrt{15}\) in \(s\), by [the oscillation bound](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound).

Write \(F_0=\log m,\ U_0=\log(2m^3(1-m))\). Every translated limit with both axes at diverging \(s\)-distances has
\[
 F=F_0,\quad U=U_0,\quad v=p=0,\qquad
 r=\pm2\gamma\quad\text{or}\quad r=2\gamma\tanh(\gamma(s-s_0)). \tag{2}
\]
Here and below parameters in limiting formulas take their limiting values.

To prove this, take any full-line limit in the compact set. Since \(p/q\) is nonincreasing, \(U\) has finite limits at both infinite ends. Any further translation to either end gives a trajectory with constant \(U\), hence \(Z=0\). Then by (1) \(G\) is a homogeneous root and \(r_s=6G-2-r^2/2\) on the whole line. Boundedness requires the upper root. Therefore the original full-line limit has \(F\to F_0,\ U\to U_0,\ v,p\to0\) at both ends. Also \(r\) at either end tends to \(2\gamma\) or \(-2\gamma\). Indeed for each closed interval strictly inside \((-2\gamma,2\gamma)\) the derivative there is eventually bounded below by a positive constant, so there can be at most one crossing sufficiently far out. All limit values lie in the closed interval by the translated scalar equation.

If \(r\to-2\gamma\) as \(s\to-\infty\), then \(q\to\infty\) there and \(p/q\le0\) everywhere. Since the two limits of \(U\) agree, this forces \(U\) constant. If \(r\to2\gamma\) as \(s\to-\infty\), \(q\) instead decreases exponentially towards that end. The mode
\[
 W=G_{xxx}/G,\qquad Y=q^{7/2} W,\qquad
 Y_{ss}+\left(\tfrac{35}2 G-\tfrac52-\tfrac{35}{16}r^2\right)Y=0 \tag{3}
\]
is defined on the full-line trajectory by (1) and the scalar identities of [MATCHING.md](MATCHING.md). Here \(Y,Y_s=O(q^{1/2})\), since \(q^3 W\) and its \(s\)-derivative are smooth expressions in the compact state. The potential tends to \(\omega^2>0\). A nonzero solution cannot decay exponentially there, because \(|(\log(Y_s^2+\omega^2Y^2))_s|=o(1)\). Thus \(W=0\). By \(QW_x+3Q_xW+10G_{xx}=0\), \(G\) is affine in \(x\), so its equal limits at the two ends force it constant. This proves (2) by the remaining equations. The same mode argument applies at \(+\infty\) if \(r\to-2\gamma\), including on a half-line.

In particular, uniformly far from the axes, the first four quantities in (2) are close to their indicated values, and \(r\) is close to the interval \([-2\gamma,2\gamma]\). A crossing of \(r=0\) there is strictly upwards and unique in the deep part. These statements follow by compactness and translation.

### One long side or two

After passing to a subsequence either there is a central crossing \(r=0\) with both \(s\)-distances to the axes diverging, or outside bounded end pieces the entire trajectory is arbitrarily close to one constant state in (2). For the latter statement, if no such subsequence of crossings exists, the presence of any sequence of interior states deep in the interval with \(r\) away from both limiting constants would give the hyperbolic tangent trajectory by translation, and hence a crossing a bounded distance away. The sign is then fixed on the long part by continuity.

We will use coordinates regular near all of (2). Put
\[
 \Gamma=(g_2,w_3)=(q^2G_{xx}/G,\ q^3W).
\]
The equations give exactly
\[
 \Gamma_s=M\Gamma,\qquad
 M=\begin{pmatrix}r-v&1\\ -10G&-3r/2\end{pmatrix}. \tag{4}
\]
The first row follows by differentiation and the second by the scalar equation for \(W\). The four coordinates \((r,p,\Gamma)\) determine the energy state analytically near (2). Indeed the energy solves for \(U\), since \(D_U=2\gamma^2\) and \(D_F=0\) there. At fixed \(r,p=0\) write \(X=F-F_0\) and \(\Omega^2=6-8m\). The first variation of \(g_2\) is \(-\Omega^2 X-r v\), using \(g_2=v_s+v^2-rv/2\). At the reference state \(r_s=2\gamma^2-r^2/2\). Thus the linearization of the second coordinate \(w_3=(g_2)_s-(r-v)g_2\) is
\[
 2r\Omega^2 X+(-\Omega^2-r_s+3r^2/2)v .
\]
The determinant is \(\Omega^2(\Omega^2+2\gamma^2)>0\). In deriving this formula, \(p=0\) remains zero to first order by (1). The coordinates are therefore valid uniformly on a neighborhood of the compact reference segment.

At \(r=2\gamma,\ p=\Gamma=0\), denote the matrix in (4) by \(M_+\). Its eigenvalues are \(-\gamma/2\pm i\omega\). Choose an orientation-preserving real matrix \(S\) with
\[
 e^{M_+ s}=e^{-\gamma s/2} S R_{\omega s}S^{-1},
\]
where \(R_\theta\) is clockwise rotation by \(\theta\). Such a choice is possible continuously in \(K\) near the specified value since \((M_+)_{21}<0\).

In the case of just one long side choose direction so the long part is close to this state. On a length-\(T\) interval of sufficient closeness, \(\int(|r-2\gamma|+|p|+|\Gamma|)\,ds\) is bounded independently of \(T\). Indeed (4) gives forward exponential decay at a uniform rate by the stable matrix estimate and small perturbation, also for \(\Gamma=0\). Integrate \(p_s=rp/2-Z\) backwards with an exponentially decaying kernel. Since \(Z\lesssim p^2+|\Gamma|^2\), the resulting integral estimate for \(\int|p|\) absorbs the \(p^2\) term. Then \(r-2\gamma\) obeys a forward stable scalar equation with source \(O(|p|+|\Gamma|)\), proving the assertion.

Consequently by (1) and (3),
\[
 |\mathfrak r|=\gamma T+O(1),\qquad n=\omega T/\pi+O(1). \tag{5}
\]
Here use the normalized nonzero mode in (3) also at affine resonances. The angle of \((Y_s,\omega Y)\) has derivative \(\omega\) up to a constant times the absolute difference of the potential from \(\omega^2\). This difference has bounded integral, and at zeros the angle crosses a multiple of \(\pi\) positively. End pieces contribute bounded zero counts by separation. Also \(q\) at either cutoff is comparable to the corresponding inward slope, by the uniform axis germs and bounded travel in the compact state. This proves (5).

From now on consider the case of a central crossing with both sides long. At each axis, normalize its inward slope to one. By compactness the trajectory on fixed \(s\)-distances from that axis tends along a subsequence to a regular half-line with \(r\to-2\gamma\) in inward orientation and \(F\to F_0,\ U\to U_0\). Indeed translates to infinity on this half-line are limits of deep translates of the original trajectories lying before the distant central crossing, hence have \(r\le0\) in inward orientation and must be the negative constant case of (2). By the mode argument following (3) the half-line is affine. It has a double zero of \(Q\) at its far end since \(q\) decreases exponentially and \(Q_x=r q\to0\). Thus the inward volume formulas are uniquely
\[
 Q=x(1-\gamma^2 x)^2,\qquad G=(1-2\gamma^2)/3+\gamma^4 x,
 \qquad 0\le x<\gamma^{-2}. \tag{6}
\]
Indeed \(Q\) is cubic with initial slope one and \(Q_{xx}\to2\gamma^2\) at the double zero. These formulas give the required \(K\) by the limit \(G=m\) and the log equations.

Affine resonances cannot occur in this two-sided case for large orders along the sequence. For the two inward orientations (6) both have strictly positive initial \(G_x\), impossible for an affine \(G\) on the entire interval.

## 2. Outward passage from the central crossing

Orient each half outwards from the crossing and denote its \(s\)-distance from the crossing by \(t\). At \(t=0\) take \(q=1\), fixing the common volume scale. The reference central solution is
\[
 r_c(t)=2\gamma\tanh(\gamma t),\qquad p=\Gamma=0.
\]
In the outward orientation the limiting affine end (6) approaches \(r=2\gamma\) as its time tends to \(-\infty\). Choose a section \(p=-p_0\) on this affine trajectory close to that limit, with \(p_0>0\) fixed small. It is transverse. To check this directly, use the outward volume coordinate \(x\) starting at the double zero. The affine formulas have
\[
 G=m+c x,\qquad Q=x^2(\gamma^2+c x),\qquad c<0.
\]
At \(c x=0\) the derivative of \(U=3\log G+\log(2-2G+(Q F_x)_x)\) with respect to \(c x\) is \((2-m)/(m(1-m))>0\). Thus \(p<0\) and \(p_t/p\to\gamma\). Write \(r_e(\sigma),p_e(\sigma)\), \(-\infty<\sigma\le0\), for this affine trajectory ending at the section. We have \(r_e-2\gamma,\ p_e=O(p_0 e^{\gamma\sigma})\) and
\[
 \lim_{\sigma\to-\infty}e^{-\gamma\sigma}p_e(\sigma)<0 . \tag{7}
\]
For instance \(x_t=x\sqrt{\gamma^2+c x}\) gives these estimates.

### The end surface

In the section \(p=-p_0\), data which continue to the nearby regular outer axis form a smooth analytic surface in \((r,\Gamma)\). It contains a segment of \(\Gamma=0\) and is transverse to the \(\Gamma\)-plane at its central affine point. Here and below the surface means the continuation of the specified axis germs over this finite end piece.

Indeed the regular germs, in the normalization of [MATCHING.md](MATCHING.md#2-initial-data-without-a-coordinate-scale), give embedded analytic coordinates by the two axis values \(G,P\) on a transverse finite section of large inward \(r\). Reverse and flow to \(p=-p_0\) along the finite reference segment. Between transverse sections this induces a local analytic diffeomorphism on the energy shell. The shell is smooth there, for example by transferring the local shell at the final section by the flow, since (1) preserves zero energy in its full log system. The affine axis locus is a regular analytic curve, and the function \(W_{\rm in}\) at the axis, computed with unit inward slope, cuts it transversely since its derivative in the axis value of \(P\) is nonzero by [the axis formula](COMPACTNESS.md#4-fixed-k-slices). The affine curve maps to the \(r\)-line in the section, with nonzero derivative by immersion. The surface can consequently be parametrized by
\[
 (r,\lambda_0)\longmapsto (r,\Gamma_e(r,\lambda_0)),\qquad
 \Gamma_e(r,0)=0,\quad \partial_{\lambda_0}\Gamma_e(r,0)\ne0,
\]
where \(\lambda_0\) is the value of \(G_{xx}\) at the outer axis with inward slope one, a nonzero multiple of \(W_{\rm in}\) there. The positive inward slope at the outer axis equals \(q\) at the section times a positive smooth function of these data, by the scale transformation. Every sequence in the two-sided case of Section 1 uses this surface on each side eventually by convergence to (6).

Use the clockwise angle of \((g_2,w_3)\), namely \(\arg(g_2-i w_3)\), with a continuous lift along any nonzero trajectory. A zero of \(W\) is a crossing of a multiple of \(\pi\) in the positive direction, since the angular derivative there is \(10G>0\) by (4). The limiting angle at the regular outer axis is \(k\pi\) for an integer \(k\), approached from below, with \(\operatorname{sgn}\lambda_0=(-1)^k\). Indeed \(w_3/g_2=q W G/G_{xx}>0\) near the axis and tends to zero, by the outward identity \(3Q_xW+10G_{xx}=0\) at that axis.

Locally at the section the end condition can therefore be written in polar coordinates \((|\Gamma|,\vartheta)\) as
\[
 \vartheta=\vartheta_e+k\pi+
     O\big(|r-r_e(0)|+|\Gamma|\big), \tag{8}
\]
using equality of lifted angles. For each parity of \(k\) the error is a fixed smooth function of \(r,|\Gamma|\) vanishing at \(r_e(0),0\). To fix the lift, transport the end curve back from the axis with final angle \(0\) on the side \(\lambda_0>0\), and \(\pi\) on the other side. After dividing the transported vector by \(\lambda_0\), it has a nonzero common limit along the finite segment by the linear equation (4) and the nonzero transverse derivative. The axis germ fixes the lift near the axis since the ratio \(w_3/g_2\) there is small and positive, uniformly after removing \(\lambda_0\). Inverting the nonzero radial derivative on each side gives (8). This convention makes the integer in (8) exactly the final angle divided by \(\pi\).

### The central boundary problem

Fix \(T\) large and prescribe
\[
 r(0)=0,\quad \Gamma(0)=\delta e_\theta,\quad
 e_\theta=(\cos\theta,-\sin\theta),\quad p(T)=-p_0 .
\]
Here \(\delta>0\) is small, and the passage itself makes sense also at \(\delta=0\). In the neighborhood of (2) this problem has a unique small solution on \([0,T]\), with
\[
 \begin{aligned}
 |\Gamma(t)|&\lesssim\delta e^{-\gamma t/2},\\
 |p(t)|&\lesssim p_0 e^{-\gamma(T-t)}+\delta^2 e^{-\gamma t},\\
 |r(t)-r_c(t)|&\lesssim p_0 e^{-\gamma(T-t)}+\delta e^{-\gamma t/2}.
 \end{aligned} \tag{9}
\]
We give the proof including parameter control, which will be used for uniqueness.

Write \(u=r-r_c\) and \(M_c(t)=M(r_c(t),0,0)\) in the regular coordinates of (4). The three equations have linear parts \(u'=-r_c u,\ p'=r_c p/2,\ \Gamma'=M_c\Gamma\), and corresponding remainder bounds
\[
 O(u^2+|p|+|\Gamma|),\qquad
 O(|u p|+p^2+|\Gamma|^2),\qquad
 O((|u|+|p|+|\Gamma|)|\Gamma|).
\]
For \(u\) this uses \(G=m\) on the entire reference segment. The scalar kernels forward for \(u\) and backward for \(p\) are the ratios of \(\cosh^{-2}(\gamma t)\) and \(\cosh(\gamma t)\), respectively. They are bounded by \(C e^{-2\gamma(t-s)}\) for \(s\le t\) and \(C e^{-\gamma(s-t)}\) for \(s\ge t\). The forward propagator for \(M_c\) is bounded by \(C e^{-\gamma(t-s)/2}\). Indeed \(M_c-M_+=O(e^{-2\gamma t})\), so conjugating by \(e^{M_+t}\) gives an integrable perturbation with a bounded fundamental matrix and inverse.

Variation of constants is a contraction on a sufficiently small sup ball with norm \(\|u\|_\infty+D(\|p\|_\infty+\|\Gamma\|_\infty)\). First take \(D\) large to control the two linear terms in the first remainder, then the ball small and \(p_0,\delta\) sufficiently small. The same proof works with weighted sup norms dividing \(u,p,\Gamma\) respectively by
\[
 e^{-\gamma(T-t)}+e^{-\gamma t/2},\qquad
 e^{-\gamma(T-t)}+e^{-\gamma t},\qquad
 e^{-\gamma t/2}.
\]
For the forward \(u\) kernel the convolution with each weight is bounded by a constant times the first weight. For the \(p\) kernel the backward exponential times the second weight at the integration point is bounded by the second weight at \(t\), and each additional factor has bounded integral. The square of the third weight also gives the required bound by direct integration. The \(\Gamma\) kernel preserves the third weight with one additional integrable factor in the remainder. These bounds apply also to differences by bilinearity of the quadratic estimates or the analytic mean value formula.

In particular the three small functions have small \(L^1\) norms uniformly in \(T\). The linear equation for \(\Gamma\) now gives its first bound in (9) by Gronwall. In the \(p\) equation the terms containing \(p\) in the remainder are bounded by a small integrable function times \(|p|\). Backward integration, or absorption using the same ratios of weights, gives the second bound in (9). Forward integration gives the third. The uniqueness in the unweighted sup ball shows that every actual two-sided sequence uses these solutions for large indices. In fact by (2) it converges on compact central intervals to \(r_c,0,0\). On compact end intervals it converges to the reversed (6), cutting the chosen section transversely, and away from both ends of this passage all translates tend to the positive constant state in (2). Otherwise a translated limit would cross zero again or have negative \(r\) on the outward half. Taking \(p_0\) sufficiently small puts the whole passage in the indicated sup ball.

For later use these estimates hold uniformly on fixed small complex neighborhoods of the parameters. More precisely at a real length \(T_0\) put \(T=T_0+u_0\) with \(|u_0|\) small, change time to \(t=(1+u_0/T_0)t_0\), \(0\le t_0\le T_0\), and allow complex \(\delta\) and a small imaginary part of \(\theta\). Use \(T_0,t_0\) in the real weights and \(|\delta|\) in (9). The reference \(\tanh(\gamma t)\) is holomorphic there with real part of time changed by a bounded amount. The scalar kernel bounds persist and the matrix estimate follows from the same integrable perturbation along the slightly tilted segment, since the imaginary time difference is bounded. The small analytic state neighborhoods and the contraction constants can be chosen uniformly. Iteration gives holomorphic dependence on these parameters.

## 3. The three asymptotic matching quantities

As \(T\to\infty,\ \delta\to0\), with no condition on their relative rates, we have
\[
 \begin{aligned}
 p(0)&=-A_0 e^{-\gamma T}+\delta^2 I(\theta)
                +o(e^{-\gamma T}+\delta^2),\\
 q(T)&=B_0 e^{\gamma T}(1+o(1)),\qquad r(T)=r_e(0)+o(1),\\
 e^{\gamma T/2}\Gamma(T)/\delta
      &=D_e R_{\omega T} D_c e_\theta+o(1).
 \end{aligned} \tag{10}
\]
The constants \(A_0,B_0\) are positive, the matrices \(D_c,D_e\) are real with positive determinants, and \(I\) is smooth, positive and \(\pi\)-periodic. They vary continuously in \(K\) near the designated interior value.

### The two finite ends and the rotating transfer

On each fixed central interval the limiting state is \(r_c,0,0\) by (9), and \(\Gamma/\delta\to\Phi_c(t)e_\theta\) where \(\Phi_c\) is the fundamental matrix of \(M_c\) with initial value the identity. On intervals translated by \(T\) to the section the limit is \(r_e,p_e,0\). Indeed every subsequential limit there has \(\Gamma=0,\ p(0)=-p_0\) in translated time and tends to \(2\gamma,0,0\) at negative infinity by (9). Thus it is affine with a double zero at that end. The local formulas before (7) give exactly one such trajectory by monotonicity at the section. These arguments also give the stated convergence along \(K\)'s tending to the chosen interior value.

The bound on \(u=r-r_c\) in (9) gives
\[
 \int_0^T u(t)\,dt\ \longrightarrow\
 J_e=\int_{-\infty}^0 (r_e(\sigma)-2\gamma)\,d\sigma .
\]
Thus \(B_0=\exp(J_e/2)/2\) by \(q=\cosh(\gamma t)\exp(\int_0^t u/2)\).

Write \(\Phi_e(\sigma,\rho)\) for the propagator of (4) along the affine end solution. Define
\[
 \begin{aligned}
 D_c&=\lim_{H\to\infty} R_{-\omega H} S^{-1} e^{\gamma H/2}\Phi_c(H),\\
 D_e&=\lim_{H\to\infty} e^{\gamma H/2}\Phi_e(0,-H)S R_{-\omega H}.
 \end{aligned}
\]
Both limits exist with positive determinants by integrability of the matrix differences from \(M_+\) on the two respective half-lines, after removal of the rotation and the scalar exponential. For example the first limit is obtained from the linear equation in the rotating coordinates \(R_{-\omega t}S^{-1} e^{\gamma t/2}\Gamma\). The last limit follows by the same calculation on negative time, using the inverse propagator. On the remaining middle \([H,T-H]\), (9) gives
\[
 \int_H^{T-H}\|M-M_+\|\,dt\lesssim e^{-\gamma H/2}
\]
uniformly for small \(\delta\). Its transfer after multiplication by \(e^{\gamma(T-2H)/2}\) therefore differs from \(S R_{\omega(T-2H)} S^{-1}\) by \(O(e^{-\gamma H/2})\). First take \(T\to\infty,\delta\to0\) at fixed \(H\) using convergence on the two finite ends, then \(H\to\infty\). This proves the last row of (10).

### The scalar matching amplitude

Exactly,
\[
 p(0)=-p_0/q(T)+\int_0^T Z(t)/q(t)\,dt .
\]
Let \(V_c(t,\theta)\) be the linearization of \(v\) at the central reference trajectory in the direction \(\Delta p=0,\ \Delta\Gamma=\Phi_c(t)e_\theta\). No \(r\) derivative is needed since \(v\) vanishes for \(p=\Gamma=0\) at every reference \(r\). Put
\[
 I(\theta)=3\int_0^\infty \frac{V_c(t,\theta)^2}{\cosh(\gamma t)}\,dt .
\]
This is the value of a positive definite quadratic form on \(e_\theta\). Integrability follows from the propagator bound. If the integral vanished then the linearized \(v\) would vanish identically. At \(\Delta p=0\) the energy gives \(\Delta U=0\), and (1) forces \(\Delta F=0\) since \(\Omega^2>0\). This contradicts the nonzero initial vector \(\Delta\Gamma\).

On \([0,H]\) at fixed \(H\), (9) gives \(p=O_H(e^{-\gamma T}+\delta^2)\) and \(v=\delta V_c+o_H(\delta)+O_H(e^{-\gamma T}+\delta^2)\), uniformly in \(\theta\) modulo \(2\pi\). After substitution the integral there equals \(\delta^2\) times the truncated \(I\), up to \(o_H(e^{-\gamma T}+\delta^2)\). On \([T-H,T]\) use the end limit just proved, noting that
\[
 e^{\gamma T}/q(T+\sigma)
 \ \longrightarrow\
 2 e^{-\gamma\sigma}\exp\left(-\tfrac12\int_{-\infty}^\sigma(r_e-2\gamma)\right).
\]
On the middle \(Z/q\) is bounded by \(C(e^{-2\gamma T+\gamma t}+\delta^2 e^{-2\gamma t})\) from (9). Hence the integral omitted from the two finite pieces is bounded by \(C(e^{-\gamma T}+\delta^2)e^{-\gamma H}\). Together with the end value \(-p_0/q(T)\) this proves the first row of (10), with
\[
 -A_0=2\lim_{\sigma\to-\infty} e^{-\gamma\sigma}p_e(\sigma)<0 .
\]
Indeed integrate \((p_e/q_e)'=-Z_e/q_e\) using
\(q_e(\sigma)=e^{\gamma\sigma}\exp(\frac12\int_{-\infty}^{\sigma}(r_e-2\gamma))\).
This accounts for the entire end contribution and gives the sign by (7).

### Derivative control

The asymptotics (10) hold in \(C^1\) on bounded real sets of the following local parameters. Take \(T=T_0+u_0,\ \theta\) in any fixed bounded interval, \(\delta=\epsilon z\) with bounded \(z\) and \(\epsilon\to0\). For the first row divide the error by \(e^{-\gamma T_0}+\epsilon^2\), for \(q(T)\) divide by \(e^{\gamma T}\), and retain the last row as written, extending it at zero amplitude by (4). To verify the assertion, all the resulting errors are bounded on fixed complex neighborhoods by (9) and its complex version. For the matrix row this follows directly by solving the homogeneous equation (4) for \(\Gamma/\delta\). The other errors are bounded by the estimates for \(p,q,r\) just proved or by integrating their absolute value bounds with the complex kernels. They tend uniformly to zero on bounded real sets by the preceding convergence arguments. Uniform second derivative bounds by Cauchy estimates and a real difference quotient on slightly larger real sets now show that all first derivatives tend to zero as well. One may use signed \(z\) for these estimates, since its sign can be put into \(\theta\). The conclusion holds also along varying \(K\) as specified, with derivatives taken only in \(u_0,\theta,z\).

## 4. Phase and scale at the outer axis

For an outward wing of length \(T\) to the section, let \(k\) be the integer in (8). The condition of reaching that regular outer axis is equivalent, for \(T\) large and \(\delta>0\) small, to
\[
 \omega T+\psi(\theta)+o(1)=k\pi . \tag{11}
\]
Here and below such equations denote exact equalities with the indicated error functions, which tend to zero also with the first derivatives described after (10). The smooth function \(\psi\) has
\[
 \psi(\theta+\pi)=\psi(\theta)+\pi,\qquad
 \psi'(\theta)=\frac{\det D_c}{|D_c e_\theta|^2}>0. \tag{12}
\]
The slope at the outer axis satisfies
\[
 \log k_{\rm axis}=\gamma T+c_e+o(1) \tag{13}
\]
with the same end constant \(c_e\) for either wing and either sign.

We give the lift details of (11). Apply the orientation-preserving linear change \(D_e^{-1}\) to vectors at the section. Its action on angles has a smooth increasing lift \(A_e\) with \(A_e(\vartheta+\pi)=A_e(\vartheta)+\pi\). Thus (8) becomes a target angle \(A_e(\vartheta_e)+k\pi+o(1)\), since \(r(T)\to r_e(0)\) and \(|\Gamma(T)|\to0\). The errors are smooth functions with the asserted derivative control, by (10). Write \(\vartheta(T)\) for the angle at the section transported continuously from the central value \(\theta\). By the transfer in (10),
\[
 A_e(\vartheta(T))=
 \omega T+\arg_{\rm cw}(D_c e_\theta)+2\pi m_0+o(1)
\]
for a single integer \(m_0\), using a continuous clockwise angle lift on the right. Indeed the equality holds modulo \(2\pi\) with a unique small angle error, since \(|D_c e_\theta|\) is bounded away from zero. The integer difference after this small correction is continuous on the connected range of sufficiently large \(T\), sufficiently small positive \(\delta\) and all real \(\theta\), so is constant. All lifts can be chosen continuously on a small interval of \(K\)'s. The angle error has the same \(C^1\) control by the matrix estimate. Subtracting the target gives (11)–(12). The only parity dependence of the target error comes from the two smooth branches in (8).

For (13) use the scale factor from the end surface and (10). In solving equations with parameters not yet matched, extend (13) smoothly by evaluating that scale factor on the specified end branch at the current \(r(T),|\Gamma(T)|\). This is possible because \((r,|\Gamma|)\) are coordinates on either side of the end surface near its affine point, extending up to that point. The limiting positive scale factor is independent of the branch. Thus \(c_e\) exists with the stated derivative control.

## 5. The two-sided matching equations

Use \(t\) outward separately on the two halves, and the subscripts \(L,R\) for quantities in those orientations. At their common crossing we take \(q=1,\ r=0\). For the right half use \(\Gamma(0)=\delta e_\theta\) and for the left \(\Gamma(0)=\delta e_{-\theta}\), since reversal negates \(w_3\) and preserves \(g_2\). The remaining scalar matching condition is exactly
\[
 p_L(0)+p_R(0)=0 . \tag{14}
\]
Indeed the coordinates \((r,p,\Gamma)\) are nonsingular there, and reversal negates \(p\). Thus (14), the two end equations (11), and the difference of (13) equal to the prescribed \(\mathfrak r\) are necessary and sufficient locally. A matched trajectory gives a regular profile by (1) and the outer germs, with an affine normalization of its volume interval. Its mode is nonzero by \(\delta>0\).

The final lifted integers satisfy
\[
 n=k_L^{\rm ang}+k_R^{\rm ang}-1,\qquad
 \operatorname{sgn} W(-1)=(-1)^{k_L^{\rm ang}+1}. \tag{15}
\]
We use the superscript \({\rm ang}\) on these integers to distinguish them from the slopes. Indeed the starting angles are opposite, the ending angles are approached from below, and each multiple of \(\pi\) is crossed positively. If \(\theta\notin\pi\mathbb Z\), the right half has \(k_R^{\rm ang}-\lfloor\theta/\pi\rfloor-1\) interior zeros, and the left count uses \(-\theta\). If \(\theta\in\pi\mathbb Z\), include the single central zero once. Both cases give the same formula. The sign follows from \(\operatorname{sgn}\lambda_0=(-1)^{k_L^{\rm ang}}\) and \(3Q_x W+10G_{xx}=0\) at the left endpoint with inward coordinate.

By (11)–(13), using \(\psi(\theta)=\theta+O(1)\),
\[
 n=\frac{\omega}{\pi}(T_L+T_R)+O(1),\qquad
 \mathfrak r=\gamma(T_R-T_L)+o(1). \tag{16}
\]
In particular, if both \(T_L,T_R\) diverge then \(\pi\gamma n/\omega-|\mathfrak r|\to+\infty\). Together with (5) this already excludes any sequence with \(|\mathfrak r|-\pi\gamma n/\omega\to+\infty\).

### Existence and uniqueness away from the extremes

Take any prescribed sequence \(n\to\infty,\ K\) converging to an interior value, and \(\mathfrak r\) with
\[
 \pi\gamma n/\omega-|\mathfrak r|\longrightarrow+\infty .
\]
Fix the required sign of \(W(-1)\). Every possible solution sequence must have two long wings after passage to a subsequence, since the other case (5) is impossible. Define the reference times
\[
 T_R^0=\frac{\pi(n+1)}{2\omega}+\frac{\mathfrak r}{2\gamma},\qquad
 T_L^0=\frac{\pi(n+1)}{2\omega}-\frac{\mathfrak r}{2\gamma}.
\]
Both tend to infinity. Choose \(k_L^{\rm ang}\) with the required parity in (15) and within one of \(\omega T_L^0/\pi\), taking the smaller in a tie. Set \(k_R^{\rm ang}=n+1-k_L^{\rm ang}\). Every solution of this sign can be represented using exactly this pair of lifts, since changing \(\theta\) by \(2\pi\) subtracts two from the left integer and adds two to the right. Thus the two constants
\[
 c_i=\pi k_i^{\rm ang}-\omega T_i^0,\quad i=L,R
\]
are bounded and opposite. Put
\[
 \epsilon=e^{-\gamma\min(T_L^0,T_R^0)/2},\qquad
 a_i=e^{-\gamma T_i^0}/\epsilon^2,\qquad
 T_i=T_i^0+u_i,\qquad \delta=\epsilon z .
\]
Both \(a_i\) lie in \([0,1]\), with one equal to one. Pass to a subsequence on which all bounded coefficients \(a_i,c_i,K\) converge and the two parities are fixed.

For any actual solutions the \(u_i\) are bounded by (16), and then \(\theta\) is bounded by (11) since \(\psi(\theta)-\theta\) is bounded. Equations (10) and (14) show that \(z\) is bounded above and away from zero. Indeed \(I(\theta)+I(-\theta)\) is bounded above and below by positive constants, and the errors in the sum of the two equations are \(o(\epsilon^2+\delta^2)\). The two negative terms have sum comparable in magnitude to \(\epsilon^2\).

On bounded sets of \(\theta,u_L,u_R,z\) with \(z\) bounded away from zero the exact matching equations, dividing (14) by \(\epsilon^2\), converge in \(C^1\) to the system below with the limiting coefficients.
\[
 \begin{aligned}
 \omega u_R+\psi(\theta)&=c_R,\\
 \omega u_L+\psi(-\theta)&=c_L,\\
 \gamma(u_R-u_L)&=0,\\
 z^2[I(\theta)+I(-\theta)]&=
 A_0(a_R e^{-\gamma u_R}+a_L e^{-\gamma u_L}).
 \end{aligned} \tag{17}
\]
The derivative control after (10) applies to each half separately even when one \(a_i\to0\), since \(e^{-\gamma T_i^0}+\epsilon^2\le2\epsilon^2\). This is the reason no comparability assumption on the two slopes is needed in the interior range.

The positive-\(z\) solution of (17) is unique and nonsingular. Subtract the first two equations and use the third. Then \(\psi(\theta)-\psi(-\theta)\) has strictly positive derivative and covers the real line by (12). This determines \(\theta\), the common \(u_i\) follows, and the last equation determines \(z>0\) with nonzero derivative. The inverse function argument gives exactly one nearby solution of the perturbed system for large indices. Explicitly, subtract the residual multiplied by the inverse limiting Jacobian at its root. On a sufficiently small fixed ball this contracts into itself by \(C^1\) convergence. Reversing the steps of the construction yields an actual profile of order \(n\) with the prescribed sign and slope ratio. Every potential second solution would have, on a further subsequence, bounded parameters converging to a solution of (17), so would coincide with this one by the local uniqueness. The center used for the constructed solution is unambiguous, since in the long portion of these passages all crossings of zero by \(r\) are upwards by (1) and smallness in (9). The end sections are taken on the indicated transverse continuation of (6).

The nonsingular Jacobian also proves that \(\mathfrak r\) is a regular coordinate. For fixed \(K,n\), use fixed reference times and scale for a neighborhood of a given root, now allowing the slope ratio to vary on the right side of the exact scale equation. All local formulas are analytic at positive amplitude, and the crossing and section choices are transverse. Hence the profiles on this side form a regular arc with inverse coordinate \(\mathfrak r\).

If the uniform constants of the theorem did not exist, we could choose orders tending to infinity and a sequence with margin tending to infinity in one of the two stated regions where a conclusion fails. After taking \(K\) convergent this contradicts either (5) and (16) or the construction and uniqueness from (17). Finally reflection reverses \(\mathfrak r\) and multiplies the left sign by \((-1)^{n+1}\). Thus for odd \(n\) each equal-slope profile is even by uniqueness on its sign side, and every even profile has equal slopes. For even \(n\) the signs are interchanged. This proves all parts of the theorem.

### Consequences for the connected components

At all sufficiently large orders on the indicated compact \(K\)-interval the non-affine profiles in the interior range lie on the two components meeting the affine resonances in their closure. In fact the ratio at either affine resonance is in the extreme range, by the theorem and the absence of affine solutions in the two-sided case. The two ratios are opposite. On either sign side the [path joining these resonances](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant) passes through every intermediate ratio. Uniqueness therefore puts every point of the corresponding interior arc on that component.

Any additional component lies entirely in one of the two bounded-width extreme ranges. Such a component has a distinct reflected partner since reflection exchanges these ranges. In particular there are no additional reflection-invariant components at these large orders. These conclusions do not bound the number of paired components in the extreme ranges.
