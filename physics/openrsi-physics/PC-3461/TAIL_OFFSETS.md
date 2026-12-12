# The extreme slope ratios at fixed angular constant

Fix \(0<K<K_*=32/729\). As in [the fixed-level theorem](TAIL_STABILIZATION.md), keep the axes ordered, include affine resonances of the specified order \(n\), and put
\[
 r=\log(k_R/k_L),\qquad d(K)=\pi\gamma/\omega,\qquad
 a_n=(n+1)d(K),\qquad w=r-a_n .
\]
Here \(m\in(1/3,1/2)\) solves \(K=K_{\rm hom}(m)\),
\(\gamma=\sqrt{3m-1}\), and \(\omega=\sqrt{25-35m}/2\). We treat \(r\ge0\). For a negative ratio reflect the profiles and multiply the sign of \(W(-1)=G'''(-1)/G(-1)\) by \((-1)^{n+1}\).

**Theorem.** For each fixed \(K\) the following hold.

1. There is a finite set \(E_K\subset\mathbb R\) and \(C,c>0\) such that for all sufficiently large \(n\), every critical value of \(w\) on the order circles in \(r\ge0\) and the offset of the positive affine resonance satisfy
   \[
                   \operatorname{dist}(w,E_K)\le C e^{-cn} . \tag{1}
   \]
   The exact numbers of positive and negative profiles at prescribed \(r\ge0\) are constant on each interval of \(\mathbb R\setminus E_K\) outside these shrinking neighborhoods, independently of \(n\) for large \(n\). Section 2 gives the counts as a finite test of the analytic half-line data \(\Phi,R\). In particular every fixed offset outside \(E_K\) gives eventual regularity and exact counts.
2. With \(r_{\max,n}\) the largest ratio on the **entire** fiber and \(r_{a,n}>0\) its positive affine ratio, there are constants \(w_*(K),w_a(K)\) with
   \[
   \begin{aligned}
    r_{\max,n}-a_n&=w_*(K)+O(e^{-cn}),\\
    r_{a,n}-a_n&=w_a(K)+O(e^{-cn}),\qquad
                   \boxed{w_*(K)>w_a(K).} \tag{2}
   \end{aligned}
   \]
   The first offset is the maximum of \(R\) on the accessible limiting zero set in Section 2. The affine offset is \(R\) at the constant upper shot.
3. There is \(\delta>0\) such that for every \(r_{a,n}<r<r_{a,n}+\delta\) there are at least two **negative-sign** profiles on the component containing both resonances. This lower bound and \(\delta\) hold uniformly over any compact band in \(0<K<K_*\) for large orders. Thus the asymmetric region beyond the affine value persists at every fixed \(K\).

The input for the last assertion is the [exact first variation](AFFINE_SIGN.md). The count for offsets well below \(E_K\) is one of each sign, as in [the interior ratio theorem](FIXED_K_TAIL.md). For offsets sufficiently large there are none. The theorem does not assume that the additional circles counted by \(m_\pm(K)\) vanish, and it does not decide the counts inside the exceptional neighborhoods. In particular a critical offset may equal an exceptional value.

## 1. Analytic tests with exponential errors

Use the [uniform tests on a positive extreme](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme) with \(K\) interior to a compact band. Let \(H\) be sufficiently large that \(0\le r\le a_n-H+2\) is covered by the regular two-sign uniqueness result for large \(n\). In \(r\ge a_n-H\) one has the exact representation
\[
        \Phi(A)+e^{-a_n}c_n(A)=0,\qquad w=R_n(A) , \tag{3}
\]
in the initial log data \(A=(\log G,\log P)\) at the left axis of unit inward slope. We suppress \(K\) in the notation. Recall that \(c_n\to c_\infty>0,\ R_n\to R\) with first derivatives on the closures of finitely many open boxes \(\mathcal O\). Here we write \(\mathcal O\) for their union. The exact tests apply on a slightly larger neighborhood. All limiting functions are analytic there and the coefficients are uniformly bounded in \(C^1\). The inverse reconstruction in (3) gives smooth local parameters on regular curves and the inverse reads off \(A\).

We need
\[
                \|R_n-R\|_{C^1}\le C e^{-c n}. \tag{4}
\]
We give the details upgrading the convergence in [the transfer proof](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n). Use time \(s\) on the long passage with length \(T\), and denote the state by \(X=(r_{\rm flow},p,\Gamma)\) as in that proof, where \(r_{\rm flow}=Q_x/\sqrt Q\) differs from the log slope ratio. Fix the small initial \(r_{\rm flow},\Gamma\) data near the upper equilibrium \(E_+\) and terminal \(p=-p_0\). Compare the finite solution to the stable positive half-line \(X_i\) with those initial data and to the outgoing negative half-line \(X_e\) with terminal \(p=-p_0,\ \Gamma=0\), translated to end at time \(T\).

Uniformly for \(0\le s\le T\), one has
\[
  |X(s)-X_i(s)|\lesssim e^{-\delta_0(T-s)},\qquad
  |X(s)-X_e(s-T)|\lesssim e^{-\delta_0 s}
\]
for any sufficiently small fixed \(\delta_0>0\). Indeed both reference restrictions solve the same mixed integral equations with the differing terminal or initial data, respectively. The linear kernels have exponential bounds with rates \(2\gamma,\gamma/2\) forwards and \(\gamma\) backwards. In either difference equation multiply the sup norm by the reciprocal of the asserted weight, inside the supremum. The kernels then still have exponential bounds with rates reduced by at most \(\delta_0<\gamma/2\). The same unweighted contraction proof applies in these norms by first taking a sufficiently large fixed factor on the \(p,\Gamma\) differences and then choosing all state neighborhoods sufficiently small. The sole non-small off-diagonal linear terms are those in the \(r_{\rm flow}\) equation. The change in boundary data is uniformly bounded and decays by its linear kernel in the indicated direction. This proves both estimates.

On each half of the interval the integral of the difference from its respective reference is therefore \(O(e^{-\delta_0 T/2})\). The references have exponentially small tails towards \(E_+\). The same estimates apply to the coefficient differences in the rotating mode equation after removal of the exponential decay and free rotation. Indeed conjugating a coefficient by the constant propagator costs a bounded factor because its scalar exponential cancels. At the outgoing end use time measured from that end, adding the fixed conjugation by rotation through \(\omega T\) when comparing frames. The normalized propagators and inverses are bounded by the integrable perturbation estimate there. Variation of constants therefore gives an exponentially small error in the product of the two limiting transfers and the free rotation, uniformly including at the divided affine mode.

The resulting lifted angle error in the [terminal phase equation](TAIL_STABILIZATION.md#length-and-slope) is exponentially small as well, since the scaled vectors stay bounded away from zero and the terminal signed radius is \(O(e^{-\gamma T/2})\). The lift is the one fixed in that proof, so its already vanishing error has no extra integer term. Solving for \(T\) gives an exponentially small error in \(T-(n+1)\pi/\omega+\psi/\omega\). The integrals for the slope correction have the same bound by the two half-interval comparisons. This proves (4) for values on a slightly larger neighborhood since \(T\asymp n\). Uniform second derivatives of the bounded corrections follow from the holomorphic bounds in the band proof. Differences on real segments of length \(e^{-cn/2}\) now give (4) for derivatives, with a possibly smaller exponent. These estimates can be taken uniform on a compact band by the same bounded-rate argument.

## 2. The finite offset test

Put \(w_0=-H+1/2\). Use the compact set
\[
 \mathcal Z=\{A\in\overline{\mathcal O}:
   \Phi(A)=0,\ A\in\overline{\{\Phi<0\}},\ R(A)\ge w_0\} . \tag{5}
\]
The closure of the negative set is taken in the larger domain at this **fixed** \(K\). Every point of \(\mathcal Z\) is interior to \(\mathcal O\). Indeed by [the compactness observation](TAIL_BANDS.md#2-a-fixed-analytic-cut), it belongs to the compact set of possible limits covered by \(\mathcal O\). Explicitly the first expression in (3) is positive at the point and negative at each fixed sufficiently close negative point for all sufficiently large \(n\). Taking the segment between them gives nearby exact zeros still satisfying \(w>-H\), by the strict margin and (4). This argument also shows that each point of \(\mathcal Z\) can be approximated by exact zeros at **all** sufficiently large orders, in any fixed neighborhood.

The only point of \(\mathcal Z\) with \(G_{xx}(0)=0\) in unit left-slope gauge is the constant shot \(A_a\) of the upper equilibrium. In fact any such shot is affine, bounded on the entire half-line, and tends to that equilibrium. Conversely the positive affine resonances have limits there by the same argument and are outside the regular interior range up to \(a_n-H+2\). The [transverse affine intersection](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber) gives independent gradients of \(\Phi\) and \(G_{xx}(0)\) there. Thus \(A_a\in\mathcal Z\), with \(R(A_a)\ge-H+2\).

Here is a description of the finite exceptional set. Use the limiting functions and their derivatives, with
\[
    J(A)=\frac{|\det(\nabla\Phi,\nabla R)|}{|\nabla\Phi|}
                   \quad\text{when }\nabla\Phi\ne0 .
\]
Let \(X\) be the closure in \(\overline{\mathcal O}\times[0,1]\) of
\[
 \left\{(A,\delta): A\in\overline{\mathcal O},\ 0<-\Phi(A)\le\delta\le1,\
             \nabla\Phi\ne0,\ J(A)\le\delta\right\}.
\]
Include in \(E_K\) the values \(R(A)\) with \((A,0)\in X\), as well as \(w_0\) and \(w_a=R(A_a)\). Also include \(R\) at the finitely many points needed to make the support of \(\Phi=0\) on \(\mathcal Z\) a union of regular analytic arcs, as detailed next.

All these sets in boxes are globally subanalytic, since the data extend analytically to neighborhoods of those boxes. We use the finite-component and compact Łojasiewicz properties recalled in [the band argument](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band). For finiteness, use [the local planar factorization](TAIL_STABILIZATION.md#4-regularity-and-stabilization) around each limiting zero approached by negative values. A finite cover gives, except possibly at its finitely many centers, a representation
\[
           \Phi=u g^j,\qquad u\ne0,\quad \nabla g\ne0,\quad j\ge1 \tag{6}
\]
on local neighborhoods along the zero set. Here \(u,g\) are analytic, and identically zero germs are excluded by accessibility from negative values. Include \(R\) at the exceptional centers in \(E_K\), using the same argument for the compact zero set approached at \((A,0)\in X\). At a regular point of the support, the direction of \(\nabla\Phi\) off the support tends up to sign to that of \(\nabla g\), by (6). Thus every value from \(X\) at zero except possibly those centers is a critical value of \(R\) on a smooth support arc. These values form at most a countable set by a countable cover by arc charts and one-variable analyticity. Their union with the possible central values, restricted to the image of the compact zero slice of \(X\), is finite since this image is definable and countable. This proves finiteness of \(E_K\).

For any fixed \(w>w_0\) outside \(E_K\), find all points
\[
                         A\in\mathcal Z,\qquad R(A)=w . \tag{7}
\]
There are finitely many. Indeed (6) holds there, and \(dR,dg\) are independent, since dependence would imply \((A,0)\in X\) by approaching on a negative side. Thus the points are isolated and form a compact set. Count **one** profile for each side of \(g=0\) on which \(u g^j<0\), with sign \(-\operatorname{sgn} G_{xx}(0)\) evaluated at the limiting shot. The sign is nonzero because \(w\ne w_a\). This is the entire eventual count.

To check this, solve \(R_n=w\) near a point in (7) using coordinates \(R,g\). By (4) the solution is a graph in \(g\), tending in \(C^1\) to \(R=w\). In those coordinates all roots of (3) have \(|g|\asymp e^{-a_n/j}\) by positivity of \(c_\infty\). Substitute \(g=e^{-a_n/j}v\) and divide by \(e^{-a_n}\). The equation tends in \(C^1\) on the bounded rescaled interval to
\[
                  u(A)v^j+c_\infty(A)=0 .
\]
Its real roots are simple and give exactly the indicated negative sides, including two if \(j\) is even and \(u<0\). Thus these roots persist uniquely and are regular for the prescribed ratio. Any further roots would have a subsequence limiting to (7), by compactness and (4), which is impossible. The signs follow from \(3Q_xW+10G_{xx}=0\) at the left axis. For \(w<w_0\), with \(r\ge0\), the interior theorem already gives exactly one profile per sign.

### Uniform exclusion of other critical offsets

At every zero of (3), \(|\Phi|\asymp e^{-a_n}\). The compact gradient inequality \(|\nabla\Phi|\ge c_1|\Phi|^\theta\), with \(0<\theta<1\), applies uniformly near the compact limiting zeros at this fixed \(K\), as in [the proof on analytic faces](TAIL_BANDS.md#3-total-smoothness-and-topology). Hence the gradient of the first test in (3) is nonzero there. The change of its unit direction from that of \(\nabla\Phi\) is \(O(e^{-(1-\theta)a_n})\). At a critical point of \(w\), \(dR_n\) vanishes on its tangent line. By (4), \(J(A)\le C e^{-cn}\) for some \(c>0\). Thus \((A,\delta_n)\in X\) with \(\delta_n=C' e^{-c'n}\) for suitable positive constants.

On \(X\), \(\operatorname{dist}(R(A),E_K)\) vanishes wherever \(\delta=0\), so the compact definable Łojasiewicz inequality bounds a fixed positive power of this distance by \(C\delta\). Applying (4) again proves (1) for critical points. All remaining points below the cut are regular by the interior theorem. At the affine point impose \(G_{xx}(0)=0\) in addition to (3). By transversality at \(A_a\) its input is \(A_a+O(e^{-a_n})\), so (4) gives the affine estimate in (2).

On any interval omitting the neighborhoods in (1) there are no critical points or affine crossings. The signed counts are locally constant by compactness of the fixed-order circles and the inverse function theorem at every preimage. Taking one fixed sample point per complementary interval of the finite set \(E_K\) now proves the interval assertion in the theorem. In fact for large \(n\) every sample lies outside the exceptional neighborhoods and above \(-a_n\), and the portion of its complementary interval still under consideration is connected. The test (7) or the interior count applies at the sample.

Finally \(w_*(K)=\max_{\mathcal Z} R\) is well defined and at least \(w_a>w_0\). Compactness and (4) give the upper bound on the limit superior of \(r_{\max,n}-a_n\) by (5), and the segment argument after (5) gives the corresponding lower bound on its limit inferior. Each maximizing profile is critical for the ratio by smoothness of the circles and lies at positive ratio. Hence the convergence is exponential by (1) and finiteness of \(E_K\). This leaves the strict inequality in (2).

## 3. A uniform interval beyond the affine point

Use the analytic coordinate
\[
                       \epsilon_i=W(0)
\]
at the axis in unit left-slope volume gauge. It equals \(-10G_{xx}(0)/3\) there. Near \(A_a\) use \((\Phi,\epsilon_i)\) as coordinates. By transversality and the \(C^1\) estimates in [the analytic test](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme), (3) gives a single local interval in \(\epsilon_i\), also allowing \(K\) to vary. The offset restricted to it converges in \(C^1\) to the corresponding restriction of \(R\) to \(\Phi=0\). In particular, writing a prime on \(d\) for its \(K\)-derivative,
\[
              \partial_K r_{a,n}=(n+1)d'(K)+O(1),\qquad d'(K)<0 . \tag{8}
\]
The sign follows by the dependence on the upper \(m\), where \(d\) increases and \(K_{\rm hom}\) has strictly negative derivative. All local bounds here hold uniformly on small compact bands of \(K\)'s about each chosen interior \(K\).

We show that the limiting derivative of \(r\) in \(\epsilon_i\) at fixed \(K\), at the affine point, is strictly negative. Use (7) of [the exact sign proof](AFFINE_SIGN.md#3-removing-the-singular-terms-from-the-weight) for a unit derivative in \(\epsilon_i\) at **fixed ratio**. Let \(\sigma\) denote the resulting common logarithmic derivative of the slopes in the fixed interval. As in [the scaling proof for the upper limit](RATIO_INTERLACING.md#the-universal-first-variation), use the mode \(\mathcal Y\) with \(w(0)=1\) in the unit left-slope gauge, and
\[
 B_*=\frac1{\sqrt2}\big(m_b-a+(-1)^{n+1}(m_b+a)e^{-r_{a,n}/2}\big),
 \qquad m_b=(1-b)/3,\quad a=b t,\quad t=-\tanh(r_{a,n}/2).
\]
Here \(b=b_n(t)\) is the affine coefficient in \([-1,1]\). We claim
\[
                          n\sigma\longrightarrow C(K)>0 . \tag{9}
\]

Indeed \(r_{a,n}\to\infty\), so \(t\to-1\) and \(b\to b_0=\gamma^2/2\). This last assertion follows from the identity \(K_{\rm aff}((1-b_0)/3,-b_0)=K_{\rm hom}(m)\) and strict decrease in \(b\). Thus \(0<b_0<1/4\), \(B_*\) tends to a positive number, and so does \(D\) in the sign formula. In the notation of (4)–(7) of the sign proof the signed parameter \(d\) there tends to zero. The limiting left-half functions on \(s>0\) are
\[
 z=\sqrt{2b_0}\operatorname{csch}(\sqrt{2b_0}s),\qquad
 f=(2b_0)^{1/4}\big(\sinh(\sqrt{2b_0}s)\big)^{-1/2},\qquad
 \mathcal W=-C_1 f',\quad C_1>0 ,
\]
with \(C_1\) evaluated at \(b_0,0\). These follow by solving \(z'=-z\sqrt{z^2+2b_0}\) and \(f\sim s^{-1/2},\ f\propto\sqrt z\) in that limit.

The rescaled mode and its derivative converge on each bounded interval from zero to the regular solution of (5) in [the phase calculation](RATIO_INTERLACING.md#1-phase-and-normalization-on-every-high-affine-resonance), now with \(b=b_0,\ \omega_{b_0}=\omega>0\) and the limiting \(z\) above. Indeed \(1/z\) solves the regular first-order equation there, with \(1/z=s+O(s^3)\) uniformly and continuous dependence of its Taylor coefficients. Thus \(z^2-1/s^2\) remains bounded with local uniform convergence up to zero, and the regular equation after extracting \(s^{7/2}\) gives the required limit. Likewise the normalized \(f\) converges by the logarithmic derivative formula in (6) of the sign proof. The same rotating estimate with \(z\le1/s\) gives
\[
          n^{-1}\int_0^{2S}\mathcal Y^2\longrightarrow C_Y(K)>0 ,
\]
since \(S\to\infty\) and the limiting oscillator frequency stays positive. The numerator \(\int\mathcal W\mathcal Y^3\) converges to twice the limiting integral on the positive half-line. In fact \(|\mathcal W|\le C(-f')\) on the left halves, so their tails beyond \(L\) are bounded by \(C f(L)\), tending to zero in the iterated limit as in the universal first-variation proof.

The limiting integral is **strictly positive**. The limiting weight is positive and strictly decreasing since \(f'<0,\ f''=3pf/4>0\). The limiting potential \(\omega^2-35z^2/4\) is strictly increasing. There are infinitely many simple zeros by the rotating estimate. Pair consecutive lobes beginning with the first as in [the sign comparison](AFFINE_SIGN.md#4-positivity-by-consecutive-lobes). Each pair contributes strictly positively, and absolute convergence has already been shown. This proves (9). The argument also proves continuity of \(C(K)\) and convergence along any sequence of \(K\)'s tending to an interior value.

The chain rule at the affine point now gives
\[
 \left.\partial_{\epsilon_i}r\right|_K
     =-\sigma\,\big(b\,\partial_b\log K_{\rm aff}\big)\,
                  K\,\partial_K r_{a,n}
    \ \longrightarrow\
    -C(K)\left.(b\,\partial_b\log K_{\rm aff})\right|_{b_0,-1}\,
                   K\,d'(K)<0 . \tag{10}
\]
Here \(K_{\rm aff}\) is evaluated as a function of \(b,t\), with \(t\) fixed in its derivative. The formula follows as in (12) of [the near-extremal calculation](RATIO_INTERLACING.md#3-the-one-sided-extremum-at-fixed-k), since the difference of the fixed-\(K\) and fixed-ratio variations is tangent to the affine curve. The strict negativity of the affine log derivative persists at \(t=-1\) since \(0<b_0<1/4\).

By the local \(C^1\) convergence along \(\Phi=0\), a fixed interval just to the negative side of \(\epsilon_i=0\) therefore attains ratios up to \(r_{a,n}+2\delta\) for some fixed \(\delta>0\). Compactness gives a common choice over a band. The circle containing the affine point has a negative-sign arc joining it to the reflected affine point with ratio \(-r_{a,n}\), by [fixed-level stabilization](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber). Thus each prescribed ratio strictly between \(r_{a,n}\) and \(r_{a,n}+\delta\) is attained at least twice on that arc. For uniformity when \(K\) varies in a band, the local crossing near the positive affine point still continues to the opposite-ratio affine point by [the fixed-level paths](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant), even at an exceptional level where the fiber need not be smooth. More explicitly, the path theorem gives a path between these points with interior in the negative-sign locus, and the local crossing supplies a unique negative germ. Take a simple such arc by the finite graph property. It must pass through the chosen negative interval before it can leave the local chart, giving both occurrences. This proves the band-uniform lower bound on that component and finishes the strict inequality in (2).
