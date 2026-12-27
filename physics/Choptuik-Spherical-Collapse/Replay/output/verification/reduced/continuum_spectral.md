# From finite optical estimates to the spectrum on the core

[Checker](continuum_spectral.py) · [Record](continuum_spectral.json) ·
[Ordered high-mode bounds](continuum_spectral.slabs.gz) ·
[Tests](../../../tests/test_reduced_continuum_spectral.py)

The linearized signed fixed-duration evolution at the rising turn has exactly
three spectral dimensions outside radius \(0.9\). The multipliers are
\(1,\rho^{-1}\) and a simple real \(\mu\) within \(5.50\,10^{-14}\) of
\(100.15346556405219474910905\). The conclusion holds on the anchored
space and on every integer \(C^i\) space, with consistent projections.
The calculation of \(\mu\) in §§6–7 below is independent of the inner
contour count.

**One simplification.** The count needs only the high-input norm on
two halves of a period. The upper bounds \(0.120\) and \(0.095\)
give feedback below \(0.908\). Retaining all 1,024 phase bounds
improves this to \(0.742\). Both comparisons dispense with the
separate logarithmic-norm estimate and its second spatial differentiation.
We also verify the original signed-form route, which gives \(0.488\).

The inputs are the [fixed-clock linearization and source
interface](continuum_source.md), [RT chart](rt_proof.md), [phase
bounds](phase_source.md), [source and trial certificates](source_proof.md),
and [finite control and winding calculation](spectral_kernel.md).
Only the identification of the two remaining lines uses the [gauge
identities](section_proof.md#1-finite-changes-of-generator-and-the-linear-section).
Their derivation uses a smooth echo and the linearization, independently
of the count. No manifold or perturbed return theorem is assumed here.

## 1. The evolution and the compact remainder

Use complex scalars for spectral analysis. Write
\(H=\{f\in AC[0,1]: f'\in L^2\}\), with
\(\|f\|_H^2=|f(0)|^2+\|f'\|_2^2\), and \(D_a f(x)=f(ax)\).
The fixed-clock transformed equation has free generator
\(\mathscr D=-\nu x\partial_x\), with \(\nu=\mu_{\rm RT}>0\).
Let \(L=2\pi,\ \rho=e^{-\nu L},\ q_0=e^T\rho^2\).
After removing scalar growth and inserting the decay weight
\(\exp(-\lambda t)\), the equation and its signed one-period map are
\[
 u'=(\mathscr D+\widetilde N(t)-\lambda)u,\qquad
 A_\sigma=-q_\lambda E_{\sigma,\lambda}(L,0),\quad
 q_\lambda=q_0e^{\lambda L}.
\]
The sign occurs once. Here \(E\) denotes evolution for this equation.
The factor \(q_\lambda\) cancels the weight in the endpoint, hence
\(A_\sigma\) is independent of \(\lambda\). Time zero for the finite
calculation is the binary phase \(s_b=1244678822333071/2^{48}\).

Let \(P\) be orthogonal projection onto polynomials through degree 80
in \(H\), \(Q=I-P\), and
\[
 \widetilde N=B_f(t)P+\sigma(N(t)-B_f(t)P),\qquad 0\le\sigma\le1.
\]
The true \(N\) is periodic in the optical clock. The comparison \(B_f\)
is only required on this one closed interval. Its endpoint matrices
can differ. The true source maps \(C^i\) boundedly to \(C^{i+1}\) for
all integers \(i\ge0\), uniformly in phase. For the finite term, every
moment against a derivative polynomial \(p\) extends continuously to
\(C^0\) by \(f(1)p(1)-f(0)p(0)-\int fp'\). This gives the same gain.
The embedding \(H\to C^0\) is compact by
\(|f(x)-f(y)|\le\|f'\|_2\sqrt{|x-y|}\) and the anchor bound.
In particular the source is bounded on \(H\).

The dilations \(D_{\exp(-\nu t)}\) are strongly continuous contractions
on \(C^i\) in the maximum derivative norm and on \(H\). For \(H\) use
\(\|(D_af)'\|_2^2=a\int_0^a |f'|^2\) and density. The mild equation
\[
 u(t)=D_{e^{-\nu(t-r)}}u(r)+
 \int_r^t D_{e^{-\nu(t-s)}}[\widetilde N(s)-\lambda]u(s)\,ds
\]
defines a bounded evolution. Indeed the \(k\)-th Volterra iterate has
norm at most \(M^k(t-r)^k/k!\), with \(M\) the uniform perturbation
bound. Strong piecewise continuity suffices. Uniqueness on \(C^0\)
gives compatibility of all evolutions. Subtracting two mild equations
gives an \(O(|\sigma_1-\sigma_2|)\) operator bound on a fixed slab.

Take \(\lambda=0\) in the endpoint identity. Then
\[
 A_\sigma=W+\mathcal K_\sigma,\qquad
 W=-q_0D_\rho,\qquad
 \mathcal K_\sigma:C^i\longrightarrow C^{i+1}.                 \tag{1}
\]
In the integral, the input evolution is bounded at order \(i\), the
source gains a derivative and the final free dilation preserves it.
Integration is strong at order \(i+1\) for each fixed input. Thus the
remainder is compact on \(C^i\) by the compact inclusion, and on \(H\)
by factoring through \(H\to C^0\to C^1\to H\). The same proof works
for the exact evolution cut at the true turn. Only the remainder has
this gain.

## 2. Integrated trace with arbitrary initial data

Identify the derivative part of \(H\) isometrically with
\(L^2(0,\infty)\) by
\[
 (\mathcal T f)(r)=\sqrt{\nu x}\, f_x(x),\qquad x=e^{-\nu r}.
\]
The omitted coordinate is \(f(0)\). Dilation is the left shift
\(v(r)\mapsto e^{-\nu t/2}v(r+t)\). For an arbitrary force
\(F\in L^1([0,L],H)\), first consider \(u'=\mathscr D u+F\).
Writing \(v_0=\mathcal T u(0)\) and \(G(s)=\mathcal T F(s)\), the
exit trace is
\[
 \tau_u(t)=e^{-\nu t/2}v_0(t)+
      \int_0^t e^{-\nu(t-s)/2}G(s,t-s)\,ds .
\]
This is well defined in time \(L^2\), with norm at most
\(\|v_0\|_2+\int\|G(s)\|_2\,ds\) by translation and Minkowski.
Equivalently define the integral by completion of smooth functions.
The change of variables \((s,t)\mapsto(s,t-s)\) on the triangle
preserves null sets. For smooth states the formula is
\(\sqrt\nu\, u_x(t,1)\). It needs no derivative evaluation on the
initial \(H\) ball.

The shift equation \(v_t=v_r-\nu v/2+G\), together with the anchor
equation, gives
\[
 \tfrac12(\|u\|_H^2)'=-\tfrac\nu2\|u_x\|_2^2
                      -\tfrac12|\tau_u|^2+\Re\langle u,F\rangle_H .
\]
For smooth compactly supported derivative data and smooth forces
this is integration by parts. The integrated identity passes to all
the stated inputs by uniform convergence in \(H\) of the solutions
and \(L^2\) convergence of the traces. Hence the squared norm is
absolutely continuous, and the formula holds almost everywhere.

Write \(p=Pu,\ h=Qu\). The derivative basis is
\(p_i(x)=\sqrt{2i+1}\,P_i(2x-1)\) for \(0\le i<80\), with \(P_i\)
the ordinary Legendre polynomial. The low basis consists of 1 and
their primitives anchored at zero. Thus \(h(0)=h(1)=0\).
Set \(e=(0,1,\sqrt3,\ldots,\sqrt{159})^t\),
\(\tau_p=\sqrt\nu e^*p\), \(\tau_h=\tau_u-\tau_p\).
For smooth \(h\),
\[
 \langle p_i,-\nu(xh_x)_x\rangle_2
 =-\nu p_i(1)h_x(1)+\nu\langle xp_i',h_x\rangle_2
 =-\sqrt\nu p_i(1)\tau_h.
\]
The last bulk term vanishes by degree. The constant coordinate gives
zero. Smooth approximation of the **full forced equation**, as above,
passes the low ODE to the limit in integral form. This establishes
the single low forcing \(-\sqrt\nu e\tau_h\) even for rough inputs.

Dilation preserves \(PH\). Consequently the high free evolution is
\(QD_{e^{-\nu t}}|_{QH}\), itself a semigroup. A general high
solution is obtained by projecting the mild equation, which removes
the low force as well. To identify its trace and energy one can always
lift that high solution to the full free equation with its given
high force. Two such lifts differ by a low solution, whose trace is
exactly removed by subtraction. This also gives additivity of traces
when splitting the high solution into two responses.

Now take \(F=(\widetilde N-\lambda)u\), put
\(g=\sigma(N-B_f)p\), and write \(D_P=\mathscr D|_{PH}\).
The resulting identities are
\[
 \begin{split}
 p'&=(D_P+B_f-\lambda)p+Pg+\sigma PNh-\sqrt\nu\, e\tau_h,\\
 h'&=(Q\mathscr DQ+\sigma QNQ-\lambda)h+Qg,\\
 \tfrac12(\|h\|_H^2)'&=-(\lambda+\nu/2)\|h\|_H^2
    -\tfrac12|\tau_h|^2+\Re\langle h,\sigma Nh+Qg\rangle_H .
 \end{split}                                                     \tag{2}
\]
The second equation denotes a mild equation with the compressed
semigroup. The last follows by subtracting the energy of the first
row from the full energy. The cross term of
\(-|\tau_p+\tau_h|^2/2\) cancels precisely the low boundary forcing.
This proof applies also to a high mild equation with independently
specified \(Qg\).

For the normalization check, omit the square roots temporarily and
write \(L_{ij}=(-1)^{i-j}\binom{i}{j}\binom{i+j}{j}\) for \(j\le i\),
zero otherwise. With \(M_{ij}=1/(i+j+1)\), \(G=LML^t\) and
\(K=LM\,\mathrm{diag}(-j-1)L^t\), the checker clears denominators
and directly integrates the first 96 derivative modes. It verifies
\(G_{ii}=1/(2i+1)\), zero off-diagonals, \(K_{ij}=-1\) for \(i<j\),
\(K_{ii}=-(i+1)G_{ii}\) and zero below the diagonal. In particular
\(K+K^t=-G-\mathbf1\mathbf1^t\). The low block gives
\(\|D_P\|_F^2=20312560\nu^2,\ \|e\|^2=6400\).
The check includes 1,280 entries crossing the split. The argument
above supplies the infinite tail.

## 3. What the finite estimates have to enclose

Let \(\Pi_i\) be the disjoint orthogonal bands of polynomial degrees
\(0\!:\!48,\ 49\!:\!64,\ 65\!:\!80\). Use time \(L^2(H)\) norms
for all paths unless stated otherwise. From the **full-output**
prefix discrepancies \(\epsilon_i\),
\[
 \|g\|\le\sum_i\epsilon_i\|\Pi_i p\|.
                                                               \tag{3}
\]
In particular the error paid here includes the forcing of the high
equation. Denote the weighted finite evolution by \(\Phi(t,s)\),
\(F_f=\Phi(L,0)\), and let the two control maps be \(I,e\).
A finite homogeneous observation has norm bounded by the square
root of the norm of its upper observation Gram. At the endpoint,
after any orthogonal projection \(M\), the control bound is the
square root of \(\|M C M^*\|\) for its upper control Gram \(C\).
These follow by taking the product of the map and its adjoint in
the appropriate order.

For the circle \(|z|=.9\), the endpoint condition is
\(p(L)=-z p(0)/q_\lambda\). The finite resolvent is
\(R=(z I+q_\lambda F_f)^{-1}\). Thus the causal solution gets the
correction \(-q_\lambda\Phi(t,0)R\) times its causal endpoint.
To see why the signed Gram bound is valid, index time blocks
\([a_i,b_i]\) and suppress the observation band and control type.
For each pair, strip off the observation from \(a_i\) to the output
time and the control from the input time to \(b_j\). The middle map is
\[
 D_{ij}=\mathbf1_{i>j}\Phi(a_i,b_j)
       -q_\lambda\Phi(a_i,0)R\Phi(L,b_j).
\]
The first term is absent if \(i\le j\). The direct same-block causal
kernel is handled separately. The squared Hilbert–Schmidt norm on
this block pair is bounded by
\(\operatorname{tr}(O_iD_{ij} C_jD_{ij}^*)\). This expression is
monotone in either positive Gram with the other fixed. Unweighted
within-block Grams are upper bounds in quadratic form order because
the two end factors acquire scalar contractions on the corresponding
time spaces. So one can take upper Grams **before expanding the
square**, retaining the sign of the mixed term. The same-block causal
kernel has the maximum of its block norms, bounded by the maximum of
the block Hilbert–Schmidt norms. Add that maximum after taking the
square root of the sum over ordered pairs. The same argument with
no resolvent term gives the causal gains used below.

This identifies the finite hypotheses used from the [continuous
matrix calculation](spectral_kernel.md#weighted-controls-and-the-contour).
It also explains why changes to an isolated mixed term would require
a separate argument. The checker uses the signed contour gains and
winding in the [source record](source_proof.json). For the causal
calculation it reads the [matrix packet](spectral_kernel.grams.gz)
and reconstructs its own gains, bounding each matrix norm by
\(\|(M^*M)^8\|_F^{1/16}\).

## 4. Contour separation without a differentiated energy form

Take \(\lambda=9/200\) and \(\alpha=\lambda+\nu/2\). For an
eigenvector on \(|z|=.9\), both parts of the weighted evolution have
endpoint factor \(-z/q_\lambda\), of modulus greater than one since
\(q_\lambda<.896247\). For the gains \(G_{ij}\) of the two twisted
channels in §3, put \(b=\sum_i\epsilon_i G_{i0}\),
\(d=\sum_i\epsilon_i G_{i1}\). The checked bounds are
\(b<.161504,\ d<.413510\). By (2)–(3),
\[
 \|g\|\le b\|Pg\|+b\|\sigma PNh\|+d\|\sqrt\nu\,\tau_h\| .          \tag{4}
\]

Use any positive periodic step upper bound \(Z(t)\) for \(\|N(t)Q\|\).
Write \(Z_m=\sup Z\), \(\bar Z\) for its mean, \(a=\alpha-\bar Z\).
Only \(a>0\) is required. Put
\[
 m(t)=\exp\int_0^t(\bar Z-Z(s))\,ds,\qquad
 \kappa=\max m/\min m.
\]
This multiplier is positive, absolutely continuous and periodic.
The [native optical slabs](high_source_fields.py) start at optical
phase zero. Use \(Z(t)=Z_{\rm native}(s_b+t\bmod L)\).
A cyclic change of cut preserves the mean and the oscillation of
the periodic primitive of \(\bar Z-Z\), so both constants are
computed on the native grid. This rotation concerns only the exact
source and its bounds.

For \(v=m h\), expand \(\|\sigma QNv-Zv\|_H^2\ge0\) and use the
joint upper on the entire high-input column. Pointwise this gives
\[
 \Re\langle v,\sigma Nv\rangle_H
 \le Z\|v\|_H^2-\|\sigma PNv\|_H^2/(2Z).
\]
Multiply (2)'s energy by \(m^2\), include the derivative of this
weight, then integrate. The endpoint change is nonnegative, hence
\[
 a\|v\|^2+
 \frac{\|\sigma PNv\|^2}{2Z_m}
 +\frac{\|m\sqrt\nu\,\tau_h\|^2}{2\nu}
 \le\|v\|\|m Qg\|.
\]
The last two terms together are at most \(\|mQg\|^2/(4a)\).
Cauchy–Schwarz, followed by removing the weight from (4), gives
\[
 \|g\|\le
 \left[b^2+\kappa^2\frac{Z_m b^2+\nu d^2}{2a}\right]^{1/2}\|g\| .
                                                               \tag{5}
\]
The factor \(\kappa\) is paid only on the high response. The direct
\(Pg\) term combines with \(Qg\) by orthogonality.

Each archived cell is authenticated against the ordered slab digest
of [the high-input calculation](high_source.json). Rounding its
\(NQ\) bound up in millionths gives maxima \(119365\) and \(94284\)
in the first and second half. The following comparisons hold.

| Upper bounds on \(Z\) | Mean at most | \(\kappa\) at most | Cost in (5) at most |
|---|---:|---:|---:|
| .120 then .095 | .107500 | 1.040052 | .907243 |
| All 1,024 cells | .096239 | 1.039755 | .741502 |

For \(n\) equal cells with integer heights \(z_i=10^6 Z_i\), the
extrema of \(\log m\) occur at cell edges. Multiply the range of
the partial sums of \(\sum_j z_j-n z_i\) by \(L/(10^6n^2)\)
and exponentiate to obtain \(\kappa\). No numerical quadrature of
the weight is needed.

### Separate check with the signed logarithmic norm

The stronger estimate in [the signed-form calculation](high_source.md)
is \(\Re\langle h,Nh\rangle_H\le l\|h\|_H^2\) on \(QH\), with
\(0\le l<.019180\). It holds for the entire homotopy since
\(0\le\sigma\le1\). The bulk dissipation of the high free generator
is exactly \(\nu/2\), with the exit trace additional. Put
\(a_*=\alpha-l>.10997385\), \(X=\|h\|\), \(Y=\|\sqrt\nu\,\tau_h\|\).
Then
\[
 a_* X^2+Y^2/(2\nu)\le X\|Qg\|.
\]
With \(\zeta=\sup\|NQ\|\) or any common upper, the last two terms
of (4) cost at most \(b\zeta X+dY\). Completing the square at
\(X=\|Qg\|/(2a_*)\) and combining with \(b\|Pg\|\) gives
\[
 \left[b^2+
 \left(s+\sqrt{s^2+\nu d^2/(2a_*)}\right)^2\right]^{1/2},
 \qquad s=b\zeta/(2a_*).
\]
Using the precise recorded upper bounds gives cost below .487375.
Either proof forces \(g=0\), and the corresponding integrated estimate
forces \(h=0\). Continuity upgrades time \(L^2\) vanishing to vanishing
everywhere. The low path is then zero by finite twisted invertibility.

## 5. Rank, change of cut and regularity

On the circle \(z-W\) is invertible by its Neumann series since
\(\|W\|\le q_0<.9\). Equation (1) factors \(z-A_\sigma\) through
identity minus compact, so the Fredholm alternative and §4 exclude
all spectrum on the circle. The exterior projection is the identity
minus the interior resolvent integral. It is compact by subtracting
the analogous expression for \(W\) and using the resolvent identity.
Thus it has finite rank. It is norm continuous in \(\sigma\), and
projections less than one apart in norm have equal finite rank by
injectivity on each other's ranges.

At \(\sigma=0\) the polynomial space is invariant, and the quotient
is the high compression of \(W\), of norm at most \(q_0\).
The finite restriction is \(-q_\lambda F_f\). Its continuous
determinant count gives 78 interior roots with multiplicity among
81. For the triangular operator the exterior projection has zero
quotient block, so its range is in \(PH\) and equals the exterior
range of the finite restriction. The rank is three throughout.

Only now set \(\sigma=1\). Write \(\delta\) for the true turn time
after the binary start. Moving the cut from \(0\) to \(\delta\)
interchanges the segment factors \(E(\delta,0)\) and \(E(L,\delta)\)
by periodicity of the exact generator. Place the signed scalar in
one factor. The nonzero resolvent sets for \(UV,VU\) agree by
\[
 (z-UV)^{-1}=z^{-1}[I+U(z-VU)^{-1}V].
\]
The factors intertwine the exterior projections. Each is injective
on the corresponding exterior space because the product is invertible
there. The dimensions therefore agree. This uses no inverse evolution
on the infinite-dimensional core.

Call the signed operator at this cut \(A\). It satisfies (1) on \(H\)
and all \(C^i\), including \(C^0\). Outside \(q_0\) a spectral point
must be an eigenvalue by the same compact alternative. For a chain
\((A-z)f=g\) use
\[
 f=(z-W)^{-1}(\mathcal K f-g).
\]
If \(g\) is smooth, start at \(C^0\) and increase the regularity by
one at each application, since the Neumann series converges at
every finite level and the inverses agree on shared inputs. This
also works starting in \(H\subset C^0\). Induction along a chain,
beginning with \(g=0\), puts every member in all \(C^i\).
Conversely a smooth chain belongs to every space. Hence the
exterior eigenspaces and their algebraic multiplicities agree.
On common contours the resolvents agree by uniqueness in \(C^0\).
In particular the projections in \(C^1,C^2\) are compatible.
The spectrum on the remaining summand is compact and strictly inside
radius .9, giving powers bounded by \(C_i(.925)^n\) by resolvent
integration. Conjugation by the smooth invertible map
\(u\mapsto J^2 u(Y)\) gives the same assertions on the physical
core. The [moving-label quotient](section_proof.md) uses this
conclusion at the two regularities.

## 6. Independent forward comparison

Take the exact source, \(\lambda=.715\), and start at the true turn
\(0<\delta<\delta_t=2\,10^{-13}\). First stop at the binary endpoint
\(L\). On this interval split the high solution into two responses of
the same high equation. One starts at \(h(\delta)\) with zero forcing.
The other starts at zero with the actual \(Qg\). For each response
use \(X=\|h\|\), \(Y=\|\tau_h\|\), and
\[
 \theta=\max\{0,\Re\langle h,Nh\rangle_{L^2(H)}/X^2\},
 \quad\theta=0\ \text{if }X=0 .
\]
Use the uniform \(\zeta<.119365\) from the high-input record.
Cauchy–Schwarz gives
\(\|PNh\|\le\sqrt{\zeta^2-\theta^2}\,X\), because \(h=Qh\).
The two responses may have different values of \(\theta\).

Let \(\alpha=\lambda+\nu/2,\ a=\alpha-\zeta,\ j=\sqrt{\alpha^2-\zeta^2}\),
\(f_0=(\alpha+j)/2\), all positive. With
\(a_\theta=\alpha-\theta,\ z_\theta=\sqrt{\zeta^2-\theta^2}\),
\[
 a_\theta\ge a,\qquad
 z_\theta/a_\theta\le\zeta/j,\qquad
 z_\theta^2/a_\theta\le\zeta^2/f_0.
\]
The last two follow by clearing positive denominators and using
\((\alpha\theta-\zeta^2)^2\ge0\) and
\(f_0(\theta-\zeta^2/(2f_0))^2\ge0\).

For a free unit input (2) gives \(2a_\theta X^2+Y^2\le1\).
For a forced input the right side becomes \(2X\|Qg\|\).
Let \(b,d\) be any nonnegative pair of low gains for the two controls.
Maximize \(b z_\theta X+d\sqrt\nu\,Y\) on the free ellipse.
For the forced ellipse first translate its center to
\(\|Qg\|/(2a_\theta)\), then include \(b\|Pg\|\) by orthogonality.
The resulting upper factors are
\[
 H(b,d)=\sqrt{(b\zeta)^2/(\alpha+j)+\nu d^2},\qquad
 C(b,d)=\sqrt{b^2+(s+\sqrt{s^2+\nu d^2/(2a)})^2},
 \quad s=b\zeta/(2j).
\]
The high endpoint is bounded by
\[
 e^{-a(L-\delta)}\|h(\delta)\|_H+\|g\|/\sqrt{2a}.
\]
Indeed (2) implies the scalar norm inequality with damping \(a\)
and force \(\|Qg(t)\|_H\), by first differentiating
\(\sqrt{\|h(t)\|_H^2+\epsilon^2}\) and letting \(\epsilon\downarrow0\).
Use the \(L^2\) norm of the exponential convolution kernel.

Only the finite homogeneous initial value at \(\delta\) is lifted to
time zero. Since \(\|N\|_{H\to H}<222<259\) by
\(|u(x)|^2\le(1+x)\|u\|_H^2\) and the full \(L^2\to H\) source
bound, the backward finite lift costs at most
\[
 B_\ell=\exp[\delta_t(\|D_P\|_F+\lambda+259+\sum_i\epsilon_i)].
\]
This follows by Grönwall on the finite ODE using
\(\|B_f\|\le259+\sum_i\epsilon_i\). Zero-extend controls before
\(\delta\) and restrict observations to \([\delta,L]\).

Use the observation bounds \(o_i\) of §3 and the two causal gains
summed against \(\epsilon_i\) to obtain \(b,d\). Inequality (3) gives
\[
 \|g\|\le\frac{B_\ell\|p(\delta)\|\sum_i\epsilon_i o_i+
               H(b,d)\|h(\delta)\|}{1-C(b,d)} .
\]
The checked feedback is below .161819. For the low endpoint projected
by \(M\), use the two endpoint control bounds \(b_M,d_M\) of §3.
Then
\[
 L_M=B_\ell\|M F_f\|\|p(\delta)\|
       +H(b_M,d_M)\|h(\delta)\|+C(b_M,d_M)\|g\|
\]
bounds \(\|Mp(L)\|\). The actual error \(g\) is paid once in this
closure. It has not been prescribed independently of the path.

For the short final interval \([L,L+\delta]\), put
\(E=e^{259\delta_t},\ U=259\delta_t E,\ D=(\|D_P\|_F+\lambda)\delta_t+U\).
Variation of constants gives total amplification at most \(E\) and
source cost at most \(U\). A low initial state stays low under free
dilation and its free drift is at most \(D-U\) times its norm.
Let \(d_0\) be the normalized integer trial anchor,
\(\ell x=\langle d_0,x\rangle\), \(M_\perp=I-d_0\ell\).
It commutes with \(P,Q\). Put \(\Pi_u=I-u\ell\), where
\(\ell u=1\), \(\|u-d_0\|\le\Delta=4\,10^{-6}\).
Then \(\|\Pi_u-M_\perp\|\le\Delta\).
With \(h_e\) the high endpoint bound and
\(R_e=E\sqrt{L_I^2+h_e^2}\), the three costs divided by \(q_\lambda\)
are at most
\[
 R_e,\qquad L_{M_\perp}+D L_I+E h_e+\Delta R_e,\qquad
 U L_I+E h_e+\Delta R_e .
\]
The high state is charged fully to either projected row. The two
intervals sum to \(L\), so the sign and scalar are common to all rows.

## 7. The isolated line and uniform powers

For unit low and high inputs respectively, the preceding estimates
give the full norm row \(R\) of \(A\) and the two component rows
\(M\) of \(\Pi_u A\) bounded by
\[
 R=(1967.33,740.90),\qquad
 M=\begin{pmatrix}43.82&179.64\\ .951&8.638\end{pmatrix}.
\]
Thus \(B_u=\Pi_u A|_{\ker\ell}\) is majorized at every iterate by
powers of \(M\) acting on the vector of component norms. With
\(r=48.15\), \(w=(r-M_{22}+M_{12},r-M_{11}+M_{21})^t>0\),
the checker verifies \(Mw<rw\) and \(\|w\|_2/\min w_i<42\).
The weighted maximum norm gives \(r(B_u)<r\) and
\(\|B_u^n\|\le42r^n\). For every \(|z|\ge100\), summation of the
component Neumann series gives
\[
 \|(z-B_u)^{-1}\|\le K=\|(100I-M)^{-1}\|_F<.04217,\qquad
 \|\ell A(z-B_u)^{-1}\|\le J=\|R(100I-M)^{-1}\|_2<87.53 .
\]

Use the [signed physical trial](trial_source.md) in anchored units,
\(D_0=\mathcal J W_1\), \(c_D=\ell D_0\), \(m=100.15346556405219474910905\),
\(r_D=(A-m)D_0\). The trial supplies
\(\|r_D\|<\delta_D=6.206\,10^{-16}\),
\(\|D_0\|<1+\epsilon,\ |c_D-1|<\epsilon=10^{-18}\).
For \(u_0=D_0/c_D\), orthogonality gives
\(\|u_0-d_0\|\le2\sqrt\epsilon/(1-\epsilon)\).
Moreover \(\|\Pi_u\|=\sqrt{1+\|u-d_0\|^2}=\|u\|\)
by resolving the orthogonal coordinate on \(d_0\) and its complement.
Write \(U_0=(1+\epsilon)/(1-\epsilon)\).

On \([100,101]\) form
\[
 w_z=(z-B_{u_0})^{-1}\Pi_{u_0}r_D,\qquad
 \Phi_*(z)=m+(\ell r_D+\ell A w_z)/c_D.
\]
This continuous real map differs from \(m\) by at most
\((1+J U_0)\delta_D/(1-\epsilon)<5.50\,10^{-14}\).
Its image lies strictly inside the interval, so it has a fixed
point \(\mu\). Applying \(\ell\) and \(\Pi_{u_0}\) shows
\(Av=\mu v\) for \(v=D_0+w_\mu\).
The correction is bounded by
\(K U_0\delta_D<2.62\,10^{-17}\), small enough to keep
\(u=v/c_D\) in the allowed tilt.

In \(\mathbb C u\oplus\ker\ell\) the matrix of \(A\) is upper
triangular with diagonal \(\mu,B_u\). Therefore \(\mu\) is simple.
The left functional
\[
 \Lambda=(\ell+\ell A(\mu-B_u)^{-1}\Pi_u)/c_D
\]
has \(\Lambda A=\mu\Lambda,\ \Lambda v=1\).
Using \(\|u\|\le U_0+K U_0\delta_D/(1-\epsilon)\) gives
\(\|\Lambda\|<88.54,\ |\Lambda D_0-1|<2.32\,10^{-15}\).
In particular, for \(n\ge0\),
\[
 A^n-\mu^n v\Lambda=(I-v\Lambda)B_u^n\Pi_u,\qquad
 \|A^n-\mu^n v\Lambda\|\le3800(48.15)^n,\qquad
 \|A^n\|\le3900\,\mu^n .
\]
The identity follows from \(\Pi_u A=B_u\Pi_u\), with
\(I-v\Lambda\) undoing the projection on \(\ker\Lambda\).
The rational check uses \(\|I-v\Lambda\|\le1+\|v\|\|\Lambda\|\).
These explicit constants are for \(H\).

For use without the count, (1) alone makes \(v\) smooth by the
Neumann series, and extends \(\Lambda\) to \(C^0\) as
\(\Lambda\mathcal K(\mu-W)^{-1}\).
The identity
\(A^n=W^n+\sum_{j<n}A^{n-1-j}\mathcal K W^j\)
bounds \(C^0\) powers by \(C\mu^n\) since \(\mathcal K:C^0\to C^1\)
and \(H\hookrightarrow C^0\).

Finally the independent gauge identities give the two eigenvalues
\(1,\rho^{-1}\), with \(2.87<\rho^{-1}<2.88\).
These and \(\mu\) exhaust the three dimensions in §5 and are simple.
The functional \(\Lambda\) kills both gauge eigenlines by distinctness
of the eigenvalues, so the section direction has precisely the same
positive overlap as the unadjusted trial.

## Replay and scope

Run from the repository root.

~~~sh
.venv/bin/python -B output/verification/reduced/continuum_spectral.py --check
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_continuum_spectral.py
~~~

To regenerate the ordered cells, supply a scratch path.

~~~sh
.venv/bin/python -B output/verification/reduced/high_source.py --workers 6 --save-slabs tmp/high-slabs.json
.venv/bin/python -B output/verification/reduced/continuum_spectral.py --slabs tmp/high-slabs.json
~~~

The compressed file stores the compact JSON bytes before the final
newline. Its hash matches the digest generated by the high-source
replay. The checker uses Python integers, rational comparisons and
288-bit FLINT/Arb enclosures. It recalculates the scalar consequences
and the forward matrix costs. It accepts the earlier verified finite
winding, twisted gains, input comparisons and trial residuals.
Reconstruct those inputs using the linked source and panel replays.
The tests include exact compressed dilation orbits with radial derivative
degrees 80 and 93, an altered boundary sign, phase reordering, a
noncontractive uniform high estimate, and false spectral bounds.
These computations supplement the infinite-dimensional proof. They
make no claim concerning nonlinear trapping or global outcomes.
