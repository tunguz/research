# Uniqueness of the high-order shot near the critical ray

Use the [shooting convention](ADS_RAYS.md) and
[the limiting ray tests](ADS_RAY_LIMITS.md). The axis ratios are
\(L=P(0)/G(0)\) and \(J=K/(G(0)P(0)^2)\), so along the ray
\(K=g^3L^2J\) increases with the unknown first warp value \(g\).

**Theorem.** There is an open neighborhood of
\((L,J)=(4/3,2/3)\) on which the eventual integer of the
[ray-limit theorem](ADS_RAY_LIMITS.md) is **one**. Thus for every
ray in this neighborhood, at each sufficiently large order there
is a unique ordered profile with these two first-axis ratios.
It belongs to the component of the affine resonance and is a
regular point of projection onto the ratios. The order cutoff
can depend on the individual ray.

This is a statement at fixed \(L,J\) with \(K\) free. The proof
uses the scaled limiting oval of the
[near-extremal analysis](NEAR_EXTREMAL.md). Its projection is
transverse to the change in scale away from one endpoint. Near that
endpoint a trajectory can spend a long time at the equilibrium of
negative \(r\) before reaching the equilibrium of positive \(r\).
We analyze the **limiting half-lines** here. For the rapid mode we
measure phase from the first cut throughout the transition. This
allows derivatives in the crossing time without paying a factor of
the frequency.

## 1. Reduction to limiting half-lines

The center ray itself is treated in
[ADS_RAY_LIMITS.md, Section 7](ADS_RAY_LIMITS.md#7-a-region-with-exactly-one-profile-per-high-order).
Consider any sequence of other rays tending to it. For each ray
take limits in the order first. These are the finitely many
limiting values \(g\) of the ray-limit theorem. By that result
there is at least one. Throughout this proof the term *candidate*
means one of those limits. Along our sequence every candidate
has \(K\to K_*=32/729\). In fact for the positive half-lines
\(6g+L+J\ge4\), and \(g^3L^2J\le K_*\), forcing \(g\to1/3\).
For the affine double ends this follows directly from their
explicit curve. No other cases are possible.

Use the upper root \(m=(1+\gamma^2)/3\) with
\(K=8m^3(1-m)^2(1-2m)\), so \(\gamma\to0\) through positive
values. At the first axis put
\[
 U_0=\log(2m^3(1-m)),\quad F_0=\log m,\qquad
 \mu=\frac{\log(g^3 L)-U_0}{\gamma^2},\qquad
 \nu=\frac{\log g-F_0}{\gamma^{3/2}} .
\]
All limiting pairs \((\mu,\nu)\) lie on the oval
\[
   \mathcal F(\mu,\nu)=\mu\sqrt{1+2\mu/15}+C_0\nu^2=0,
   \qquad -15/2\le\mu\le0,\qquad C_0>0 . \tag{1}
\]
Indeed approximate each candidate by actual profiles on its ray
of arbitrarily high order with its first-axis data as close as
desired, in particular with \(n\gamma\to\infty\). The boundedness
and assertion follow from
[the end estimates](NEAR_EXTREMAL_LIMIT.md) and
[the resulting alternatives](NEAR_EXTREMAL.md#1-the-remaining-regime).
For the affine double end the limit is \(D=(-15/2,0)\).

We recall how to use the translated limits of those proofs on
the positive half-lines themselves. On any finite time interval
of such a half-line the approximations above may be made arbitrarily
accurate, by ordinary continuous dependence from the analytic
initial germ. The time interval can be chosen separately for
each member of the sequence, and the scaled distance of its
far end from the second axis of the approximant can be made
arbitrarily large. Consequently at a sequence of scaled times
tending to infinity on these half-lines one has exactly the
deep-limit alternatives of the
[deep-interior calculation](NEAR_EXTREMAL_LIMIT.md#4-the-deep-interior).
In the scaled variables used there, translates converge on bounded
intervals to
\[
  P=\Gamma=0,\qquad
  R=\pm2 \quad\text{or}\quad R=2\tanh(t-t_0). \tag{2}
\]
The variables \(f,u,V\) of that calculation tend to zero there,
so \(R'\) converges as well. In this proof \(P\) after a scaled
cut denotes the scaled velocity, and the original angular profile
is used only in the definition of the axis ratios.

### The radial direction of the oval

Use the two coordinates of rays
\[
 a=-\log(LJ)+\log(8/9),\qquad
 b=-\tfrac13\log(L^2J)+\tfrac13\log(32/27).
\]
From the definitions,
\[
 a=\gamma^2(\mu+5/2)+O(\gamma^4),\qquad
 b=\gamma^{3/2}\nu+\gamma^2+O(\gamma^4). \tag{3}
\]
The remainders are fixed analytic functions of \(\gamma^2\).
Since \((-5/2,0)\) is off the oval, \(\gamma\) is comparable
to \(|a|^{1/2}+|b|^{2/3}\) for all candidates. For the same
sequence of rays, any two choices of candidate therefore have
comparable \(\gamma\)'s. In fact their ratios tend to one and
their scaled pairs differ by \(o(1)\).

To see this, the limiting dilation of
\((\mu+5/2,\nu)\) has weights \(2,3/2\). On the oval away from
\(D\),
\[
 2(\mu+5/2)\mathcal F_\mu+\tfrac32\nu\mathcal F_\nu
                       =\frac5{\sqrt{1+2\mu/15}}>0 . \tag{4}
\]
Hence on any nontrivial dilation orbit starting at the center
there is at most one crossing. More explicitly the orbit stays
in the half-plane \(\mu>-15/2\) up to any first encounter with
that boundary. The value of \(\mathcal F\) starts negative and
at every zero has strictly positive derivative in the increasing
log scale. An encounter with \(D\) is only possible on the negative
horizontal radius, which has no other zero. This proves the claim
by subselection in (3).

Fix one candidate on each ray, write \(d\) for its \(\gamma\),
and vary \(\gamma=d\chi\) **keeping the ray fixed**. We need
only a small interval of \(\chi\) about 1. From (3), at the base
point
\[
   \partial_\chi\mu=-2(\mu+5/2)+o(1),\qquad
   \partial_\chi\nu=-3\nu/2+o(1). \tag{5}
\]
The same formulas hold with \(\chi\partial_\chi\) on nearby
intervals. The map between \(\chi\) and \(g\) has nonzero derivative
for every positive \(\gamma\) under consideration.

## 2. The regular part of the limiting oval

Suppose the limiting pair differs from \(D\). Cut at \(s=B/d\)
for a sufficiently large fixed \(B\), with the original time
\(ds=dx/\sqrt Q\). At this cut use the scaled variables of
[NEAR_EXTREMAL.md](NEAR_EXTREMAL.md) at the actual \(\gamma\).
The positive half-line stays close to \(R=2,\ P=\Gamma=0\)
from the cut onwards. Indeed this holds on bounded scaled
intervals by the limiting incoming orbit, and at diverging scaled
times a departure would require a further transition from the
positive state, excluded by (2). For clarity, a first crossing
of an intermediate \(R\)-level downwards deep in the interval
is impossible by the strictly positive derivative at that level
in (2). Equivalently one can apply the one-sided alternative of
the near-extremal proof to the finite approximations above.

Let \(R_i,P_i,\Gamma_i\) be the resulting data. The scalar
condition for a stable half-line is
\[
                  P_i-P_s^\gamma(R_i,\Gamma_i)=0. \tag{6}
\]
By [the limiting scalar equation](NEAR_EXTREMAL.md#the-limiting-scalar-equation)
its limit is a positive smooth factor times \(\mathcal F\).
We need the first derivative also with respect to \(\chi\).
Keep the cut at \(B/d\), so in the time \(ds\) scaled by the
fixed base \(d\) the leading rapid frequency is \(\Omega/d\),
where \(\Omega^2=10/3\). The bounded holomorphic extensions of
the finite cut data in \(\chi\) follow exactly as in the
[scaled cut argument](EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime).
After taking a subsequence of the cut phase, the limiting
calculation of the residual applies for each real \(\chi\) in
a fixed small interval, with the scaled cut time now \(B\chi\).
One chooses the interval small enough that the limiting orbit
to the cut stays in the finite-time chart.

The stable graph in (6) has the same uniform holomorphic bounds
in \(\chi\). In the infinite-time contraction of
[NEAR_EXTREMAL.md, Section 3](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval)
use time \(d(s-s_i)\) on the positive half-line. The scalar
kernels have real decay rates bounded below on a sufficiently
small complex disk about \(\chi=1\). For the mode the constant
eigenvalues in this time are
\(-\chi/2\pm i\omega(d\chi)/d\), and
\(\operatorname{Im}\omega(d\chi)=O(d^2)\), with bounded
diagonalizing matrices and inverses. The perturbation has uniform
analytic bounds since \(G-m=O(\gamma^2 f)\). Thus the same
contraction holds with slightly smaller decay exponents, for
example \(1/3\) on the mode and \(2/3\) on the backward-solved
\(P\) in the small decaying solution. This gives the claimed
bounds by holomorphic iteration. For real \(\chi\) the limiting
condition at \(B\chi\) is the condition computed in the cited
scalar equation. Hence Cauchy estimates and real convergence
give convergence in \(C^1\) of the residual along the varying ray.

By (4)–(5) its limiting derivative at the root is nonzero.
There is at most one candidate in this case, since all other
choices would have \(\chi\to1\). Moreover this is a simple
root of the ray restriction of the band test \(\Phi\).
Indeed in the interior angular band for any **fixed** member
of the sequence the stable graph before restriction is a
smooth hypersurface in the state and \(K\). Any two transverse
cut descriptions of this local stable condition give defining
functions differing by a nonzero factor, by the flow
diffeomorphism and the implicit function theorem. This remains
true after pulling them back to the axis data and then to the
ray. Thus a single profile contributes to the eventual integer.

## 3. A graph at the negative equilibrium

We give the estimate needed when the limiting axis pair is \(D\).
All variables in this section are on the analytic energy chart
of [the long-interval proof](NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval).
In scaled time the equations are
\[
 \begin{aligned}
 R'&=2-R^2/2+6m\Phi_\gamma(f),\qquad
 \Phi_\gamma(f)=(e^{\gamma^2 f}-1)/\gamma^2,\\
 P'&=RP/2-Z,\qquad Z=3V^2-3\gamma P V+\gamma^2 P^2,\\
 \Gamma'&=M\Gamma,\qquad
 M=\begin{pmatrix}R-\gamma V&1/\gamma\\ -10G/\gamma&-3R/2\end{pmatrix},
 \qquad G=m e^{\gamma^2 f}.
 \end{aligned} \tag{7}
\]
Here \(f,V\) are uniformly analytic functions of the state,
vanishing at \(P=\Gamma=0\) for all \(R\) near \([-2,2]\).
At \(\gamma=0,\ V=-\Gamma_2/\Omega^2\) by (5) of that proof.
Use \(|z|_\Omega^2=z_1^2+z_2^2/\Omega^2\) for real mode vectors.
In particular
\[
        Z=3\Gamma_2^2/\Omega^4+
                 O(\gamma(|P|+|\Gamma|)^2). \tag{8}
\]

Take an incoming cut near \(R=-2\), in the **forward** direction,
and denote its \(P,\Gamma\) by \(p,z\). Let
\(R_\diamond(p,\gamma)\) be the initial value giving the nearby
affine orbit tending to \(R=-2,\ P=\Gamma=0\) at \(+\infty\)
when \(z=0\). The local stable curve in \(\Gamma=0\) gives this
analytic function with bounded derivatives, also at \(\gamma=0\).
Indeed the scalar linear rates for \(R,P\) there are \(2,-1\)
in triangular form, uniformly, and the stable direction has
nonzero \(P\) component. The equation on this invariant plane
is regular at \(\gamma=0\). In particular
\(R_\diamond(0,\gamma)=-2\).

**Graph estimate.** Fix a sufficiently small \(p_*>0\). For
\(p\) sufficiently close to \(p_*\), \(\gamma\to0\), and
\(z\ne0,\ |z|\to0\), the small solutions passing from near
\(-2\) through a delayed crossing to the stable positive end
have initial \(R\) given by a single graph
\[
                   R=\mathcal R(p,z,\gamma).
\]
Use \(t=d(s-s_i),\ \gamma=d\chi\) with \(\chi\) near 1,
and let \(T\) be the crossing time in \(t\). The graph extends
continuously to \(z=0\) by \(R_\diamond\), with
\[
 \begin{aligned}
 \mathcal R-R_\diamond&=O(|z|),\qquad
 D_z\mathcal R=O(1),\\
 \partial_p(\mathcal R-R_\diamond)&=o(1),\qquad
 \partial_\chi(\mathcal R-R_\diamond)=o(1).
 \end{aligned} \tag{9}
\]
The derivatives are partials in the indicated independent data,
off \(z=0\). The constants may depend on \(p_*\).
At \(z\ne0\) the graph is a defining graph for the positive
stable condition. We prove the estimate and specify the small
solutions in the next three sections.

### The boundary problem

Prescribe \(T\gg1,\ p\) small and
\(z=e^{-\chi T}v\) with \(|v|\) small. In time \(t\) the right
sides of (7) are multiplied by \(\chi\). Put
\[
 R_c=2\tanh(\chi(t-T)),\qquad H=\cosh(\chi T)/\cosh(\chi(t-T)),
 \qquad \rho=R-R_c .
\]
Impose \(\rho(T)=0\). Solve \(P\) forwards from \(P(0)=p\)
on the initial part and backwards from its decaying condition
on the terminal part. For an exact interpolation let \(\zeta\)
be a fixed smooth function equal to zero on \((-\infty,-1]\)
and one on \([1,\infty)\), and set
\[
 \begin{aligned}
 B&=6m\Phi_\gamma(f)-\rho^2/2,\qquad J_1=Z-\rho P/2,\\
 \rho(t)&=\int_T^t
       \frac{H(t)^2}{H(u)^2}\,\chi B(u)\,du,\\
 P(t)&=H(t)^{-1}\bigg[(1-\zeta(t-T))
               \left(p-\int_0^t \chi H J_1\right)
                +\zeta(t-T)\int_t^\infty \chi H J_1\bigg].
 \end{aligned} \tag{10}
\]
Use forward variation of constants for the mode with initial
\(z\) and the linear part \(M_c=M(R_c,0,0)\).
The omitted scalar condition is exactly
\[
                        E=p-\int_0^\infty \chi H J_1=0. \tag{11}
\]
At equality the two expressions for \(P\) coincide everywhere,
so (7) holds on the entire half-line.

We record the kernel bounds in detail. Let
\(B_1=e^{-\chi t},\ A=e^{-\chi T}\sqrt H\), for real \(\chi\).
Then
\[
 A\asymp e^{-\chi T/2}e^{-\chi|t-T|/2},\qquad A^2\lesssim B_1 .
\]
The kernel for \(\rho\) is bounded by \(4e^{-2\chi |t-u|}\)
on its segment. It maps \(B_1+A\) into a constant times that
weight. The forward part for \(P\) maps
\(B_1^2+A^2\) to \(O(B_1)\) up to \(T+1\), and the backward
part does so after \(T-1\). For example, up to \(T\),
\(H(t)\asymp e^{\chi t}\) and
\(\int_0^T H(B_1^2+A^2)\lesssim1\).
After \(T\) both weights in the source are \(O(B_1)\) and
the kernel decays backwards. A real derivative in \(T\) of each
kernel costs only a bounded factor, including the derivative of
the cutoff. The contribution of the moving lower limit in the
first integral is bounded by \(C e^{-2\chi|t-T|}|B(T)|\).

For the mode define
\[
 S(R)=\begin{pmatrix}1&0\\-5\gamma R/4&\omega\end{pmatrix},
 \qquad \omega^2=10m-25\gamma^2/4 .
\]
Conjugation by \(S(R_c)\) subtracting its logarithmic derivative
leaves, in time \(t\),
\[
   -\chi R_c I/4+\frac{\omega}{d}
                   \begin{pmatrix}0&1\\-1&0\end{pmatrix}
             +O(\gamma\,\operatorname{sech}^2(\chi(t-T))). \tag{12}
\]
Indeed the off-diagonal error is a constant times
\(\chi\gamma(4-R_c^2)\) and the moving matrix contributes
\(O(\gamma |R_c'|)\). These errors satisfy the same bounds
under a \(T\)-derivative at fixed \(t,\chi\). The mode kernel
therefore has bound \(C\sqrt{H(t)/H(u)}\), \(u\le t\), also
with this derivative. After removal of the two scalar and
rotation factors the error in the transfer from the identity
is \(O(\gamma)\) with the derivative, by Gronwall.

Here and below one may take \(|p|\le C_1\delta^2,\ |v|\le C_1\delta\)
for any fixed \(C_1\), with \(\delta>0\) sufficiently small.
In these ranges (10) and the mode integral have a unique small
solution with
\[
        |\rho|\lesssim\delta A+\delta^2 B_1,\qquad
        |P|\lesssim\delta^2 B_1,\qquad
        |\Gamma|\lesssim\delta A. \tag{13}
\]
For completeness, take sup norms with the displayed weights.
The source for the first integral is bounded by
\(C(|P|+|\Gamma|+|\rho|^2)\), that for the second by
\(C(|P|^2+|\Gamma|^2+|\rho P|)\).
In the mode integral
\(|M-M_c|\lesssim|\rho|+\gamma(|P|+|\Gamma|)\), with small
integral by (13). Thus one first bounds the mode by twice a
fixed multiple of the initial bound, then \(P\) using the
quadratic mode term, then \(\rho\). The other contributions are
absorbed by choosing \(\delta\) small. For differences in these
norms the bounds in the order \(\Gamma,P,\rho\) form a strictly
lower triangular matrix of bounded entries plus entries
\(O(\delta)\). The nonlinear dependence on \(R\) in \(f,V\)
has small coefficient because they vanish at \(P=\Gamma=0\).
Rescale the consecutive norms by \(1,\epsilon,\epsilon^2\)
for small fixed \(\epsilon\) and then decrease \(\delta\);
this is a contraction. The estimates hold also after one
\(T\)-derivative at fixed \(p,v,\chi\), by the kernel bounds and
differentiation of this contraction. For the moving lower limit
one can use difference quotients in (10) with the fixed
continuous integrand at the base point, and then invert the
contractive linearization. The same bounds hold in the scaled
variables \(p/\delta^2,v/\delta\) by uniform analytic dependence.

### The scalar residual and the time derivative

One consequence of (12)–(13) is
\[
 \frac{\Gamma(t)}{A(t)}
 = S(R_c(t))\,\operatorname{Rot}_{\omega t/d}\,
                 S(R_c(0))^{-1}v + O((\gamma+\delta)|v|) , \tag{14}
\]
where the rotation is clockwise. The estimate holds uniformly
in time and with one \(T\)-derivative and with scaled \(v\)
derivatives, using \(O((\gamma+\delta)\delta)\) for the latter.
This follows by integrating the perturbation in (12) and the
difference \(M-M_c\) as above. In particular the rapid phase
in (14) does not depend on \(T\).

By (8), (13) and \(\int H(B_1^2+A^2)\lesssim1\), the residual
in (11) satisfies
\[
 E=p-\frac{3}{4\Omega^2}|v|_\Omega^2
        +O((\gamma+\delta+e^{-cT})\delta^2),\qquad c>0. \tag{15}
\]
This includes first derivatives at fixed \(T\) in the scaled
\(v,p\) and at fixed scaled \(v,p\) in \(T\).
Indeed \(S(R_c)=\operatorname{diag}(1,\Omega)+O(\gamma)\).
The square of the rotating second component in (14) averages
to \(\Omega^2|v|_\Omega^2/2\), with oscillatory integrals
\(O(d|v|^2)\) against
\(\chi H A^2=\chi e^{-2\chi T}H^2\).
This weight and its \(T\)-derivative have uniformly bounded
integrals and total variations, giving the estimate by integration
by parts at frequency \(2\omega/d\). Its integral is
\(1/2+O(e^{-cT})\) also with the error differentiated.
The term \(\int\chi H\rho P\) is \(O(\delta^3)\) by
\(2AB_1\le A^2+B_1^2\). This proves (15).

## 4. Inverting the graph and bounding its derivatives

Write \(R_i(p,v,T,\chi)\) for the computed initial \(R\) in
(10), including when (11) has not yet been imposed. For
\(p_*>0\) fixed sufficiently small set \(\delta=\sqrt{p_*}\)
and take \(p\) between \(p_*/2\) and \(2p_*\).
For prescribed \(z\ne0\) small and \(v=e^{\chi T}z\), (15) has
exactly one zero in a range
\[
               c_1\delta\le |v|_\Omega\le C_1\delta, \tag{16}
\]
where the constants can be made sufficiently small and sufficiently
large respectively **before** choosing \(\delta\). Indeed its
values on the two faces have opposite signs. The derivative in
\(T\) along \(v=e^{\chi T}z\) is strictly negative with magnitude
bounded below by a fixed multiple of \(\delta^2\), since the main
derivative is \(-3\chi|v|_\Omega^2/(2\Omega^2)\).
Here \(T\to\infty\) as \(z\to0\) in (16), and we take \(\gamma\)
small after fixing \(\delta\).

Two comparison bounds for the off-shell solution give the
\(R\) derivatives in (9):
\[
 \begin{split}
   R_i-R_\diamond&=O(e^{-\chi T})
       &&\text{with first derivatives in }T,p,v,\\
   \partial_\chi(R_i-R_\diamond)&=O((1+T)e^{-\chi T}),
        &\qquad& \partial_\chi E=O(1+T).
 \end{split} \tag{17}
\]
The constants may now depend on \(\delta\), and all parameters
other than the differentiating one are held fixed.

For the first line compare on \([0,T-1]\) with the stable
solution in \(\Gamma=0\) having the same initial \(p\).
Both obey (7) there. The terminal difference of \(R\) is bounded
and the initial difference of \(P\) is zero. The forcing
\(\Gamma=O(e^{-\chi T}e^{\chi t/2})\).
For the differences use weight
\(w=e^{-\chi T}e^{3\chi t/2}\).
The backward kernel in \(R\) is bounded by \(C e^{-2\chi(u-t)}\)
for \(t\le u\), using \(R_c=-2+O(e^{-2\chi(T-t)})\) there and
integrability of the perturbations. The forward kernel in \(P\)
has bound \(C e^{-\chi(t-u)}\) for \(u\le t\). One may take
the diagonal coefficients to be \(-\chi(R+R_{\rm ref})/2\)
and \(\chi R/2\), respectively. Both kernels preserve the weight
up to a constant. The bounded terminal datum contributes at most
\(C e^{-2\chi(T-1-t)}\lesssim w(t)\). The remaining linearized
coefficients from \(P\) to \(R\) are bounded, those from \(R\)
to \(P\) are small and the diagonal remainders are small by (7),
(13) and the vanishing of \(f,V\) at \(P=\Gamma=0\).
As in the contraction argument this bounds both differences by
\(C w(t)\). The same proof works for the variational equations
in \(T\): the forcing from \(\partial_T\Gamma\) satisfies the
same bound, and \(\partial_T R\) at the base time \(T-1\) is
bounded at fixed evaluation time by the derivative estimate
after (13) and \(\partial_T R_c=O(1)\). For \(p,v\) use Cauchy
estimates on small complex neighborhoods of these parameters,
where the comparison is unchanged. Evaluation at zero proves
the first line of (17).

Here are details ensuring the second line, in particular for
\(T\) arbitrarily large compared with \(1/d\). Take a complex
disk \(|\chi-\chi_0|<c_2/(1+T)\) about the real base parameter
with \(c_2\) small, keeping the time \(t\) and the crossing time
\(T\) real. For the scalar kernels and \(H\) the estimates hold
in absolute value with \(\operatorname{Re}\chi\) in the
exponents, using the exponential formulas for \(\cosh\) and
the bounded imaginary change near \(t=T\). For the mode
\[
 |\operatorname{Im}(\omega(d\chi)/d)|\lesssim d c_2/(1+T).
\]
Consequently its kernel on \(u\le t\) satisfies the former bound
with the additional factor \(C e^{\kappa(t-u)}\),
\(\kappa=C_2 d c_2/(1+T)\) for a fixed \(C_2\). This follows
from (12) by variation of constants, retaining this exponential
in the forward convolution. Use the former real weights with
\(\operatorname{Re}\chi\), replacing \(A\) by \(A e^{\kappa t}\)
and \(B_1\) by \(B_1 e^{2\kappa t}\).
These are comparable to the old weights through \(T+1\).
On the remaining half-line the slightly slower decay preserves
all the kernel and integral bounds, since \(2\kappa\) is small
and \(\kappa T\) bounded. Thus the same uniform holomorphic
contraction and the comparison on \([0,T-1]\) apply there.
The integrals in (11) are uniformly bounded and
\(e^{-(\operatorname{Re}\chi)T}\lesssim e^{-\chi_0 T}\).
Cauchy estimates prove the second line of (17).

At the zero of (11) the lower bound for the \(T\) derivative
along \(v=e^{\chi T}z\) now gives
\[
 |T_z|\lesssim e^{\chi T},\qquad |T_p|\lesssim1,\qquad
 |T_\chi|\lesssim 1+T .
\]
Substitution in (17) gives exactly (9). Here (16) identifies
\(e^{-\chi T}\) with \(|z|\) up to constant factors.
All estimates are local at positive \(d\), and uniform as
\(d\to0\) with the indicated choice of \(p_*\).

## 5. Which incoming orbits the graph covers

We check the needed uniform inclusion. Suppose scaled first ends
of positive limiting half-lines tend to \(D\). Use a fixed large
cut \(s=B/d\) as in section 2, initially at \(\chi=1\) or along
\(\chi\to1\). In the forward direction the limiting cut values
are close to \((-2,0,0)\) and the limiting \(P\) is
\[
 p_*=u_D'(B)>0,\qquad u_D(t)=-(15/2)\operatorname{sech}^2(t/2).
\]
We may take \(B\) as large as needed. By the finite-time limit
and (2) there is a crossing of \(R=0\) at a time \(T\to\infty\)
from this cut and the solution stays uniformly small in
\((R-R_c,P,\Gamma)\). To justify this, at large fixed times the
limiting \(D\) solution approaches \(-2\), whereas the eventual
state on each half-line is \(+2\). Deep crossings are upwards
with derivatives tending to 2 by (2), so there is just one such
crossing. Translates at the crossing tend to the hyperbolic tangent
in (2). Further deep translates before and after it, with distances
from the crossing tending to infinity, can only tend to \(-2\)
and \(+2\), respectively. At bounded times from the cut smallness
follows from the limiting \(D\) orbit by the large choice of \(B\).
This proves the assertion by contradiction along sequences.

We verify that any such solution uses (16) and the weighted
contraction above. Denote its central mode magnitude by
\(a_c=|\Gamma(T)|_\Omega\). With the uniform smallness just
proved, (12) and a perturbation estimate give
\[
                |\Gamma(t)|\lesssim a_c e^{-c|t-T|}
\]
for fixed \(c>0\), by solving backwards before \(T\) and forwards
afterwards. Indeed the unperturbed kernels in those directions
are bounded by \(C e^{-\chi |t-u|/2}\) and the coefficient error
is uniformly small. The forward \(P\) integral up to \(T\)
and the backward one after it now give
\(\int |P|\lesssim p+a_c^2\), using the exponential kernels
and absorbing small multiples of \(|P|\) from the source.
The first line for \(\rho\) in (10) gives
\(\int|\rho|\lesssim p+a_c\). These integral estimates can
first be used on truncated intervals. At the far endpoint the
bounded \(P\) contributes a backward decaying term with integral
bounded by a constant times its endpoint value, which tends
to zero.

The perturbation in the rotating propagator now has small
integral. Thus
\[
  |\Gamma(t)|\asymp |z|\sqrt{H(t)},\quad
  a_c\asymp |z| e^{\chi T/2},\quad
  H_R(t):=\exp\!\left(-\tfrac12\int_0^t\chi R\right)\asymp H(t).
\]
Integration of the exact \(P\) equation gives
\[
                    p=\int_0^\infty\chi H_R Z .
\]
On \([T,T+1]\) the backward integral for \(P\) gives
\(|P|\lesssim a_c^2\) by the decaying mode bound and absorption
of the small quadratic \(P\) term. On this unit interval
\(\int Z\gtrsim a_c^2\), by (8) and the rotating linear equation.
Explicitly after removal of the scalar factor and constant
rotation in (12), the normalized central vector has norm bounded
above and below and differs from its initial vector by a uniformly
small amount. Its rotating second component has squared integral
bounded below, since the frequency tends to infinity. This bound
persists under the small errors in (8). Since \(Z\ge0\), it
follows that \(p\gtrsim e^{\chi T}a_c^2\), hence
\[
                            |z| e^{\chi T}\lesssim \sqrt p .
\]
In the other direction \(H_R P\) decreases from \(p\) to zero,
so up to \(T\), \(0\le P\lesssim p B_1\).
After \(T\), the backward equation and the improved mode bound
give \(|P|\lesssim a_c^2 e^{-\chi(t-T)}\lesssim p B_1\).
For example the terminal integral against the exponential kernel
preserves that weight, with the small \(|P|^2\) coefficient
absorbed by iteration from the bounded solution. This gives (13)
also for \(\rho\) by (10). The constants here are absolute for a
sufficiently small initial state box. The contraction balls can
therefore be chosen large enough to include these solutions.
Equation (15) then gives the lower bound in (16).

This proves that every candidate of the indicated type is
captured. Conversely when (11) is solved the graph gives a true
solution of (7) decaying to the positive equilibrium by (13).
For each fixed positive \(\gamma\) and \(z\ne0\) it lies on the
same local stable hypersurface as in (6). To see the local
defining property, choose a later cut in the positive tail of
the given orbit. For nearby graph data the continuation to that
cut is close and the remaining tail stays in the stable graph
neighborhood by (13) and continuity of \(T\). The flow to the cut
is a diffeomorphism onto its image. Hence the pulled-back stable
hypersurface contains the constructed graph, which is itself a
smooth hypersurface in the incoming coordinates
\((R,p,z,\gamma)\). Their defining differentials are therefore
proportional with nonzero factor. When \(z=0\) we use the
adjoined affine curve \(R_\diamond\). Near the specified cut
with \(p>0\), an affine trajectory cannot give a positive stable
half-line. Indeed such a half-line extends to \(x=\infty\) with
bounded warp, hence an affine warp would be constant and \(p=0\).

## 6. The projected derivative near \(D\)

Use the incoming data \(R_i^{\rm ax},P_i^{\rm ax},\Gamma_i^{\rm ax}\)
from the first-axis germ at \(B/d\) in the forward direction.
Every candidate near \(D\) satisfies
\[
       R_i^{\rm ax}-
       \mathcal R(P_i^{\rm ax},\Gamma_i^{\rm ax},d\chi)=0, \tag{18}
\]
including the affine double end at \(\Gamma_i^{\rm ax}=0\).
The stable curve at this zero mode is exactly the affine orbit
from [the terminal calculation](NEAR_EXTREMAL.md#2-the-terminal-surface-at-fixed-time-from-an-axis).
By (5), at the limiting \(D\) one has
\(\partial_\chi\mu\to10,\ \partial_\chi\nu\to0\) whenever
\(\chi\to1\).

We spell out the derivative of the cut data. On the computed
rays the formulas for \(\mu,\nu\) are smooth functions of \(\chi\)
with uniform bounds on fixed small complex neighborhoods, by (3).
The fixed physical cut has scaled time \(B\chi\). By the
[finite cut estimates](EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime)
used in section 2 the limits of \(R_i^{\rm ax},P_i^{\rm ax}\)
are the values of the limiting incoming orbit at \(B\chi\)
with the chosen \(\mu,\nu\), through one derivative. For the
mode, take a convergent subsequence of cut phases. Its limiting
amplitude is a smooth factor times \(\nu\) by the
[divided mode calculation](NEAR_EXTREMAL_LIMIT.md#the-transported-mode-at-a-fixed-positive-time).
Here the leading phase \(\Omega B/d\) is independent of \(\chi\),
and the holomorphic bounds give the same first derivative
convergence. Thus \(\Gamma_i^{\rm ax}\) and its \(\chi\) derivative
both tend to zero at \(\chi\to1\).

For the slow derivatives use the terminal calculation, reversing
its signs since the cut is inward. At \(D\) the \(\mu\) derivative
of the limiting \(R\) has magnitude comparable with \(e^{2B}\)
and fixed sign for large \(B\), and that of \(P\) is \(O(e^B)\).
The \(\nu\) derivatives are zero. The extra derivative from \(B\chi\)
is \(O(B e^{-B})\) for both, by the explicit \(D\) orbit.
Consequently the derivative in (18) has a nonzero fixed sign
along every sequence \(\chi\to1\) with nonzero cut mode.
In fact by (9) the differentiated graph contributes only
\(O(e^B)+o(1)\), since the derivative of \(R_\diamond\) in
\(p\) is uniformly bounded near zero, its explicit \(\chi\)
derivative is \(O(d)\), and the \(z\) derivative term tends to
zero for fixed \(B\). Choose \(B\) large once before the sequence
limit.

There cannot be two candidates near \(D\) on one of these rays.
Otherwise take their intervening \(\chi\)-interval, shrinking
to 1 by section 1. The graph is defined along it for large
indices by (9) and the preceding limits. The left side of (18)
is continuous, with derivative of the indicated strict sign away
from a zero cut mode. There is at most one parameter with zero
cut mode by the affine-ray formula (3) of
[ADS_RAYS.md](ADS_RAYS.md#4-the-two-signs-on-a-ray).
Thus (18) is strictly monotone even across that parameter.
This contradicts the two zeros. At a positive half-line candidate
its radial derivative is nonzero, giving a simple zero of the
restricted stable test by section 5. At the affine double end
the contribution is already one by
[the negative-exit test](ADS_RAY_LIMITS.md#4-the-terminal-phase-on-the-negative-exit).

## 7. Conclusion

If rays with eventual counts other than one approached the
critical pair, take a subsequence of their candidates as in
section 1. The limiting point is on (1), and all candidates on
each ray have the same limiting scaled data. Away from \(D\),
section 2 gives one candidate of multiplicity one. At \(D\)
section 6 gives a single candidate and again a single contribution.
Both alternatives contradict the assumed counts. The all-ray
degree and regularity conclusions now give the claimed component
and projection statements.
