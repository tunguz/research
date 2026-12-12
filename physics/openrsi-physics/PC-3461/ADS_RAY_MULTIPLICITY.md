# Arbitrarily many hits on a shooting ray

The [all-ray degree](ADS_RAYS.md) and
[fixed-ray stabilization](ADS_RAY_LIMITS.md) leave a question about
injectivity. Can the two first-axis ratios parametrize a whole
ordered sheet of given order? The answer is **no**. Even on the
component containing the affine resonances the number of profiles
on a ray can grow at least linearly in the order.

Use the ordered, unit first-slope conventions of the cited notes.
Write \(L=P(0)/G(0),\ J=K/(G(0)P(0)^2)\) and \(g=G(0)\).
Thus \(K=g^3L^2J\). We use \(p\) for the velocity of
[the fixed-band analysis](FIXED_K_TAIL.md), and write
\[
 K_*=32/729,\quad K=8m^3(1-m)^2(1-2m),\quad
 1/3<m<1/2,\quad \gamma=\sqrt{3m-1},\quad
 \omega=\tfrac12\sqrt{25-35m},\quad
 e_n(K)=\exp\left(-\frac{\pi(n+1)\gamma}{2\omega}\right).
\]
For the affine double end at this \(K\), put
\[
 g_d=1-2m,\quad P_d=(1-m)^2,\qquad
 L_d=\frac{(1-m)^2}{1-2m},\qquad J_d=\frac{8m^3}{(1-m)^2}.
\]

**Theorem.** Fix any \(K_0\in(0,K_*)\). There are constants
\(c>0,\ C<\infty\) such that, for each sufficiently large \(n\),
the ray
\[
 \boxed{\displaystyle L=L_d(K_0)\exp(-3c\,e_n(K_0)),\qquad
        J=J_d(K_0)\exp(3c\,e_n(K_0))}
                                                        \tag{1}
\]
has at least \(n-C\) distinct non-affine order-\(n\) profiles on
the component \(C_n\) of [the ray theorem](ADS_RAYS.md). All the
profiles found this way have the same first mode sign \(W(0)<0\).
They can be taken with \(|K-K_0|\le e_n(K_0)\), and their values
of \(K\) are pairwise distinct. There are open sets of rays with
this multiplicity bound. Changing the sign of \(c\) in (1) gives
the same assertion with \(W(0)>0\).

The rays **depend on the order**. This is consistent with
eventual regularity on each individual ray, including
[the uniqueness region near the critical ray](ADS_RAY_CRITICAL.md).
It gives no additional connected components or extra fixed-\(K\)
profiles at prescribed slope ratio. One may take \(K_0\) arbitrarily
close to the upper bound, where the order spaces over a strip are
already known to be [disks](NEAR_EXTREMAL.md). By restricting to
the interior of such a strip, multiplicity occurs even there.

We prove this through a periodic dependence on the central mode
phase. The key nonconstancy is an exact scattering fact at the
central limiting trajectory. A second essential point is to
control the two-dimensional projection while \(K\) varies.

## 1. Central phase as a free parameter

Use a compact angular interval \(I\) inside \((0,K_*)\), containing
\(K_0\) in its interior. We may extend it to a fixed level in the
[near-extremal disk range](NEAR_EXTREMAL.md). Unless indicated
otherwise, estimates allow \(K\in I\).
Use the two long sides of [FIXED_K_TAIL.md](FIXED_K_TAIL.md)
with central \(r=0\), \(q=\sqrt Q=1\) there. The two directions
are outward. Set \(e_\theta=(\cos\theta,-\sin\theta)\) and
take the two central vectors \(\Gamma=\delta e_{-\theta}\)
on the left and \(\Gamma=\delta e_\theta\) on the right,
where \(\delta>0\). Write \(T_L,T_R\) for the times in
\(ds=dx/q\), measured outwards to the fixed outer sections.
Use the notation \(k_L,k_R\) here for the **lifted angle
integers**, not the slopes. The order is \(n=k_L+k_R-1\).
Use common continuous lifts and sections on \(I\), with
\(\theta\) in any prescribed compact interval. Such choices
can be made by taking small common cuts near the limiting
states on the compact interval, and using continuous linear
rotation bases and angle lifts over an interval.

For clarity we give the consequence of the matching estimates
when \(\theta\) is free. For any \(k_L,k_R\) sufficiently large
there is a continuous family of solutions in \(K,\theta\) with
\[
 \begin{aligned}
 \omega T_L&=k_L\pi-\psi(-\theta)+o(1),&
 \omega T_R&=k_R\pi-\psi(\theta)+o(1),\\
 \delta^2&=\frac{A_0(e^{-\gamma T_L}+e^{-\gamma T_R})}
                 {I(\theta)+I(-\theta)}(1+o(1)).             \tag{2}
 \end{aligned}
\]
Here \(A_0>0\), \(I(\theta)>0\) is a positive quadratic form
on \(e_\theta\), and \(\psi(\theta+\pi)=\psi(\theta)+\pi\).
We suppress the dependence on \(K\), and distinguish \(I(\theta)\)
from the compact interval by its argument. The errors tend to zero
uniformly as \(\min(k_L,k_R)\to\infty\).

Indeed take the leading times in the first line of (2) as
\(T_i^0\), set \(E^2=e^{-\gamma T_L^0}+e^{-\gamma T_R^0}\),
and solve in \(T_i=T_i^0+u_i,\ \delta=Ez\).
Equations (10)–(12), (14) of
[the two-sided proof](FIXED_K_TAIL.md#5-the-two-sided-matching-equations)
give the two angle residuals \(\omega u_i+o(1)\) and the
central velocity sum divided by \(E^2\),
\[
 z^2[I(\theta)+I(-\theta)]-
          A_0\sum_i a_i e^{-\gamma u_i}+o(1),\qquad
    a_i=e^{-\gamma T_i^0}/E^2,\qquad a_L+a_R=1.
\]
These are \(C^1\) errors in the three solved variables on
bounded sets with \(z\) bounded away from zero. Setting the
errors to zero gives a uniformly nonsingular triangular system
at \(u_i=0,\ z^2=A_0/(I(\theta)+I(-\theta))\), also if one
weight tends to zero. The uniform inverse argument gives actual
solutions and local uniqueness near these values. The solutions
therefore fit together continuously in the free parameters.
The matched profiles are non-affine since \(\delta>0\).
For \(K\) in the interior of \(I\) the same construction gives
local analytic charts at each fixed pair of large integers, by
the analytic finite-time equations and the invertible derivatives.

Each profile here lies in \(C_n\). Vary \(K\) on \(I\) holding
the lifted angle integers and the central angle fixed. At the
chosen upper level of \(I\), for all sufficiently large orders
the fiber is the single circle containing the affine resonances
by [the near-extremal theorem](NEAR_EXTREMAL.md) and \(K_n\to K_*\).
Thus this path connects the profile to that component.

There is no repetition among the profiles described this way
when \(\theta\) varies over an interval of length \(2\pi\) with
the endpoints omitted and the integers vary with fixed sum.
To justify the central choice, on fixed central intervals the
trajectory is uniformly close to
\(r=2\gamma\tanh(\gamma s)\) with \(C^1\) convergence of \(r\).
At times tending to infinity from the crossing and from both
outer sections the outward \(r\)'s tend to \(2\gamma>0\) by
the estimates (9) of the tail proof. The bounded pieces from
the sections to the axes have uniformly bounded length. Thus
two possible central choices with both pairs of times diverging
would have to be bounded distance apart, and then coincide by
the simple crossing and the limiting trajectory. This proves
uniqueness for all sufficiently large minimum integers by
contradiction. The central nonzero vector now fixes \(\theta\)
modulo \(2\pi\), and the two angle lifts fix the integers.

## 2. The first mode amplitude

Let \(\lambda_L=G_{xx}(0)\) in the unit inward slope **at the
first axis**, with the analogous right convention. We use the
regime
\[
              k_R\longrightarrow\infty,\qquad
              k_L-k_R\longrightarrow\infty. \tag{3}
\]
Thus \(T_L-T_R\to+\infty\). All estimates below in this regime
are uniform in the stated compact parameters.

At the left outer section the regular end graph of
[FIXED_K_TAIL.md](FIXED_K_TAIL.md#the-end-surface) has
\(\Gamma=\lambda_L(b_e+o(1))\), with \(b_e\ne0\) at the
affine limiting section. The last line of (10) in the same
proof, after applying \(D_e^{-1}\) and taking norms, gives
\[
 |\lambda_L|=(1+o(1))\,
 \delta e^{-\gamma T_L/2}
          \frac{|D_c e_{-\theta}|}{|D_e^{-1}b_e|}.
\]
Here \(D_c,D_e\) are the central and end matrices of that proof,
both invertible. Since \(\operatorname{sgn}\lambda_L=(-1)^{k_L}\),
(2) yields
\[
 \frac{\lambda_L}{e_n(K)}=(-1)^{k_L}\big(M_K(\theta)+o(1)\big),\qquad
 M_K(\theta)=
 \frac{\sqrt{A_0}\,|D_c e_{-\theta}|}
      {|D_e^{-1}b_e|\sqrt{I(\theta)+I(-\theta)}}
   \exp\!\left(\frac{\gamma}{2\omega}
             [\psi(\theta)+\psi(-\theta)]\right). \tag{4}
\]
In particular \(M_K\) is positive, continuous in \(K,\theta\)
and \(\pi\)-periodic in \(\theta\). Notice that
\[
             \frac{M_K(\theta)}{M_K(-\theta)}
                        =\frac{|D_c e_{-\theta}|}{|D_c e_\theta|}.
                                                               \tag{5}
\]

## 3. Nonzero reflection in the central linear equation

We show that the columns of \(D_c\) are **not orthogonal**.
This makes the ratio in (5) different from one at
\(\theta=\pi/4\). The argument is for every \(0<K<K_*\).

On the central trajectory \(r_c=2\gamma\tanh(\gamma s)\),
the linearized mode at \(\Delta p=0\) has \(\Delta U=0\)
and \(X=\Delta F\) solves
\[
 X_{ss}+\gamma\tanh(\gamma s) X_s+(6-8m)X=0 .
\]
These assertions follow from (1) and the energy coordinates
in [the central calculation](FIXED_K_TAIL.md#one-long-side-or-two).
At \(s=0\), its two mode entries are
\[
           -(6-8m)X,\qquad -(6-8m+2\gamma^2)X_s .
\]
Thus the coordinate vectors of the mode at the crossing correspond
to nonzero multiples of the even and odd solutions of this scalar
equation. Write \(t=\gamma s,\ k=\omega/\gamma\), and
\(Y=(\cosh t)^{1/2}X\). Then
\[
                 Y_{tt}+\left(k^2-\tfrac14
                         \operatorname{sech}^2t\right)Y=0. \tag{6}
\]
The transfer of \((Y,Y_t/k)\) to \(+\infty\) after removal
of the clockwise rotation of angle \(kt\) exists and is
invertible, since the perturbation of the free equation
is integrable.

Orthogonality of the two columns of \(D_c\) would give
orthogonality of these two real free-amplitude vectors.
Here are details concerning the metric in this statement.
The map from \((X,X_s)\) to the linear mode entries converges
to a fixed invertible matrix at \(+\infty\) by the coordinate
determinant of the central calculation. The map from
\((Y,Y_t/k)\) to \(e^{\gamma s/2}(X,X_s)\) tends to the
invertible matrix
\(\sqrt2\left(\begin{smallmatrix}1&0\\-\gamma/2&\omega\end{smallmatrix}\right)\).
After also applying the constant \(S^{-1}\) in the definition
of \(D_c\), denote the product of these limiting matrices by
\(B\). The limit
\(R_{-kt} B R_{kt}\) must exist since the two transfers exist
and are invertible. Here \(R\) denotes clockwise rotation.
By periodicity this expression is constant, so \(B\) commutes
with rotations and is a scalar times an orthogonal matrix.
This proves the claimed implication.

Suppose now that orthogonality held. By rescaling the even and
odd solutions of (6) separately, they would have asymptotics
\(\cos(kt+\alpha)\) and \(\sin(kt+\alpha)\) at \(+\infty\)
up to vanishing errors. By parity the corresponding asymptotics
at \(-\infty\) would be \(\cos(kt-\alpha)\) and
\(\sin(kt-\alpha)\). The even solution plus \(i\) times the
odd solution would therefore be a single traveling wave at
both ends.

For an elementary exclusion set \(z=(1-\tanh t)/2\).
Equation (6) becomes
\[
  4z^2(1-z)^2 Y_{zz}+4z(1-z)(1-2z)Y_z+
                        [k^2-z(1-z)]Y=0 . \tag{7}
\]
Its only singularities on the Riemann sphere are \(0,1,\infty\),
all regular. The exponents at each finite singularity are
\(\pm ik/2\). At infinity the indicial polynomial on \(z^\lambda\)
is \((2\lambda+1)^2\), so the exponent in \(1/z\) is \(1/2\)
twice. In particular the two eigenvalues for analytic continuation
around infinity are both \(-1\), also if a logarithmic term is
present. This follows directly by continuing the local Frobenius
basis once around the singularity.

A single traveling wave on the real interval at either finite
end is a multiple of one Frobenius solution there, because
\(e^{ikt}=((1-z)/z)^{ik/2}\) and the other independent
oscillation cannot be part of a vanishing error. Continuing
from an interior base point along the interval to the two
punctures and around them, the proposed common wave would be
an eigenvector for both loops. Both eigenvalues are strictly
positive real numbers \(e^{\pm\pi k}\). The inverse product
of the two loops is a loop about infinity up to conjugacy,
so the latter would have a positive eigenvalue. This contradicts
the exponents at infinity. Consequently (5) does give different
values at \(\theta=\pi/4\) and \(-\pi/4\).

## 4. The other axis coordinate is smaller to first order

We must keep both ratios fixed, so (4) alone would be
insufficient. Use the following invertible log coordinates
on the space of rays:
\[
 X=U_L-\log K=-\log(LJ),\qquad
 H=-\tfrac12\log P(0)+\tfrac16\log K=\tfrac16\log(J/L).
\]
Here \(U_L=\log(g^2P(0))\). Let \(X_d,H_d\) denote their values
at \((L_d,J_d)\). In particular
\[
         X_d=\log\frac{1-2m}{8m^3},\qquad
                       X_d'(K)>0,                        \tag{8}
\]
since \(K\) decreases strictly with \(m\) in the stated range.
At fixed \(K\) the unit-slope jet formula
\(\lambda_L=K/(2gP(0))-2(1-g)(P(0)-g)\) has
\[
 c_d(K):=\partial_H\lambda_L\big|_{X,K;\ {\rm double\ end}}
        =2(P_d-g_d)+2(1-g_d)(2P_d+g_d)>0 . \tag{9}
\]
We claim that for the matched profiles of (3),
\[
     X-X_d(K)=o(|\lambda_L|),\qquad
     H-H_d(K)=\lambda_L/c_d(K)+o(|\lambda_L|).              \tag{10}
\]

For the proof consider arbitrary first-axis perturbations at
fixed \(K\) of the affine double end. Use the incoming orientation
and time \(s\) from that axis. The reference is
\(Q=x(1-\gamma^2x)^2,\ G=g_d+\gamma^4 x\).
The estimates for departure from the negative equilibrium in
[ADS_RAY_LIMITS.md, Section 3](ADS_RAY_LIMITS.md#3-crossing-the-affine-double-end-curve)
apply with \(\eta\) the norm of the perturbation in \((X,H)\)
and a separately specified unit direction. In detail, at a
fixed large time \(s_0\), the state perturbations and the mode
are \(O(\eta)\) by analytic dependence. With \(t=s-s_0\) the
bounds (9)–(10) of that proof then apply verbatim, since the
parameter difference in the vector field here is zero. No lower
bound on the initial mode is needed for these estimates. The
constants are uniform on \(I\) and the unit directions.

For the linear variation in the specified direction let
\(a=\lim e^{-2\gamma t}\dot r\). The calculation of the
fast coefficient in the cited proof gives
\[
 e^{-\gamma t}\dot p\to a p_0/(4\gamma),\qquad
 e^{-\gamma t}\dot U\to a p_0/(4\gamma^2),
 \qquad q_0=\lim e^{\gamma t}q,\quad p_0=\lim e^{\gamma t}p ,
\]
with \(q_0,p_0>0\). At **fixed \(K\)** the
[variation flux](ADS_VARIATION.md#pointwise-first-variation)
is constant, with value \(-\dot U_L\) at the unit-slope axis.
Taking its limit at infinity as in that calculation therefore gives
\[
                        q_0 a p_0/\gamma=-\dot X . \tag{11}
\]
Thus a direction with \(\dot X\ne0\) has a nonzero fast coefficient.
In particular, for perturbations tending to zero whose directions
converge to such a direction and whose \(K\)'s converge inside
the band, at time
\[
              t_\eta=(2\gamma)^{-1}\log(\delta_0/\eta)
\]
with \(\delta_0>0\) sufficiently small, \(r\) cannot tend to
\(-2\gamma\). To see the uniform assertion directly, the quotient
\(e^{-2\gamma t}(r-r_{\rm ref})/\eta\) converges on fixed
intervals to the linearized one. From the departure estimate its
derivative is \(O(e^{-\gamma t}+\eta e^{2\gamma t})\).
Integration from a large fixed time to \(t_\eta\) thus leaves
only an \(O(\delta_0)\) error from the limiting coefficient,
besides an arbitrarily small fixed-time tail. This proves the
assertion by (11).

Return to the matched profiles. Their first-axis perturbations
tend to zero by (2) and the terminal surface estimates. From
smoothness of the jet expression and (4) we have
\(\eta\gtrsim|\lambda_L|\gtrsim e_n(K)\). Thus
\[
            t_\eta\le (T_L+T_R)/4+O(1)\le T_L/2+O(1)
\]
in (3). It tends to infinity and remains at diverging distance
from the crossing. Hence at this time \(r\) in the incoming
orientation tends to \(-2\gamma\), by the long-wing estimates
used in section 1. The contradiction with (11) shows that
every limiting unit perturbation direction has \(\dot X=0\).
It follows that \(X-X_d=o(\eta)\) and
\(|H-H_d|\sim\eta\) for the Euclidean norm in these coordinates.
Taylor expansion using (9) proves (10).

## 5. Intersections and their count

Write \(e=e_n(K_0)\). Use
\[
             K=K_0+s e,\qquad |s|\le1 .
\]
There is no leading phase change from the required adjustment
of \(K\). Indeed \(e_n(K)/e\to1\) uniformly because the change
of its logarithm is \(O(ne)\). From (4) and (8)–(10), in the
regime (3) we have uniform convergence
\[
 \begin{aligned}
   (X-X_d(K_0))/e
       &=s X_d'(K_0)+o(1),\\
   (H-H_d(K_0))/e
       &=s H_d'(K_0)+(-1)^{k_L}B(\theta)+o(1),\qquad
        B(\theta)=M_{K_0}(\theta)/c_d(K_0).
 \end{aligned} \tag{12}
\]
The positive \(\pi\)-periodic function \(B\) takes distinct
values at the consecutive points \(-\pi/4,\ \pi/4\), and repeats
these alternately at \(3\pi/4,5\pi/4,7\pi/4\).
Choose \(c>0\) strictly between the two values, and let
\(0<s_0\le1\) be so small that
\(|s_0 H_d'(K_0)|\) is less than one third of the smaller
distance of those values from \(c\).

First take \(k_L\) even. The ray (1) has target
\(X=X_d(K_0),\ H=H_d(K_0)+ce\).
On each of the four rectangles consisting of
\(-s_0\le s\le s_0\) and the interval between two successive
points of the above list, the two target residuals in (12)
have strict opposite signs on their corresponding pairs of
faces, for sufficiently large integers as in (3).
Hence each rectangle has an interior zero. For example, change
the sign of a residual if needed to make it negative on the
lower and positive on the upper face. Subtract the resulting
residual vector from the input and project coordinatewise back
onto the rectangle. Brouwer's fixed point theorem gives a
fixed point, which by strict signs lies in the interior and
is a zero. The signs persist for small changes of the target.

All estimates used here have uniform errors tending to zero
as \(\min(k_R,k_L-k_R)\to\infty\). Thus one fixed integer \(M\)
suffices for the four rectangles whenever
\[
                 k_R\ge M,\qquad k_L-k_R\ge M.
\]
Otherwise there would be a sequence with this minimum tending
to infinity contradicting (12) or the distinctness assertion
of section 1. At fixed \(n\) there are
\[
             \frac{n+1}{4}+O_M(1)
\]
even \(k_L\) with \((n+1+M)/2\le k_L\le n+1-M\). Each contributes
four distinct zeros, all with \(\lambda_L>0\) and therefore
\(W(0)<0\). This proves the lower bound \(n-C\).
Taking odd \(k_L\) and the target with \(-c\) gives the second
sign. The open-target assertion follows by intersecting the
finitely many face-sign neighborhoods at each \(n\).
Finally if two hits on a ray gave the same \(K\), then
\(g^3L^2J=K\) would give the same \(g\) and hence the same
initial data, contrary to uniqueness of the regular germ and
the distinctness just proved.

### Consequence for critical points of projection

In each of the two signs there must also be critical points
of projection to the ratios tending to the double-end ray
as \(n\to\infty\). Here is a direct argument on the same
two-sided charts. Use one eligible pair of integers at every
large \(n\), for example with \(k_L\) of the chosen parity
nearest \(3(n+1)/4\). If the projection were regular throughout
the closed strip of rectangles just used, the Jacobian of the
map from \((s,\theta)\) to the two scaled target residuals
would have constant nonzero sign. Indeed \((K,\theta)\) are
local coordinates there by section 1, with inverse from the
unique simple central crossing and the actual central vector.
The degree at zero on each rectangle would then have this
same sign, since every rectangle has an interior zero. On the
other hand the boundary signs used above give alternating
degrees \(+1,-1\) up to a common sign. This follows by straight
homotopy on each rectangle to the diagonal affine map with
the corresponding face signs, since no zero can occur on a
face during the homotopy. This contradiction gives a critical
point, and (12) bounds its distance in the ray coordinates
from the limiting pair by \(O(e_n(K_0))\). The argument only
asserts criticality and does not presume a particular local
normal form.
