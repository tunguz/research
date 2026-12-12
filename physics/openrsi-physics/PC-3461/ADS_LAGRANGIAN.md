# An obstruction to compact components by Lagrangian immersion

Use ordered axes at \(\Lambda=-1,\ c=1\). Normalize the left slope
to one, write \(\kappa>0\) for the inward right slope and \(\ell\)
for the length in this normalization. Put
\[
              t=\log K,\qquad u_i=U_i-\tfrac23 t
                     \quad(i=L,R),\qquad V=\tfrac23\ell .
\]
Here \(U=\log(G^2P)\). The [first variation](ADS_VARIATION.md)
reads \(du_L+\kappa\,du_R=V\,dt\).

Consider a compact connected component \(M\) of finite non-affine
regular profiles in the open parameter range. The order is
automatically constant. Use the singular cap continuation of
[the reflection theorem](ADS_REFLECTION.md). Assume the right
exponent angle \(\tau_R\), as a function of the three regular
shooting variables \((t,U_L,h_L)\), has nonzero differential
at each point of \(M\). This makes \(M\) a smooth closed surface.
Section 3 checks the hypothesis for the high-order matching tests
on every fixed compact interior angular band.

**Theorem.** For **each** real \(\lambda\) with
\(\lambda+\kappa\ne0\) on \(M\), there are two distinct profiles
in \(M\) with identical
\[
                 (K,\ \kappa,\ \ell,\ U_L-\lambda U_R). \tag{1}
\]
There must also be such a pair with identical \((K,\kappa,\ell,U_R)\).
In particular \(\lambda\ge0\) is unrestricted. The pairs may vary
with \(\lambda\). Unless there are two distinct profiles with
identical \(K,\kappa,\ell,U_L,U_R\), there are uncountably many
distinct equal-\((K,\kappa,\ell)\) pairs on \(M\).

Thus a compact component would require coincidences in the two
slope data on a common normalized interval, the angular constant,
and endpoint profile data. The result does not exclude such
coincidences and it does not apply merely from compactness of
one **fixed-\(K\)** circle.

## 1. A variation on both sides of the regular surface

The past cap of [the sphere construction](ADS_SPHERE.md) in unit
slope has data \((u,h_0,\tau)\), with \(u\) the constant term
of \(U\) after subtracting its logarithmic singularity. In this
section write this constant as \(U_i\) also off the regular
locus. Put
\[
 \alpha_i=-\cos\tau_i\,dU_i+\sin\tau_i\,d(2\sqrt3\,h_{0,i}+4\tau_i),
 \qquad
 B_i=1-\cos\tau_i-\sin\tau_i/\sqrt3-2/3 .
\]
Here \(h_{0,i}\) is the corresponding constant term of \(h\).
The cap coordinates, opposite cap map, slope and length are
analytic also as functions of \(t\) near each positive \(K\).
Indeed the local contractions and inverse coordinates of the
cap construction hold with this additional parameter, and the
intervening segment is finite ordinary analytic flow. In particular
the volume distances from the cap cuts to the axes can be
recovered by the local cap map in the unit normalization there.

On the whole open set of trajectories joining two simple caps,
\[
            (\alpha_L-B_L\,dt)+
              \kappa(\alpha_R-B_R\,dt)=-V\,dt . \tag{2}
\]
For a direct verification use \(dx/ds=q=\sqrt Q,\ r=Q_x/q,\ p=U_s,\
y=h_s\), with \(s\) increasing from the left. The variation form
\(\mathcal F=q[2\,dp+6y\,dh-(r-p/2)dU]\) satisfies
\(\mathcal F_x=J\,dt\), \(J=K/(GP^2)\).
The limiting cap value in unit inward slope is \(\alpha_i\)
even when \(t\) varies, by the same asymptotics in
[the cap flux](ADS_SPHERE.md#the-flux-at-a-singular-cap).
Thus \(-\kappa\alpha_R-\alpha_L=(\int J\,dx)\,dt\).
Use the primitive
\[
   \mathcal A=Q(\log(GP))_x-\tfrac23(Q_x-x)
\]
of \(J\) as in [the second moment](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient).
In a cap's unit inward coordinate, \(Q(\log(GP))_x-2Q_x/3\to B_i\).
Consequently \(\int J\,dx=V-B_L-\kappa B_R\), proving (2).

Now keep the left cap regular and vary all three inputs.
Write \(\zeta_R=\alpha_R-B_R\,dt\).
On this open three-dimensional shooting domain (2) is
\[
                     du_L=\kappa\zeta_R+V\,dt . \tag{3}
\]
At a regular right cap \(\zeta_R=-du_R\) as a covector at that
point, but its exterior derivative there is
\[
                d\zeta_R
          =d\tau_R\wedge(2\sqrt3\,dh_{0,R}+dt/\sqrt3).
 \tag{4}
\]
Thus differentiating before restricting to \(M\) keeps information
lost by differentiating only the regular first variation.

We claim that \((t,\kappa,V,u_R)\) has injective differential
on \(M\). If a tangent \(v\) annihilates these four coordinates,
then \(du_L(v)=0\) and \(d\tau_R(v)=0\). For nonzero \(v\) this
forces \(dh_{0,R}(v)\ne0\), since the opposite cap and \(t\)
determine the input analytically by the involution.
For any shooting variation \(z\), including one leaving the
regular right cap surface, apply the exterior derivative of (3)
to \(v,z\). The terms \(d\kappa\wedge\zeta_R\) and \(dV\wedge dt\)
vanish on this pair. By (4) we obtain
\[
               -2\sqrt3\,\kappa\,dh_{0,R}(v)\,d\tau_R(z)=0.
\]
This contradicts the nonzero gradient assumption. In particular
the rank assertion holds also at critical points of \(K\) on \(M\).

## 2. A family of exact immersions

Use the canonical one-form \(P_1\,dX_1+P_2\,dX_2\) on
\(\mathbb R^4\). The immersion
\[
             (X_1,X_2,P_1,P_2)=(u_R,t,-\kappa,V)
\]
pulls it back to \(du_L\). More generally, use
\[
       (X_1,X_2,P_1,P_2)=
       \left(u_L-\lambda u_R,\ t,\
               -\frac1{\kappa+\lambda},\ \frac{V}{\kappa+\lambda}\right).
 \tag{5}
\]
Here the pullback is \(du_R\), by (3) on \(M\). This too is
an immersion. A vector in the kernel would kill \(t,\kappa,V\)
and \(u_L-\lambda u_R\), hence \(u_R\) since
\(\kappa+\lambda\ne0\), contradicting section 1.
Each immersion is Lagrangian since its dimension is two and
the pullback of the symplectic form is zero. It is exact by
the displayed primitives.

By [Gromov, *Pseudo holomorphic curves in symplectic manifolds*,
Theorem 0.4.A₂, p. 313](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/945.pdf#page=7),
a closed smooth embedded Lagrangian in \(\mathbb C^2\) bounds a
nonconstant holomorphic disk. This rules out exactness by
Stokes' theorem, since its positive symplectic area would be
the integral of an exact form around the boundary. We identify
the real and imaginary coordinates with \(P_i,X_i\), respectively.
An injective immersion of the compact \(M\) would be an embedding.
Thus each of our immersions has a pair of distinct preimages
of one point. Reading the four coordinates proves (1) and the
version with \(U_R\) alone. A single pair can serve two different
values of \(\lambda\) only when both endpoint values coincide,
proving the last assertion.

## 3. Transversality on compact angular bands

For clarity the nonzero gradient condition here concerns a
specific endpoint equation, so smoothness of an abstract set
of profiles alone would not suffice. Fix a closed angular interval
inside \((0,32/729)\). At every sufficiently high-order
non-affine profile over the band we have \(d\tau_R\ne0\)
in the full three regular inputs.

An infinitesimal regular matching means a first variation from
the left axis whose terminal variation belongs to the differential
of the regular right germ on a transverse section. This is exactly
\(d\tau_R(v)=0\) by the local cap inverse, whose coordinates include
the right angle. In the two-wing interior region use the simple
central crossing and terminal sections of
[the two-sided matching proof](FIXED_K_TAIL.md#5-the-two-sided-matching-equations).
Each infinitesimal regular matching induces a solution of the
linearized matching conditions there. Indeed the times and states
at the cuts differentiate along the finite trajectory and the
variation at the right cut is tangent to the end graph.
On nonzero mode amplitudes the signed radii and angular conditions
are local analytic changes of variables, with the same lifted
integers throughout the variation to first order. If \(d\tau_R=0\)
as a covector, among the three free input variations choose a
nonzero one killing \(t\) and the slope ratio. The invertible
four-variable Jacobian of that proof, at fixed \(K\) and ratio,
forces its two lengths, central angle and amplitude variations to
be zero. The regular left data then have zero variation by the
finite section inverse, a contradiction.

On the positive extreme the
[uniform analytic test](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
has scalar residual
\(\Phi+\varepsilon_n c_n\) of nonzero **full** gradient at its
zeros, by [the total gradient estimate](TAIL_BANDS.md#3-total-smoothness-and-topology).
Every infinitesimal regular matching annihilates this residual
as well. To see this without assuming that all such variations
are integrable, use the finite mixed boundary problem from the
incoming cut to the terminal section. The variation of the
actual trajectory solves its linearization with the varied
length and incoming \(r,\Gamma\), since the terminal section
fixes \(p\). The contraction gives uniqueness also for that
linear problem. Tangency to the regular terminal cap imposes
the differential of the end phase equation. Its nonzero length
derivative gives exactly the differential of the solved length.
Finally the initial velocity agreement differentiated with that
length gives the differential of the stated scalar residual.
Thus \(d\tau_R=0\) on all three inputs would contradict the
nonzero residual gradient.

The negative extreme follows by reversing orientation.
For detail, in the four-dimensional space of \(t\) and a
possibly singular left cap, the two equations are \(\tau_L=0\)
and \(\tau_R=0\). Having nonzero differential of the second
restricted to the first is precisely independence of these
two covectors. This is symmetric by the diffeomorphism
exchanging the caps. This completes the band assertion.
