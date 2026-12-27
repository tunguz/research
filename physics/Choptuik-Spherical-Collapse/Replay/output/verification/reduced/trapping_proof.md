# From the signed restart to a lower bound on final mass

Fix one positive physical member. Assume the smooth regular history up to
the signed restart on the **same incoming generator** and the terminal
density and scalar enclosures specified in §1. Write \(R_n\) for the length
at the input of the final signed evolution. The [new calculation](trapping_proof.py)
gives a first marginal sphere on this generator and a later strictly
trapped sphere in a regular patch connected to the smooth centre. Its
[leaf ledger](trapping_proof.json) gives
\[
 \frac{r_A}{R_n}>0.002816473,\qquad
 \frac{M_f}{R_n}>0.0014082365.
\]
The second assertion uses the escaping cuts of the same complete
characteristic development, as specified in §5. The bound concerns the
final Bondi mass. No equality with the mass of a final stationary solution
is assumed.

The simplification is to keep the radius already being evolved at the
strictly negative endpoint. The incoming derivative is negative throughout.
This directly bounds the radius at the preceding zero from below and
preserves its correlation with the restart scale on *each* closed leaf.
The comparison uses neither the position of the first zero elsewhere nor
a fit of the horizon. It replaces the earlier lower estimate obtained
from the much smaller inner core radius. The proof still needs the
continuum enclosures on all 47 groups.

## 1. Common physical inputs

Write \(x\) for the input amplitude divided by \(0.0000151\).
On a closed group \([l,h]\) put \(\omega=(x-l)/(h-l)\). The
[signed evolution](signed_transfer.md#from-the-47-groups-to-the-restart)
provides the terminal chart
\[
 \tau=12/25+N[(1-\omega)p+\omega q]/500,\qquad
 \left|\log(L/L_p)\right|\le e_L,\qquad |M-M_p|\le e_M.
\]
Here \(N,p,q\) are the group length and two positive speeds. The
polynomials have nine nodes per patch, \(n=1\) or 2 patches and
integer radial coefficients in units \(2^{-104}\). The errors are on
four or eight closed tiles with 512 closed spatial cells. The input is one
smooth compatible solution for each physical parameter. Choosing arbitrary
values independently in these intervals would lose the constraints and
seam compatibility. The proof allows either global scalar orientation.

The checker authenticates [the final faces](last_faces.json.gz) and the
[transport packet](../../../plan/centre_cone/results/bondi_stage4_clock_cover.json.gz)
using [the packet reader](packets.py). The transport proof supplies the
error inequalities. The only proposals used from the old
[terminal ledger](terminal.json) are pairs \(j,d\). The checker verifies
adjacency of the groups from \(22\) down to \(7/32\) and the increasing
closed physical intervals within each group. For
\(\omega\in[j/d,(j+1)/d]\), let \(D=d/n,\ i=\lfloor j/D\rfloor\),
\(k=j-iD\). Both endpoints belong to the tile chosen at the left end,
and \(n\omega-i\in[k/D,(k+1)/D]\). The phase coordinate
\(t=2D(n\omega-i)-2k-1\) runs from \(-1\) to 1. Substituting the nine
nodes \(t=Dm/4-2k-1\) in the rescaled power conversion gives exactly
the identity, after restoring the factor \(2^{104}\). This is checked
over the rationals for every restriction. Different clocks at a seam
are allowed because either proof applies to that physical member.

## 2. Conversion at fixed physical radius

Use \(A_i f(y)=\int_0^1 s^i f(sy)\,ds\). In the incoming label \(y\)
define
\[
 K=A_0L,\quad R=yK,\quad E=K(1),\quad X=R/E,\quad D_0=M/L .
\]
Then \(R_b/R_n=E e^{-\tau}\), \(X_y=L/E>0\), and in restart units
\[
 w(X)=(X\psi)_{XX}=E D_0/L,\qquad
 X^2 n(X)=X^2\psi_X=E^{-1}\int_0^y R D_0,\qquad
 n=E A_1(KD_0)/K^2 .
\]
The integral follows by differentiating \(X^2\psi_X\) and using axis
regularity. The logarithmic density comparison and the scale refer to
the *actual* \(L\), even where an error cell straddles an inverse label.

Here is why the tighter gradient enclosure is valid. At fixed \(X>0\),
the displaced upper limit satisfies \(L\dot y=X\dot E-\dot R\),
with dotted fields on the right evaluated at fixed label. Thus
\[
 \dot n=(w-n)\dot E/E-w\dot R/R+
              \frac{E}{R^2}\int_0^y(\dot R D_0+R\dot D_0).
\]
For the polynomial segment from \(t=0\) the length is at most one.
Use \(\dot R/R=\dot K/K\) and differentiate \(D_0=M/L\). Next
interpolate linearly in \((\log L,M)\) to the true fields. Set
\(P(y)=\int_0^y D_0\) and \(Z=\log L\). In the integral,
\(\dot D_0=\dot M/L-D_0\dot Z\), and exchanging the order in
\(\int_0^y\dot R D_0\) gives the factor \(P(y)-P(s)\) on
\(L(s)\dot Z(s)\). Splitting the term in \(\dot E\) at \(y\), the full
prefix after factoring out \(E/R^2\) is
\[
 \int_0^y\!\left\{\left[
  (X^2(w-n)-Xw+P)(y)-(P+Xw)(s)
 \right]L(s)\dot Z(s)+R(s)\dot M(s)/L(s)\right\}ds .
\]
The suffix is \((w-n)\int_y^1 L\dot Z/E\). The coefficient difference
is formed before taking absolute values. Overcharging the diagonal
block and both partial end cells is valid for positive majorants.

This is the fixed-radius map in [convert](null_kernel.cpp).
It bounds \(A_0\) and \(A_1\) for piecewise constant comparison
profiles by their end values. On each cell the result is a constant
plus a multiple of \(y^{-1}\) or \(y^{-2}\), with the constant limit
on the first cell. For \(K_p\) it solves and checks
\(((1+s)K_p)'=L_p\) in \(s=2y-1\), exactly. On the logarithmic segment
the integral of \(L e_L\) bounds the absolute change in \(E\) and the
corresponding means bound changes in \(K\). In particular the stored
value named **E_lower** includes the signed perturbation. Each of
the midpoint, phase and perturbation paths uses its own lower and upper
images under \(X\). Earlier lower and later upper images tighten them
by monotonicity. Every closed intersection is retained. The first cell
is proved disjoint from the annulus before division by \(R^2\). The
core uses the direct moments through \(X=0\). No derivatives of the
transport error in \(y\) enter.

## 3. Regular core and its trace

Set \(a=1/10,\ Z_*=57/1000\). Relabel the incoming rays on restart
by \(v=X\). Denote the new dimensionless radius by \(r\). The time
coordinate \(z=a-r(\cdot,a)\) fixes \(r(z,a)=H=a-z\). In physical
central time \(u=U_{\rm proper}/2\) its derivative is
\(dz/du=\bar g(u,R_b H)/R_b>0\). This is a one-variable time change.
Similarly, the positive characteristic Jacobian before restart makes
\(v\) an increasing change of incoming label. These two reparametrizations
identify \(v=1\) with the original generator through and beyond the zero
of the outgoing expansion.

In the core write \(y=r/H,\ U=(r\psi)_{rr},\ k=\psi_r=A_1U\).
Here \(U(0,y)=w(ay)\) because the radius unit stays \(R_b\). With
\(g=\exp(2\int_0^r s k^2 ds),\ \bar g=A_0g,\ G=g/\bar g(H)\),
\(b=\bar g/\bar g(H)\), the incoming derivative is
\(\mathcal D=\partial_z|_r-b\partial_r\). The angular constraint gives
\(rb_r=G-b,\ b_{rr}=2Gk^2-2b_r/r,\ b_r=rD\) where
\(D=2A_2(k^2G)\). The wave equation gives
\((r\mathcal D\psi)_r=bk\) and \(\mathcal D(r\psi)_r=rb_r k\).
Commuting \(\mathcal D\) past \(\partial_r\) adds \(b_r\partial_r\).
Consequently on characteristics
\[
 y'=(y-b)/H,\quad U'=Hy\,F,\quad
 F=D(2U-3k)+2Gk^3,\quad
 p_c(z)=\psi_z(z,a)=\int_0^1 b k\,dy .
\]
A uniform strict tube for \(U\) suffices for continuation. Indeed
\(\partial_y^j A_m=A_{m+j}\partial_y^j\), and one derivative of
\(b\) is given by \(b_y=H^2yD\). For smooth data, at each positive
order the differentiated characteristic equation bounds that derivative
linearly in its sup norm, with all other terms controlled by previous
orders. Grönwall and the local regular-centre construction therefore
continue the smooth solution while the tube holds and \(H>0\).
The [core argument](../audit/annulus/core.md#a-continuous-data-continuation-argument)
also supplies a local contraction with a lifespan controlled by
\(\|U\|_\infty\). The outer edge is characteristic and the axis is outflow.

The reused core solver encloses \(k\) by half the tube. If \(K_+\)
bounds its absolute value, \(1\le g\le g_+=\exp(a^2 K_+^2)\) and
\(0\le D\le d_+=2g_+ K_+^2/3\). A strict inclusion of the initial
wave hull plus \([0,Z_*(a-Z_*/2)] [F]\) in the tube closes by first
contact, since \(Hy\le a-z\). The computed \(\alpha=a^2d_+<1\)
gives \(1-\alpha\le (b-y)/(1-y)\le1\) via \(b(1)=1\).
Integration of \((\log(1-y))'\) gives
\[
 (1-y)H/a\le1-y_0\le(1-y)(H/a)^{1-\alpha}.
\]
At \(y=1\) use the constant characteristic. The integrated \(Hy\)
lies between \(yz(H+z/2)\) and \(z(Hy+z/2)\), since earlier \(y\)
is at least the final \(y\) and the backward radial speed is at most
one. Multiply this interval by the signed force on the tube and add
the hull of all possible initial cells. Convexity bounds
\(g(r)\le 1+(r/a)^2(g_+-1)\), so \(b\ge\beta=1/(1+(g_+-1)/3)\).
Changing the order in \(p_c\) gives weight
\(s\int_s^1 b(y)y^{-2}dy\in(1-s)[\beta,1]\) on \(U(s)\).
The code applies this interval separately on each spatial cell and
integrates \(1-s\) exactly. Its 64 time intervals cover the full
core lifetime required here.

## 4. An annulus containing the strict endpoint

Write the metric as \(-e^q dz\,dv+r^2 d\omega^2\) and
\(e=e^q/4,\ S=r^2,\ J=rr_v,\ V=r\psi_v,\ \mathcal H=-rr_z,\)
\(\mathcal Z=r\psi_z,\ B=q_z\). On the core \(e=G r_v\) and the
characteristic Jacobian satisfies \((\log r_v)_z=-b_r\).
The initial corner value is therefore
\[
 q_c=\log4-\log\left(a^{-1}\int_0^a
     \exp\left(-\int_v^a 2s n(s)^2 ds\right)dv\right).
\]
The code integrates from the outside, enclosing every partial cell
between its two optical depths. The initial state on \(a\le v\le1\) is
\((v^2,v,vn,q_c+\int_a^v 2s n^2 ds)\). At the seam \(r_z=-1\)
and \(r_{zz}=0\), so the incoming constraint fixes
\((\mathcal H,\mathcal Z,B)=(H,Hp_c,-2Hp_c^2)\).
The [core seam identities](../audit/annulus/core.md#corner-data-and-continued-agreement-at-the-seam)
give the same constraint on the regular side.

The annular solver in [trapping_proof.py](trapping_proof.py) performs
its own Picard sweep. It uses the preceding conversion and core functions
and the [nearest interval arithmetic](null_kernel_nearest.hpp).
No expansion sign, stopping time or radius is taken from an older run.
The spatial quadratures and time slopes are
\[
 (\mathcal H,\mathcal Z,B)_v=
 \left(e,\frac{\mathcal H V}{S},
 \frac{2}{S}\left(e-\frac{\mathcal H J}{S}-2\mathcal ZV\right)\right),
 \qquad
 (S,J,V,q)_z=(-2\mathcal H,-e,-\mathcal ZJ/S,B).
\]
In \(N_b\) equal radial bins the exact initial weight of \(n^2\) on
bin \(k\) is \((18N_b+81(2k+1))/(100N_b^2)\). On each slab propose
a slope interval for every component on each closed bin. Form a
tube by adding the proposed slopes times \([0,\Delta z]\) to the
incoming state. Integrate the radial quantities in order, multiplying
each increment by the *partial* width \([0,\Delta v]\) for use in
the next integral. On the separate outer point the width is zero.
Accept only if \(S,\mathcal H,e>0,\ |q|<8\) and the recomputed slopes
are strictly interior to the proposal. A retry does not change the
state or radial accumulator. Only accepted slopes contribute to the next
time face, and only the full radial increments advance the left trace.

The accepted tubes describe a product of conditions on continuous
profiles, including both adjacent conditions at knots. On the initial
face the exact data obey every condition there. For a profile in the
tubes, induction in radius bounds its three spatial integrals, hence
the Picard time map preserves every condition. Starting at the constant
initial-in-time profile, iterate this map on the entire slab. The
right hand side is uniformly Lipschitz on these bounded profiles with
\(S\) separated from zero. Successive differences are bounded by a
geometric numerator divided by the iteration factorial. This gives the
unique continuous solution and its next time face. Differentiating
the radial integral formulas gains one spatial derivative on the
integrals. Smoothness follows successively by linear top-order bounds.
On the common edge the time equations agree with the regular solution
with the same initial state, and differentiating them repeatedly in \(v\)
gives matching transverse jets by uniqueness.

To see that the resulting state is physical, \(S_v-2J\) has zero
\(z\)-derivative and vanishes initially. The two mixed scalar derivatives
from \(V/r,\mathcal Z/r\) agree, so the scalar is recovered with its core
constant. The angular and mixed equations read
\[
 r_{zv}=-(e+r_zr_v)/r,\quad
 \psi_{zv}=-(r_z\psi_v+r_v\psi_z)/r,\quad
 q_{zv}=-2r_{zv}/r-4\psi_z\psi_v .
\]
For \(C_i=r_{ii}-q_i r_i+2r\psi_i^2\), differentiating gives
\(\partial_z(r C_v)=-r_v(2r_{zv}+r q_{zv}+4r\psi_v\psi_z)=0\)
and likewise \(\partial_v(r C_z)=0\). Their initial and inner values
vanish, respectively. The [symbolic checks](trapping_proof.py)
verify both propagations and the flux signs in free derivative variables.
No estimate divides by \(J\).

For a complete launch one can also extend across the selected ray by
a small collar. In the original launch labels the edge trace is smooth
and \(r\) has a positive minimum on the compact time interval through
the strict endpoint. Use the same radial integral equations taking the
edge values as integration constants. In a fixed compact state
neighbourhood the radial increments are \(O(\delta)\) on a collar of
width \(\delta\), uniformly in time. The initial state varies by
\(O(\delta)\) as well. The sup difference from the edge therefore
stays \(O(\delta)\) by Grönwall up to first exit from that neighbourhood.
Choosing the width sufficiently small excludes exit and supplies a
regular open neighbourhood of the strictly trapped point. No assumption
about a large-radius exterior after trapping is involved.

## 5. Area and Bondi mass

On \(v=1\), \(J(0,1)=1\), \(J_z=-e<0\). Every leaf supplies a
strict negative upper endpoint at \(z_T\le647/12000\). The unique
preceding zero \(z_A\) on that generator is its first marginal sphere,
since the preceding regular signed history has positive outgoing
Jacobian. The incoming expansion is negative throughout by
\(r_z=-\mathcal H/r<0\). In particular \(S(z_A,1)>S(z_T,1)>0\).
For each leaf \(I\), let \(s_I\) denote **S_stop_lower** there and
\(E_I\) denote **E_lower**. With \(\tau_I\) the maximum of both affine
endpoint times, set \(c_I=\sum_{k=0}^{23}(-\tau_I)^k/k!\). The
omitted Taylor remainder is positive, and the checker verifies
\(c_I>0\). Thus
\[
 \frac{r_A^2}{R_n^2}>s_I(E_I c_I)^2.
\]
The minimum is taken *after* multiplying each leaf's own three
factors. Integer square root rounds the lower radius down in units
of \(10^{-9}\). The same individual lower squares are valid for any
further phase-dependent comparison.

In any future-increasing double-null coordinates let
\(e=\Omega^2/4>0\). The Hawking mass and its two derivatives satisfy
\[
 m=\frac r2+\frac{r r_u r_v}{2e},\qquad
 m_u=-r_v(r\psi_u)^2/e,\qquad m_v=-r_u(r\psi_v)^2/e .
\]
These follow by the angular equation and the constraints above. Use
physical units and the incoming label \(v_0\) of the selected ray on
the complete launch. Until its marginal time \(u_A\), \(r_v\ge0\)
there. On an escaping cut, \(r_u<0\) by incoming Raychaudhuri from
the regular data. Also \(r_v>0\) throughout, since
\((r_v/e)_v=-2r\psi_v^2/e\le0\) would preclude unbounded radius
after any zero. Such cuts precede \(u_A\). On every one,
\[
 M_B(u)=\lim_{v\to\infty}m(u,v)
 \ \ge m(u,v_0)\ \ge m(u_A,v_0)=r_A/2 .
\]
Taking the limit of the escaping cuts yields the asserted lower bound.
This step only requires their initial interval, finiteness and limit,
as proved by the [finite rectangle and escape argument](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md#continuation-on-finite-rectangles)
for the smooth complete characteristic launch. On that interval the
limit also follows directly from monotonicity, the finite initial mass
and this lower bound. The argument does not rely on the exterior
accretion estimate. Strict trapping can occur after the last escaping
cut. One cannot replace the earlier comparison along \(v_0\) by a mass
monotonicity assertion on its already trapped portion.

## 6. Numerical scope and reproduction

Both full passes of the new sweep agreed on 863 leaves, 377198 time
steps, 966991214 strict slope inclusions and 3194584 retries.
The worst leaf upper bound on \(J\) at stopping is below
\(-3.82\cdot10^{-6}\). On all time tubes \(S>.002069\),
\(\mathcal H>.04608\) and \(|q|<7.153\). On the actual outer
stopping faces \(S>.0332\). The common scale floor is
\(R_b/R_n>.0110817\). The core checks give \(\alpha<.110\) and
strict tube slack above .00042.

The exact chart, attenuation, squared area and square-root checks
use rational or integer arithmetic. Native endpoints are finite
binary64 numbers encoded in round-trip decimal and converted to their
exact dyadic values for the inequalities. As in the
[arithmetic analysis](null_kernel.md#arithmetic-and-controls), the
interval proof assumes IEEE binary64 with subnormals and compiler
respect for the rounding flags and disabled contraction. The reused
nearest backend expands each elementary endpoint by one adjacent
number. The code checks rounding mode, underflow behaviour, invalid
operations, overflow and division by zero. With at most 4096 bins the
largest integer weight denominator \(100N_b^2\) fits signed 32 bits.
The new solver tests 116964 vacuum updates. The arithmetic controls
compare 36504 elementary operations with rational or Arb enclosures.
The [tests](../../../tests/test_reduced_trapping_proof.py) also replay
a nonzero real leaf with both scalar orientations and challenge the
geometry, signs, radius and provenance.

From the repository root, inspect the pinned ledger or fully recompute
it with the following commands.

~~~sh
.venv/bin/python -B output/verification/reduced/trapping_proof.py
.venv/bin/python -B output/verification/reduced/trapping_proof.py --rebuild --workers 10
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_trapping_proof.py
~~~

Reading the ledger checks the pinned inputs, partition, symbolic
identities, signs and area inequalities. Only the full run reconstructs
the fixed-radius data, core and every Picard inclusion. Both modes
are conditional on the preceding signed transport to the stated faces.
