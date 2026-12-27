# The common cone, the regular end and the critical member

[Calculation](causal_proof.py) · [Record](causal_proof.json) ·
[Exterior comparison](negative_exterior.md) · [Two-sided theorem](threshold_proof.md)

Use initial radius \(R_0=1\), retarded central proper time \(U=2t\)
and metric
\[
 -gb\,dU^2-2g\,dU\,dr+r^2d\omega^2,\qquad b=\bar g,\qquad
 d=b/g=1-2m/r,\quad k=1/d-1 .
\]
Here \(h=(r\psi)_r,\ w=h_r,\ q=h-\psi,\ Q=rw\).
The dimensions in the estimates below refer to these units. In particular,
a duration in general units is multiplied by \(R_0\), and the argument of
a fractional power of the radius is \(R/R_0\).

## 1. One initial cone

Let \(f\) be the exact rising RT wave and \(Z=P_s W_1\) the
[section projection](section_proof.md) of the refined polynomial direction.
Thus \(Z(0)=Z'(0)=0\). In the
[fixed family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
take \(c=10^{-50}\), \(w=f+pZ\) through \(1+c\), make a convex smooth
transition on \([1+c,1+2c]\) to \(f(1)r^{-7/2}\), and multiply that
tail by the fixed cutoff in \(\log r\) from 4 to 5. Set
\[
 h=-\int_r^\infty w(x)\,dx,\quad \psi=r^{-1}\int_0^r h,\qquad
 g=\exp(2\int_0^r q^2/x\,dx),\qquad b=r^{-1}\int_0^r g .
\]
All derivatives match at the joins. The data are smooth in \(p\) and
on the closed radial half-line, \(g\ge b\ge1\), \(d>0\), and \(h=0\)
for \(r\ge e^5\). Thus \(\psi=\mathrm{const}/r\) there. The mass is
finite by \(m_r=dq^2\). At fixed \(r\le1\) the scalar may differ by
a constant from the section representative. There is only one such
constant per spacetime. None of these formulas changes the wave, the
constraints or the radius clock when changing that constant.

For clarity, smoothness at the starting vertex follows without
assuming extendibility of an arbitrary outgoing profile. Here \(w\) is
analytic near zero. In the [Bondi equations](continuum_proof.md#1-recovering-the-spherical-equations),
put \(A_j h=\int_0^1 x^j h(xr)\,dx,\ n=A_1w\). Then
\[
 w_t=bw_r+(2w-3n)b_r+2rgn^3,\quad
 g=\exp(2r^2A_1(n^2)),\quad b_r=2rA_2(gn^2).
\]
Majorize the initial Taylor coefficients by \(C/(1-r/L)\). On radial
monomials each average acts by a positive scalar at most one, with
\(2A_1\) also bounded by one. Recursion in \(t\) is consequently
majorized by \(V_t=e^{r^2V^2}(V_r+12rV^3)\) with that initial majorant.
Its analytic characteristic equations have an invertible initial
radius map at time zero. This supplies a convergent solution on both
sides of the vertex, with the initial scalar constant restored by
\(h_t(t,0)=w(t,0)\). Smooth finite-time evolution on regular truncations
follows from the [moving-label argument](continuum_proof.md#3-a-regular-evolution-with-fixed-labels).

At any regular vertex choose diagonal time \(T\) by
\(U_r|_T=-1/b,\ U(T,0)=T\). Set
\(\beta^2=g/b,\ \alpha=\sqrt{gb}\,U_T,\ P=\log\beta,\ D=\log(\alpha/\beta)\).
The two radial equations and scalar equation in this chart are
\[
 rP_r=(1-e^{2P})/2+r^2(\psi_r^2+e^{-2D}\psi_T^2),\qquad
 rD_r=e^{2P}-1,\quad
 (r^2e^D\psi_r)_r=r^2(e^{-D}\psi_T)_T .
\]
They follow by substitution in the equations above, using
\((\log U_T)_r=b_U/b^2\). In particular \(rD_r=r b_r|_U/b\).
For the first equation, \(b_U-b(\log g)_U=4r\psi_U(\psi_U-b\psi_r|_U)\)
by the radial Einstein identities in [the continuum proof](continuum_proof.md).
The scalar contribution to \(rP_r\) is therefore
\(r^2[(\psi_r|_U-\psi_U/b)^2+(\psi_U/b)^2]\), exactly as displayed.
At odd order \(j\), if lower odd coefficients vanish, the last
equation gives \(j(j+1)\psi_j=0\). Then the first two give
\((j+1)P_j=jD_j=0\). The fields are even in the smooth extension, and
\((\beta^2-1)/r^2\) is smooth and even. Cartesian spatial coordinates
therefore give a regular metric and scalar including the axis.

### Initial divided difference

Let \(x=\log r,\ f_e=e^{-5x/2}\), and \(F=r^{7/2}(f+pZ)\) on the
transition region and back to \(r=1\). Use the analytic continuation,
true turn jet and \(|f''|\le10^{34}\) of
[the collar calculation](exterior_proof.md#2-initial-taper-and-all-outgoing-cones-through-launch).
Fix the collar first and then take \(|p|\) small enough for
\(|pZ|,|pZ'|\le c^2\) there. The new calculation gives
\(|rF_r|\le L<.019,\ |F-f(1)|<.04c\). The interpolated coefficient
differs from \(F(1)\) by at most \(Lx\) since \(c^2<L\log(1+c)\).
As \(x/(e^{5x/2}-1)\le2/5\), including the distant cutoff gives
\[
 \sup_{x>0}\frac{|Q-f_e Q(1)|}{1-f_e}
 \le 2L/5+.184/(e^{10}-1)<.0077.
\]
The same bound holds at the inner edge by the derivative limit. This
works on **both signs** for the incoming generator starting at 1.

### An initial mass bound

For \(p=0\), direct endpoint evaluation gives \(q_1=.0876192010\ldots\),
\(k_1=.4309661628\ldots,\ w_1=f(1)=-.1830934286\ldots\).
Since \((r q)_r=Q\), comparison with the pure power tail gives, for
\(y=1/r\) and \(r\ge1\),
\[
 |r q-(a-b_1 y^{3/2})|\le 2(.04c)/3+|b_1|e^{-6}<.00031,\quad
 b_1=2w_1/3,\quad a=q_1+b_1 .
\]
One integrates the difference of the coefficients against \(r^{-5/2}\).
The last term covers the full interval from \(e^4\) to infinity. In
the measure \(dy\), the squared norm of the reference function is
\(a^2-4ab_1/5+b_1^2/4\). Therefore \(m_r\le q^2\) gives
\[
 M_0 \le \frac{k_1}{2(1+k_1)}
 +\left(\sqrt{a^2-4ab_1/5+b_1^2/4}+.00031\right)^2 < .1522 .
\]
The record retains the unrounded error in this expression. By
continuity the strict bound also holds on a possibly smaller two-sided
interval. Only the critical value is needed below.

## 2. An independent check on the entire critical edge

For \(p=0\), uniqueness inside the generator starting at 1 gives the
exact [RT interior](rt_geometry.md) through **every finite** log-radius
clock \(s=-\log R\). Check the entire optical time period \(4\pi\)
directly. No inversion of the radius clock or finite-amplitude return
is required. Write \(\nu\) for the RT scale, and at optical time \(\tau\)
put \(a=\omega_1(1), b_o=\omega_2^-(1), c_o=\omega_2^-(-1), v=\omega_4^-(-1)\).
Use \(x=v_{\rm null}/u_{\rm null}\) for the optical ratio only here.
For the last two fields the derivative of the reflected pullback at
\(x=0\) is \(2\partial_\xi-\nu^{-1}\partial_\tau\).
Writing \(J=-Y_x\) as in the RT geometry gives
\[
 J=1+c_o/\nu,\quad J_x=(c_{o,x}-c_o)/\nu-(J+1)(J-1),
 \qquad q=-v/(\sqrt2(\nu+c_o)),\qquad
 Q=2q+\frac{v_x-v(1+J_x/J)}{\sqrt2(\nu+c_o)J}.
\]
The inverse radial metric from the RT null chart gives
\[
 1+k=\frac{(\nu+(a-b_o+c_o)/2)^2}{(\nu-b_o)(\nu+c_o)} .
\]
The checker evaluates \(q,k\) at the exact rising phase using direct
integer radial sums and real trigonometric projections. It additionally
forms the eight Fourier series needed on **32,768 closed cells**.
For each coefficient \(z_m\) of \(e^{im\tau/2}\), store
\(z_m e^{imh/2}\) at index \(-m\bmod N\), \(h=2\pi/N\), for the
negative-sign DFT. A second transform includes the derivative factor
\(im/2\). The value plus the slope times \([-h,h]\) and
\(h^2\sum m^2|z_m|/8\) encloses the finite series on the cell.
The true correction is added over the whole cell. Use \(2^{-277}\)
times \(1,180,2080\) for the value, radial and temporal derivatives,
respectively, by summing \(n^2(4/5)^n\) and \((m/2)(64/65)^m\)
as upper bounds on the weighted suprema.

The resulting maxima for \((|q|,k,|Q|)\), rounded up, are
\((.327648,.503382,.187464)\). Each cell also passes the **joint**
lower and upper conditions in every intersecting metric strip of the
[contact calculation](negative_exterior.md). Testing the maxima
alone would lose this information. On each finite clock interval
\(R\) has a positive minimum, so finite exterior continuation and
the initial divided bound give \(|Q|,|q|\le.35,\ k\le.51\)
on \(r\ge R\). Here the metric bound follows from
\(r k_r=(1+k)(2q^2-k)\) and \(2(.35)^2<.51\). Uniqueness identifies
these solutions on common finite pasts.

## 3. Smooth null infinity on regular slabs

This argument covers the negative development, including the part
before dispersion, and every finite critical prefix. Use the uniform
\(w=O(r^{-3})\) on each such slab proved in
[the exterior analysis](negative_exterior.md). As \(q=O(r^{-1})\)
and \(b_r=(g-b)/r\), the equation \(h_t=bw+b_rq\) preserves
\(h(\infty)=0\). In particular \(h=O(r^{-2})\), \(F=r\psi\)
is bounded. The following compactification also justifies differentiating
the radiation and Bondi mass at infinity.

For \(z=1/r>0,\ H=h/z^2,\ F=r\psi\) the equations are
\[
 \begin{aligned}
 q&=z(zH-F),\quad d=1-2zm,\quad b=gd,\\
 F_z&=-H,\quad g_z=-2zg(zH-F)^2,\quad m_z=-d(zH-F)^2,\\
 H_t+bz^2H_z&=2gmq-2bzH .
 \end{aligned}
\]
Fix a finite anchor \(z=Z>0\). The bounded \(H,F,g,m\) control
the first three radial constraints. Each order \(j\ge1\) of the
transport equation differentiated in \(z\) is linear in
\(\partial_z^j H\), with bounded coefficients and lower terms once
orders below \(j\) are controlled. The constraints give order \(j\)
of \(F,g,m\) from those lower orders. Backward characteristics from
\(0<z\le Z\) stay there and reach the initial cone with positive
\(z\). Initially \(H=0\) near zero. Integration gives all radial
bounds uniform down to zero. The transport equation then bounds
one time derivative of \(H\) at all radial orders. Differentiate the
radial constraints in time and integrate from the smooth anchor
using the bounded linear coefficients. Iteration gives every mixed
derivative bounded. The next-order bounds give continuous limits
at zero and hence smooth one-sided extension.

In \(dU_B=g(t,\infty)dU\) the conformally rescaled metric is
\[
 z^2 ds^2=-z^2gb\,dU_B^2/g_\infty^2
             +2g\,dU_B\,dz/g_\infty+d\omega^2 .
\]
At zero \(g/g_\infty=1,\ g_z=0\), so \(\partial_{U_B}\) is an
affinely parametrized null generator in this normalization. Every
physical point on a regular cone reaches this end by its outgoing ray,
with affine differential proportional to \(g\,dr\) and infinite
physical affine length. For the incoming derivative
\(D_t=\partial_t-b\partial_r\), \(gD_tm=-r^2(D_t\psi)^2\).
Since \(rD_t\psi=F_t-bq\), the extension yields
\[
 \frac{dM_B}{dU_B}=-2\left(\frac{dF|_{z=0}}{dU_B}\right)^2 .
\]
In particular, when the final mass is zero, the complete radiation
integral equals the initial mass, with this scalar normalization.

## 4. Completeness on the negative side

Use the global negative solution from the weak cut comparison. On the
finite slab through \(t_w\), \(g,b\) and their time derivatives are
bounded. On the future slab \(g,b\) remain bounded and
\(|g_U|+|b_U|\le C(1+t-t_w)^{-5}\). The constants may depend on
the individual member. Since \(g_\infty\ge1\), null infinity has
infinite future Bondi time.

For any nonzero future causal geodesic with affine parameter \(\lambda\)
write \(P=\dot U,\ V=\dot r\). For \(r>0\), \(P\ge0\), and
\(E=-\langle\partial_U,\dot x\rangle=g(bP+V)>0\). If the squared
norm is \(N\le0\), then
\[
 E^2=g^2 V^2+gb(r^2|\dot\omega|^2-N),\qquad
 2PE=gbP^2+r^2|\dot\omega|^2-N .
\]
Consequently \(|V|,r|\dot\omega|\le E,\ P\le2E\), including the outgoing
null case \(P=0\). The geodesic equation gives
\[
 \dot E=\tfrac12(gb)_U P^2+g_U PV,\qquad
 \left|\frac{d\log E}{d\lambda}\right|\le C(U)\dot U,\qquad
 \int_0^\infty C(U)\,dU<\infty .
\]
The time derivative can also be checked directly using
\(\partial_U\langle\dot x,\dot x\rangle\) with the velocity components
held fixed. In particular every such geodesic has bounded energy.

At an axial crossing \(\partial_U=U_T^{-1}\partial_T\) has the same
continuous limit on both sides, so the bounds integrate across it.
An interval on the axis is the regular central geodesic by symmetry
and uniqueness. Accumulation of crossings at a regular parameter value
would force zero spatial velocity there and hence this latter case.
On a finite affine interval \(U,r\) have finite limits by the speed
bounds. If \(r\to0\), the diagonal chart gives bounded
\(\dot T=(P+V/b)/U_T\) and bounded Cartesian velocities. At positive
limiting radius the angular path has finite length and converges.
Bounded velocities in the resulting compact regular chart give bounded
accelerations and hence limiting velocities. Local continuation excludes
a finite future endpoint. A geodesic remaining at \(U=0\) is already an
outgoing generator. This proves future causal completeness including
geodesics starting before the weak cut.

## 5. Finite critical time and curvature blowup

Write \(b_b=b(t,R)\). Then \(dR/dU=-b_b/2\le-1/2\). The central
proper duration remaining to \(R=0\) is at most \(2R\). On the exterior
\(\int_1^\infty q^2 dr\le1.51 M_0\) by \(m_r=dq^2\) and the incoming
mass inequality. Integrate \(2q^2/r\) up to 1 and then to infinity.
Dividing by \(b_b\) cancels the interior lapse and leaves only
\(g_b/b_b=1+k_b\). Thus
\[
 1\le\frac{g_\infty}{b_b}
 \le1.51\,e^{3.02 M_0}R^{-.245},\qquad
 2R\le U_{B,*}-U_B
 \le\frac{3.02e^{3.02 M_0}}{.755}\,R^{.755}<6.34R^{.755}.
\]
This uses neither a uniform curvature bound at the endpoint nor
post-singularity data.

At the center, \(\psi_U=\psi_r=n(s,0)/R\) with \(n=\psi_y\) in
the current normalized RT coordinates. The inverse metric and
\(\mathrm{Ric}=4\,d\psi\otimes d\psi\) give scalar curvature
\(\mathrm{Scal}=-4 n(s,0)^2/R^2\). On every interior phase interval
\([jT+.08,(j+1)T-.08]\), the [phase bound](phase_source.md)
and scalar reversal give \(|n|>1.404\). Hence
\(-R^2\mathrm{Scal}>7.88\) on each of these intervals. This rules out a
regular central endpoint. The earlier cones reach the smooth end of §3.
It proves no extension or visibility statement for a ray originating
at the singularity itself.

Run the [checker](causal_proof.py) with the repository Python to repeat
the optical mesh, endpoint and collar calculations and 21 symbolic
identities. The inequalities, analytic continuation arguments and
geodesic proof require mathematical review.
