# A finite-wing test for the extra AdS circles

Let \(0<K<32/729,\ t=\log K\). Use the normalized system and
simple-cap coordinates of [the sphere theorem](ADS_SPHERE.md),
and the regular plane section \(\mathcal U=\mathcal U_K\) of the
bounded side. Thus a point of \(\mathcal U\) has initial regular
data \(U_i,h_i\) at slope one and reaches a second simple cap.
That second cap may be singular. The two homogeneous data are
\(H\) (lower) and \(A\) (upper). Write \(U_-(t)=U(H)\),
\(U_+(t)=U(A)\). Define on the open set of triples
\((t,U_i,h_i)\) in these domains
\[
        \mathcal M(t,U_i,h_i)=\max U,\qquad U=\log(G^2P),
        \qquad h=-\tfrac12\log P .
\]
Include regular ends in taking the maximum.

**Theorem.** The function \(\mathcal M\) is continuous, \(C^1\)
off the lower homogeneous family, and at each fixed \(K\) is proper
as a map to \([U_-,U_+)\). Its minimum is attained only at \(H\).

There is the following critical point test using **one finite wing**
with the normalization \(Q=1\) at its starting point. Take
\[
  p=0,\qquad D(U,h)+3y^2=0,\qquad r\in\mathbb R,\qquad
  (y,D_h)\ne(0,0),                                           \tag{1}
\]
where
\[
 \begin{aligned}
 &q=\sqrt Q,\quad dx/ds=q,\qquad p=U_s,\quad y=h_s,\quad r=Q_x/q,\\
 &G=e^{U/2+h},\qquad L=e^{-U/2-3h},\qquad J=K e^{-U/2+3h},
       \qquad D=6G+L+J-4 .
 \end{aligned}
\]
Integrate forward from (1). Denote by \(\tau,\kappa,\ell\) the angle,
positive inward slope and volume distance of the resulting simple cap.
Derivatives with subscript \(r\) hold \(U,h,y,K\) fixed at (1),
including when \(y=0\).

* The critical points of \(\mathcal M\) at fixed \(K\), away from
  \(H\), correspond bijectively to
  \[
                     \tau=\tau_r=\kappa_r=0 .                 \tag{2}
  \]
  The cap of this wing is the initial regular cap of the shot.
* At any point of (2) the **full differential** on the open regular
  domain is
  \[
                       d\mathcal M=\tfrac23(1+\ell_r)\,dt .    \tag{3}
  \]
* If \(m_+(K)+m_-(K)>0\) in
  [the eventual fixed-level counts](TAIL_STABILIZATION.md), (2)
  has a solution at that same \(K\). In fact **each** connected
  component of \(\mathcal U_K\) other than the one through \(H\)
  supplies at least one.
* In the three-dimensional regular shooting domain, any component
  whose \(K\)'s are bounded away from both \(0\) and \(32/729\)
  supplies a point of (2) with
  \[
                       \ell_r=\tfrac32 U_+'(t)-1=-1/(2(3m-1))<-1 .         \tag{4}
  \]

Here the last assertion concerns a component of the open recollapse
domain, not merely a component of the two-regular-cap locus.
No exclusion of (2) or (4) is assumed. The test does not require
a transverse, or even a smooth, planar section of the stable sphere.
[Local algebra checks](verify_ads_maximum.py) accompany the proof.

## 1. Continuity, compactness and differentiability

On a nonconstant shot \(U_x\) decreases strictly by
\(U_{xx}=-U_x^2/4-3h_x^2\). By
[the reflection theorem](ADS_REFLECTION.md#2-analytic-reflection-and-the-maximum-section)
the maximum is unique, is attained at a regular endpoint with \(D\le0\)
or at a point (1), and all points (1) reach two simple caps.
The lower and upper bounds follow by projecting the compact strictly
convex disk \(D\le0\) onto the \(U\) coordinate. Its two extrema
satisfy \(D=D_h=0\), attained only at the homogeneous parameters.
Equality at either end of this projection forces a constant shot,
of which just \(H\) belongs to the open domain. At a singular
endpoint \(U\) tends to \(-\infty\).

For fixed \(K\) the domain is bounded. Approaching its boundary,
the limiting regular cap is on the sphere, hence the limiting
shot tends in the other direction to the upper homogeneous values.
This includes the constant shot \(A\) and the double end \(D\) of
the sphere theorem. On every compact interior segment the shots
converge, so \(\liminf\mathcal M\ge U_+\) by testing interior
points of the limiting shot. The upper bound gives equality.
This reasoning also applies with \(K\) varying and converging
inside the parameter range. Indeed the finite opposite simple cap
and the strict escape condition are both open there by finite flow
and the analytic cap coordinates, so boundary limits give sphere
points by [the trichotomy](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip).
The domains are uniformly bounded on a compact interior \(K\)
interval. For example the compactness argument for the regular
stable shots in
[the endpoint proof](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
uses bounds uniform on such an interval. Equivalently, the sphere
parametrization has compact image over this interval by finite
transport off the missing pole and the uniform wing estimates
at that pole. Bounded sides then obey the same coordinate bounds
as their spheres.

For the regularity assertions inside the domain, all finite cuts
and cap parameters may vary with \(t\), as in
[the cap variation](ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface).
In the inward coordinate \(\xi\) at either cap, rescaled to unit
slope there, the expansion is
\[
 U=U_c+2(1-\cos\tau_c)\log\xi+O(\xi^\eta),\qquad
 Q U_\xi=2(1-\cos\tau_c)+O(\xi^\eta) .                       \tag{5}
\]
Here \(Q\) is also rescaled and \(\eta>0\) can be fixed locally.
These estimates include first parameter derivatives by
[the cap construction](ADS_SPHERE.md#2-singular-cap-coordinates).
Thus in a converging family no maximum converging to a limiting
regular endpoint can have a limiting value higher than its
endpoint value. The logarithm contributes nonpositively there.
A limiting singular endpoint is excluded by the same expansion.
Combined with convergence on interior segments, this proves
continuity, also at \(H\), and completes the properness proof.

Away from \(H\) the unique maximizer varies continuously by the
same reasoning. At an interior maximizer take a fixed short compact
bracketing interval. The differential of the maximum is the
parameter differential of \(U\) at the maximizing point, with
position held fixed. This follows by bounding an increment of
the maximum above and below using the new and the old maximizer,
respectively. In particular a degenerate interior maximum with
\(y=0\) presents no difficulty. The same argument applies at
the always regular initial cap, giving \(d\mathcal M=dU_i\)
when it maximizes.

The other endpoint requires care when it is regular at a particular
shot and maximizes \(U\). Choose its coordinate \(\xi\) as in (5)
and denote its cap parameters by \(U_c,\tau_c\). For a parameter
increment of norm \(\delta\), the new \(\tau_c=O(\delta)\).
Evaluate the new profile at \(\xi=\delta^{2/\eta}\) to get the
lower bound
\(\mathcal M_{\rm new}\ge U_{c,\rm new}-O(\delta^2|\log\delta|)\).
For the upper bound use the new maximizing point. If positive,
its \(\xi\to0\), and comparing with the old profile there gives
\[
 \mathcal M_{\rm new}
       \le U_{c,\rm new}+O(\delta\,\xi^\eta)
\]
by the nonpositive logarithmic term and the parameter estimate
for the remainder. At zero the upper bound is immediate. Hence
\(d\mathcal M=dU_c\). For continuity of this differential, when
nearby maximizers are interior and tend to that endpoint, (5)
at \(U_\xi=0\) gives \(\tau_c^2=O(\xi^\eta)\), so derivatives
of the logarithmic term tend to zero too. The fixed-\(K\)
differential \(dU_c\) is nonzero there, since
\(dU_i+\kappa_c\,dU_c=0\) as covectors on the whole regular
shooting plane at that point, by the cap variation. This leaves
only interior maxima to consider for (2).

## 2. Rank at the maximum cut

Take the forward orientation from the maximum to the initial cap,
with \(Q=1\) at the cut, to use the wing in the theorem. Near (1)
choose a local transverse section of the energy shell
\(rp=D+p^2/4+3y^2\).

* When \(y\ne0\), take \(p=0\), with coordinates \(U,b=h,r,t\),
  using \(p_s=-3y^2\) at the crossing.
* When \(y=0\), take \(y=0\), with coordinates \(U,b=p,r,t\).
  This works by \(y_s=-D_h/6\ne0\) and one solves the energy
  for \(h\). Nearby section points need not maximize \(U\).

In both choices the map to \((U_i,h_i,\tau,t)\) at the wing cap
is locally an analytic diffeomorphism by finite transport and
the analytic cap inverse. On the hypersurface \(\tau=0\),
\(d\mathcal M=dU\) at the point in question. Moving the cut
contributes no term, by \(U_s=0\). At fixed \(t\), criticality
therefore means \(\tau_r=\tau_b=0\), with \(\tau_U\ne0\).

Let
\[
 \alpha=-\cos\tau\,dU_i+\sin\tau\,d(2\sqrt3\,h_i+4\tau),
 \quad B=1-\cos\tau-\sin\tau/\sqrt3-2/3,\qquad \zeta=\alpha-B\,dt .
\]
The variation form from the cut to the simple cap gives
\[
 -\kappa\zeta=2\,dp+6y\,dh-(r-p/2)dU+
         (-p/2+y+2r/3+2\ell/3)dt .                           \tag{6}
\]
Indeed \(q[2\,dp+6y\,dh-(r-p/2)dU]\) has derivative \(J\,dt\)
in volume, and a primitive of \(J\) is
\(Q(U/2-h)_x-2(Q_x-x)/3\), taking \(x=0\) at the cut.
The terminal value of the primitive is \(-\kappa B+2\ell/3\),
and the variation form there is \(-\kappa\alpha\).
These are the same endpoint evaluations used in
[the two-cap computation](ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface).

At \(\tau=0\), \(\zeta=-dU_i+2dt/3\) and
\(d\zeta=d\tau\wedge(2\sqrt3\,dh_i+dt/\sqrt3)\).
Put \(X=\partial_r,\ Y=\partial_b\). By (6),
\[
 dU_i(X)=0,\qquad
 dU_i(Y)=
 \begin{cases}
     6y/\kappa & (p=0\ \text{section}),\\
     2/\kappa  & (y=0\ \text{section}).
 \end{cases}
\]
Assume \(\tau_r=0\). Then \(dh_i(X)\ne0\) by the cap
diffeomorphism. The exterior derivative of (6) on \(X,Y\)
gives
\[
       \kappa_r\,dU_i(Y)+2\sqrt3\,\kappa\,dh_i(X)\,\tau_b=0 .
\]
Indeed the right side of (6) has exterior derivative zero on
this pair for either section. Thus \(\kappa_r=0\) is equivalent
to \(\tau_b=0\). This proves (2), including its converse by
uniqueness from the wing cap.

Finally at such a point put \(Z=\partial_t+a\partial_U\) with
\(a=-\tau_t/\tau_U\), so \(Z\) is tangent to the regular domain.
On \(X,Z\) the exterior derivative of the left side of (6)
vanishes. The right gives \(-a+2(1+\ell_r)/3\), proving (3).

## 3. Consequences for open domains

At fixed \(K\), if there are no points of (2), then
\(\mathcal U\) is connected and \(H_1(\mathcal U;\mathbb Q)=0\).
Indeed choose a small ball centered at \(H\) inside \(\mathcal U\).
By properness and uniqueness of the minimum, all sufficiently
low sublevels fit inside this ball. Every compact subset can
be deformed into it in \(\mathcal U\). On the compact strip of
levels from a sufficiently low value above the minimum to the
maximum of the subset, choose a smooth vector field decreasing
\(\mathcal M\) at rate at least one by a finite cover and partition
of unity. Cut it off outside a slightly larger compact strip,
with nonpositive derivative of \(\mathcal M\) throughout.
Flowing for a common sufficiently long time proves the claim,
applicable to finite sets and to supports of cycles. Thus the
[sphere formula](ADS_SPHERE.md) gives \(m_++m_-=0\).
Each component missing \(H\) must itself have a minimum by
properness, proving also the stronger component assertion.

For a component of the full open shooting domain with \(K\)
bounded away from both extremes, the closure is compact by
section 1. No point on the lower homogeneous family belongs to
this component, since the entire family is connected and covers
the parameter range. The strictly positive function
\(U_+(t)-\mathcal M\) tends to zero on its boundary by section 1,
so attains a positive maximum in its interior. Equations (2) and
(3) there imply (4). Indeed \(U_+=\log(2m^3(1-m))\) increases
strictly with \(m\), whereas \(K=8m^3(1-m)^2(1-2m)\) has strictly
negative derivative on \(1/3<m<1/2\). In fact
\(U_+'(t)=(1-2m)/(1-3m)\).
