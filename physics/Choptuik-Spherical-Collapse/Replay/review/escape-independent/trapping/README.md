# Independent positive crossing and mass lower bound

[Certificate](certificate.json) · [Fresh leaves](leaves.json) ·
[Raw face reader](faces.py) · [Exact comparisons](proof.py) ·
[Native solver](crossing.cpp) · [Arithmetic](interval.hpp) ·
[Tests](test_trapping.py)

**PASS_GIVEN_SIGNED_RESTART.** Let \(R_n\) be the earlier cut radius in
the [Stage 4 theorem](../../../paper/four_stage_audit/positive.tex).
Use the increasing incoming radius label on the same generator, and the
orientation of the reflected scalar. Assume the signed history reaches
each prescribed end cut with smooth compatible data satisfying, everywhere,
\[
       |\log(L/L_p)|\le 1/2000,\qquad |M-M_p|\le 1/2500 .           \tag{1}
\]
The two approximate fields are defined below. These are simple uniform
sufficient conditions. The early and late transport arguments must prove
them for the physical family. This solver supplies the implication from
(1), with no upstream error arrays, proposed crossing times, previously
selected phase leaves, final-face tables or reference trapped surfaces.

On every applicable cut there is a strict trapping point and an earlier
unique zero of expansion on the selected generator in the continued
patch. With \(R_b\) the restart radius, \(r_A\) the marginal radius
and \(M_B\) the Bondi mass on escaping cuts from a complete launch, we get
\[
  R_b/R_n>.011083263,\quad r_A/R_n>.00340118,\quad
  M_B/(R_0p^\gamma)>.02510 .
\]
The last inequality assumes the matched parameter and spectral bounds
in §5. It passes to the final limit with a uniform positive margin.
The existence of a complete launch and escaping cuts and the exterior
upper bound have separate proofs.

| Check | Result |
|---|---:|
| Raw terminal polynomial proposals | 575 |
| Closed groups, polynomial patches, fresh closed intervals | 47, 66, 994 |
| Time steps, accepted cell inclusions | 786,353 and 2,745,951,153 |
| Extra local proposals before strict inclusion | 55,340,993 |
| Smallest core tube slack | \(>1.17\cdot10^{-6}\) |
| Largest \(\alpha\) | \(<.106075\) |
| Minimum annular \(S,\mathcal H\) | \(>.002121,\ >.04633\) |
| Maximum annular \(\lvert q\rvert\) | \(<7.187\) |
| Latest crossing witness | \(z\le13737/256000\) |
| Outer \(J\) at all witnesses | \(<-10^{-6}\) |

## 1. Defining the inputs

For \(x=t_{n-1}/.0000151\), use 47 adjacent intervals, starting at 22
and descending by the widths in [the face reader](faces.py), down to
\(7/32\). In each interval \([l,h]\) use \(\omega=(x-l)/(h-l)\).
In `tmp/stage4-clock/<group>` use the last time slab of node 0
to identify the integer count \(N\). The two rational speed proposals
have denominator \(2^{24}\). To recover their numerators from the raw
fields, at nodes 0 and 8 evaluate \(1000 L_t/L_y\) at normalized
time zero and \(y=0\), multiply by \(2^{24}\), and round to nearest.
The formal relation is motivated by \(1000 L_t-\beta L_y=0\) there.
The resulting rationals are definitions of the clock. Their correctness
for the orbit is tested by the transport residuals. The times used here are
\[
 \tau=12/25+N((1-\omega)\beta_l+\omega\beta_h)/500 .
\]
The schedule and ordered input digests are in [the atlas](atlas.json).

The first two fields on each node are ordinary Chebyshev expansions in
\(2y-1\) with time powers. Sum each time column at the right endpoint
and use integer scale \(2^{-104}\). On unsplit groups the nine nodes
are \(0,\ldots,8\) at \(\omega=i/8\). On split groups the consecutive
17 nodes use original indices for even numerators and the extra
half-step data for odd numerators, with nine nodes per half. The
numerical proof uses dyadic subintervals \([j/d,(j+1)/d]\) contained
in individual patches. For each such interval define
\(u=2d\omega-2j-1\). Build each cardinal polynomial as a rational
product in \(u\), test all 81 interpolation conditions and use an
integer matrix after clearing denominators. This defines \(L_p,M_p\).
Do not infer any error bound from the sizes of the coefficients.
Group seams may have different clocks. The two closed computations
there apply separately.

## 2. Relabeling without differentiating an error bound

Write \(K=A_0 L,\ R=yK,\ E=R(1),\ X=R/E,\ D=M/L\), where
\(A_i f(y)=\int_0^1 t^i f(ty)\,dt\). In units \(R_b=R_n E e^{-\tau}\)
one has
\[
 W(X)=EM/L^2,\qquad n(X)=\psi_X=\frac E{R^2}\int_0^y R D
       = E A_1(KD)/K^2 .
\]
Indeed \(X_y=L/E>0\) and \((X^2 n)_X=XW\), with zero integration
constant at the regular axis. Constrain the perturbed \(E\) also by
the integral of the phase polynomial times \(\exp(\pm1/2000)\).
The integral of mode \(j\) is \(1/(1-j^2)\) for even \(j\) and zero
otherwise, by the elementary cosine substitution.

For both the phase path from \(u=0\) and a linear path in \((\log L,M)\)
to the physical member, use the variation at fixed \(X\).
\[
 \dot n=(W-n)\dot E/E-W\dot K/K
        + E A_1(\dot K D+K\dot D)/K^2 .
\]
The moving endpoint term follows from \(L\dot y=X\dot E-\dot R\)
with dotted integrals at fixed label. The formula is regular through
zero. On the second segment sharpen it away from zero by putting
\[
 P(y)=\int_0^y D,\quad A=P-X((1-X)W+Xn),\quad B=P+XW .
\]
Substitute \(\dot D=\dot M/L-D\dot L/L\) and reverse the integration
in the \(\dot R\) term. Besides \(E A_1(K\dot M/L)/K^2\), the result is
\[
 (W-n)\int_y^1\dot L/E+
 \frac1{X^2E}\int_0^y(A(y)-B(s))\dot L(s)\,ds .
\]
On 512 label blocks take absolute values after differencing the
coefficients and include the full diagonal block. Intersect the two
variation bounds. Use both segment magnitudes with the midpoint
value and intersect again with the direct enclosure. Each of the
three paths has its own radius image. On each physical cell take
the hull over all intersecting closed inverse-label cells. The maps
are increasing, so once a later label has lower radius beyond the
cell all remaining labels are excluded. Both signs of the global
scalar are admitted by symmetry.

### Integration over label cells

For a label cell of length \(h\), the Chebyshev variable has half-width
\(h\). At the phase midpoint use the radial midpoint value, its first
derivative times the symmetric half-width, and second derivative
coefficient sum times \(h^2/2\). For phase power one use the first
derivative coefficient sum as a Lipschitz constant. For higher powers
use the coefficient sums with and without their degree factors to bound
the value and the phase derivative. For a uniform grid the normalized
average \(A_0\) of a step bound is between its two endpoint averages.
The same holds for \(A_1\), with weights \((2i+1)/(2(j+1)^2)\)
on cells \(0\le i\le j\) at the right edge of cell \(j\). This follows
by integrating each constant bound and taking the partial cell, whose
average has a constant term and a multiple of the inverse first or
second power of the endpoint. The first cell uses the limiting average.

A useful independent tightening is available at the phase midpoint.
Evaluate \(R=\int L\) and \(J_m=\int R D\) at edges using the midpoint
rule with remainder in \(h^3 f''/24\) on every cell. The derivative
coefficients in the radial variable include a factor two per derivative.
Use
\[
 D'=(M'-DL')/L,\quad D''=(M''-DL''-2D'L')/L,\quad
 (RD)''=L'D+2LD'+RD'' .
\]
Half-cell integrals use interval values directly. Off the axis, extend
\(E J_m/R^2\) from the midpoint with derivative
\((W-2n)L/R\) evaluated on the coarser whole cell. This calculation
differentiates only the explicitly known midpoint polynomial fields.
It sharply reduces the accumulated interval width before the two
fixed-radius variations.

## 3. Smooth central part

In restart units fix the incoming seam at original radius \(a=1/10\).
Use \(z=a-r(z,a)\), \(H=a-z\), increasing time to \(Z=.057\), and
put \(y=r/H,\ U=(r\psi)_{rr},\ k=A_1U\). With
\(g=\exp(2\int_0^r s k^2\,ds)\), \(G=g/\bar g(H)\),
\(b=\bar g(r)/\bar g(H)\), where bars are radial means, set
\(D_c=2A_2(k^2 G)\). The normalized constraint is \(b_r=r D_c\).
Incoming derivatives in this gauge have \(r'=-b\). The normalized
transport and the scalar trace at the seam give
\[
 y'=(y-b)/H,\qquad U'=Hy F,\quad
 F=D_c(2U-3k)+2G k^3,\qquad
 p_c=\psi_z(z,a)=\int_0^1 b k\,dy .
\]
These are obtained by commuting the incoming derivative with the
radial derivative, using \(b_{rr}=2Gk^2-2D_c\) and
\((r\,d\psi/dz)_r=bk\) along the incoming rays. The initial profile is
\(U(0,y)=W(ay)\). For classical continuation, the averages commute
with differentiation with one additional power of the integration
variable per derivative. At each order the differentiated equation
bounds that derivative linearly given lower orders. Since \(H\) stays
positive, the standard local characteristic continuation argument
therefore applies as long as \(U\) stays bounded. The axis is outflow
and the seam is characteristic.

For a proposed interval tube \(T\), take \(k\in T/2\),
\(g_+=\exp(a^2\sup |k|^2)\), \(G\in[1/g_+,g_+]\),
\(D_c\in[0,2g_+\sup |k|^2/3]\). Strict inclusion of the initial hull
plus \([0,Z(a-Z/2)]F\) in \(T\) rules out first contact. With
\(\alpha=a^2\sup D_c<1\), one has
\((b-y)/(1-y)\in[1-\alpha,1]\) by integration from the seam.
Thus the characteristic foot obeys
\[
 (1-y)H/a\le 1-y_0\le(1-y)(H/a)^{1-\alpha}.
\]
Also the integral of \(Hy\) on this path lies between \(yz(H+z/2)\)
and \(z(Hy+z/2)\). The lower bound uses decreasing \(y\), the upper
uses radial speed at most one. Apply the signed force to this interval
and add the hull of all possible initial cells, for each of 512 spatial
cells and 64 time strips. Since \(g(r)\le1+(r/a)^2(g_+-1)\) by
convexity, \(b\ge\beta=1/(1+(g_+-1)/3)\). Reverse integration in
\(p_c\) to put \(U(y)\) against a weight in \((1-y)[\beta,1]\).
Integrate \(1-y\) exactly on each cell. This supplies the seam data.

## 4. A regular annulus through the crossing

Relabel the initial incoming rays by \(v=X\). The metric is
\(-e^q dz\,dv+r^2 d\omega^2\). Write \(e=e^q/4\),
\(S=r^2,\ J=rr_v,\ V=r\psi_v,\ \mathcal H=-rr_z,\ \mathcal Z=r\psi_z,\ B=q_z\).
The trace in §3 fixes \((\mathcal H,\mathcal Z,B)=(H,Hp_c,-2Hp_c^2)\)
at the seam, since \(r_z=-1\) there and the incoming constraint holds.
The corner and initial fields are
\[
 q_c=\log\!\left(\frac{4a}{\int_0^a
                 \exp(-\int_v^a 2s n(s)^2\,ds)\,dv}\right),\qquad
 (S,J,V,q)|_{z=0}=(v^2,v,vn,q_c+\int_a^v2s n^2\,ds).
\]
In fact the corner ratio is \(4g(a)/\bar g(a)\), and the initial
constraint is \(q_v=2v n^2\). Both integrals use the exact weight of
\(2s\) on each bin and include every partial charge.

The two integrated systems are
\[
 \begin{aligned}
 (\mathcal H,\mathcal Z,B)_v&=
 \left(e,\mathcal H V/S,2(e-\mathcal H J/S-2\mathcal Z V)/S\right),\\
 (S,J,V,q)_z&=(-2\mathcal H,-e,-J\mathcal Z/S,B).
 \end{aligned}
\]
Each time step is enclosed on every radial bin and separately at \(v=1\).
A trial slope on a bin gives a state tube by adding that slope times
\([0,\Delta z]\) to the entering box. Compute the three radial derivatives
in order. Each integral inside its bin uses the width \([0,\Delta v]\),
with zero at the separate outer point. Accept only if the four resulting
time slopes are strictly interior to the trial and the tube has
\(S,\mathcal H>0,\ |q|<8\). Failed local estimates change only the
proposal. Accepted radial increments use the full width to reach the
next bin. The next time face uses the enclosed slopes on the full time
step. The time partition refines all 64 seam strips.

At each step these inequalities give an invariant product of conditions
on continuous profiles. Values on shared edges satisfy both incident
conditions. The integral vector field is Lipschitz since the denominators
are bounded away from zero. Iteration of its time integral converges
by the factorial bound for iterated Volterra integrals. Thus a unique
solution has the certified next face. Differentiation of the radial
integrals gains one spatial derivative. Successive differentiated
equations give smoothness and match the inner solution by uniqueness
along the seam.

The equations transport \(S_v=2J\) exactly, and the scalar derivatives
\(V/r,\mathcal Z/r\) are compatible. They imply
\[
 rr_{zv}=-e-r_zr_v,\qquad
 r\psi_{zv}=-r_z\psi_v-r_v\psi_z,\qquad
 q_{zv}=-2r_{zv}/r-4\psi_z\psi_v .
\]
For \(C_i=r_{ii}-q_i r_i+2r\psi_i^2\), differentiate to obtain
\((r C_v)_z=-r_v(2r_{zv}+r q_{zv}+4r\psi_v\psi_z)=0\)
and the transposed identity. Thus both constraints hold throughout.
No division by the outgoing derivative occurs. Where the physical
launch extends past the generator, the same integral equations give
a short outer collar. Indeed on this compact time slab the radius at
the edge is bounded below, the radial increments on a collar are
bounded by a constant times its width, and time Grönwall prevents
exit from a fixed regular neighborhood for small enough width.

## 5. Correlated radius and mass estimates

At \(v=1\) the initial \(J\) is one, \(J_z=-e<0\) and \(S_z<0\).
The strictly negative endpoint gives the unique intervening zero and
then strict trapping. The preceding regular signed evolution has
positive outgoing Jacobian. If \(s_I\) is the lower stopping square
on the leaf, \(E_I\) the lower integrated density, and \(\tau_I\)
the largest of the two affine endpoint times, then
\[
 \frac{r_A}{R_n}>\sqrt{s_I} E_I
       \sum_{k=0}^{23}\frac{(-\tau_I)^k}{k!}.
\]
The exponential remainder is positive. Keep these three factors
together before rounding down the radius.

In physical units the mass and its fluxes are
\[
 m=\tfrac12r+rr_zr_v/(2e),\quad
 m_z=-r_v(r\psi_z)^2/e,\quad m_v=-r_z(r\psi_v)^2/e .
\]
Differentiate the first identity and insert the mixed equation and
constraints to obtain the last two. Raychaudhuri prevents an escaping
cut from containing any zero of \(r_v\). Each escaping cut therefore
precedes the marginal event. Its mass at infinity is at least the
mass on this generator by the radial flux sign, and that mass is at
least \(r_A/2\) by the other flux sign up to the zero. This uses no
assumption of stationarity after trapping.

Use the spectral and orientation premises \(\mu\le100.154\),
\(\eta\ge1-1.12\cdot10^{-15}\), \(\gamma\ge37/100\).
The launch relation gives
\[
 \frac{R_n}{R_0 p^\gamma}
   =\left(\frac{\eta}{.0000151\mu x}\right)^\gamma.
\]
Bound \(x\) by the upper endpoint of the same closed leaf. Check that
the resulting base exceeds one. Compute the squared radius and then the
100th power of the mass lower bound as rationals, using integer
comparisons to round both roots down in units \(10^{-10}\).
Only then minimize over all leaves.

## 6. Arithmetic and reproduction

The Python driver uses rational arithmetic and FLINT integer matrices.
Each coefficient endpoint and error budget is checked by integer cross
multiplication after conversion to binary64. The directed solver requires
IEEE binary64, gradual underflow, a compiler respecting dynamic rounding
and no contraction or reassociation. It checks the environment on each
leaf and rejects overflow, invalid arithmetic and division by zero.
Lower bounds are computed by negating upward-rounded values of the
negated expressions. Multiplication branches by both signs, including
negative scalar factors. All reciprocals require positive denominators.
For the exponential on \([0,8]\) divide by 128, evaluate the degree-eight
Taylor polynomial using integer numerators and denominator \(8!\),
add \([0,2^{-53}]\) then square seven times. Indeed
\(e^{1/16}/(16^9 9!)<2^{-53}\), using \(e^{1/16}<16/15\).
Use reciprocal for negative arguments. Logarithm endpoints are
proposals from the math library checked by strict exponential inequalities.
The native solver emits 17 significant decimal digits under nearest
rounding. Python recovers the binary endpoints before the final exact
comparisons.

[The tests](test_trapping.py) exercise 4,096 sets of primitive intervals,
including mixed signs, multiplication by \(-2\) and subnormals. They
include vacuum and a nonzero exact solution with either sign for the
annular equations, with prescribed inner trace. In that test set
\(c=\pm4/9,\ d=2c^2,\ \lambda=18/7,\ w=\lambda v,\ w_0=\lambda a\),
\(u=w_0-\sqrt{4H^2+d w_0^2}\). Direct differentiation gives
\[
 S=((w-u)^2-dw^2)/4,\quad J=\lambda((1-d)w-u)/4,\quad
 V=-\lambda c u/(4\sqrt S),\qquad q=\log(\lambda u').
\]
These solve the annular equations with \(p_c=cw_0/[H(w_0-u)]\),
zero initial \(n\) and \(q_c=\log4\). All four outer fields are
checked after 256 steps. Additional tests use a real leaf and its
scalar reflection, a missing leaf, incorrect signs and excessive
budgets.

Run from the repository root. The second command redoes the full
calculation. The third only checks the raw inputs, saved endpoints,
coverage and rational comparisons.

~~~sh
.venv/bin/python -B review/escape-independent/trapping/faces.py
.venv/bin/python -B review/escape-independent/trapping/proof.py --workers 4
.venv/bin/python -B review/escape-independent/trapping/proof.py --check
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/escape-independent/trapping
~~~

Use `--write` on the first two scripts to regenerate the records.
An optional `--errors PATH` checks 47 ordered pairs of externally
established rational upper bounds as JSON strings, against (1). The
default proof gives the implication with the uniform premise (1).
The raw-file count is for the crossing part only. An isolated full
rebuild supplied only the five code/atlas files in the certificate
and 575 raw compressed polynomial files, with the same leaf output.

The [leaf file](leaves.json) has one ordered list per group. Within a
group each row contains \(j,d\), the three grid sizes (label cells,
annular bins, steps to .057), actual steps, retries, lower \(E\),
upper \(\alpha\), core slack, lower \(S,\mathcal H\), upper \(|q|\),
the stopping intervals for \(S,J,V,q\) in that order, then three
integer floors in units \(10^{-10}\) for restart, marginal radius and
mass coefficient. A retry count refers only to local slope proposals
on accepted leaves. Rejected trial phase covers are discarded and
replaced by their certified children.
