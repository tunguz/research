# Two results on the signed departure cones

The [new annular calculation](trapping_proof.md) reuses the closed
partition and proves a stronger radius bound from the stopping areas.
The entropy obstruction below is unchanged.

The [terminal calculation](terminal.py) gives a uniform marginal radius
on the original incoming generator. A separate [entropy calculation](entropy.py)
shows why the proposed uniform entropy argument fails even with a
phase-dependent choice of interior radius on these same cones.
Both results condition on the signed transport from the cut at \(R_n\).

## 1. Exact interface to the numerical evolution

Use the [entry convention](entry.md). The normalized input of the last
signed return is \(u=.0000151x\), \(7/32\le x\le22\). For each of the
47 closed input groups let \(w\in[0,1]\) increase from left to right.
The actual time on the restart graph is
\[
 \tau=12/25+N[(1-w)p+wq]/500 .
\]
Here \(N,p,q\) are the checked group length and positive endpoint speeds.
Suppose the [signed continuum transport](../../../plan/centre_cone/bondi_stage4_clock_cover.md#evolution-and-interpolation-error)
holds for the full input allowance of each group. On each of its four or
eight parameter intervals, and each of 512 closed label cells, it provides
\[
  |\log(L/L_p)|\le e_L,\qquad |M-M_p|\le e_M .
\]
In particular the trajectory and clock come from one member of the
family. These are the last-slab bounds on the current label cells.

The [input extractor](packets.py) reconstructs the ordered hashes of
every coarse and refined slab against the pinned transport archive.
An order-\(i\) term in normalized time contributes its whole radial
coefficient vector at time one. Sum the integer vectors with zero
extension before dividing by \(2^{104}\). Retain only \(L_p,M_p\)
at each of the \(8n+1\) nodes of the final \(n=1,2\) patches. Interpolate
exactly in degree eight using each patch's own nine nodes. The hash of
the signed binary64 errors is checked against the corresponding
transport row, including the joins to the unrestricted and refined
residual tables. The [compact packet](last_faces.json.gz) is sufficient
for subsequent runs. Its hash is over the uncompressed bytes.

No archived expansion sign, arrival time or trapped radius enters either
calculation. The full archive hash covers older null data as well, but
the reader discards those fields. Reconstructing the final faces checks
their provenance. The [reconstruction](ray_residual.md) proves the residuals on the
active rows. The [comparison](signed_transfer.md) propagates their effect
under its stated kernel and continuation assumptions.

## 2. A weaker floor allows a coarser sweep

For a proposed closed interval \(w\in[j/d,(j+1)/d]\), choose its unique
patch and error tile by the left endpoint. The denominator is a multiple
of the tile and patch counts, so the right endpoint belongs to the same
closed sets. If \(j=g(d/n)+h\), the local interpolation variable lies in
\([2hn/d-1,2(h+1)n/d-1]\). Use both endpoint times. At group seams
either restart suffices even when the times differ.

Write \(A_i f(y)=\int_0^1 t^i f(ty)\,dt\), \(K=A_0L,\ E=K(1)\).
The [fixed-radius enclosure](../../../plan/centre_cone/bondi_stage4_phase_null.md)
uses \(X=yK/E,\ X_y=L/E>0\), gives the regular inner trace up to
\(Z=.057\) at \(a=.1\), and puts the restart at
\(R_b=R_n e^{-\tau}E>.01R_n\). The
[direct Picard sweep](../../../plan/centre_cone/bondi_stage4_fast_null.md)
in restart units gives \(J=r r_v<0\) at the outer endpoint at a time
\(t\le Z\) on every accepted cell. It integrates the equation
\(J_t=-\Omega^2/4\). The old signed mass-derivative comparison discussed
in the [annular audit](../audit/annulus/README.md) is absent.

Begin with \(J>0\). By outgoing Raychaudhuri a first zero anywhere
on the annulus gives a zero on the outer generator at that time.
Up to first contact \(r_v\ge0\) and \(r(t,a)=a-t\), so on that generator
\[
 r_A/R_n \ \ge\ (a-Z)R_b/R_n > .00043 .
\]
The continuation already encloses a strict negative value, and
\(r_t<0\) there. No precision on the first zero is needed. The
[characteristic mass argument](../../../plan/centre_cone/bondi_stage4_characteristic_hole.md)
then gives \(M_f>.000215R_n\) for the same complete physical launch.

The only proposals are the mesh sizes. An inconclusive direct evolution
is retried on **both** closed halves. A failure at the last level aborts
the certificate. The geometry check requires an ordered partition of
each group and exact adjacency of all groups. The following counts come
from [the recomputed partition](terminal.json).

| Denominator \(d\) | Label cells | Physical bins | Steps per clock unit | Accepted |
|---:|---:|---:|---:|---:|
| 8 | 8192 | 1024 | 6000 | 188 |
| 16 | 8192 | 1536 | 8000 | 147 |
| 32 | 16384 | 2048 | 12000 | 388 |
| 64 | 32768 | 4096 | 16000 | 140 |
| 128 | 32768 | 6144 | 24000 | 0 |

These 863 cells replace the 2,912 terminal cells in the 47 groups
**for the exponent only**. They retain the earlier group-specific
transports. The omitted terminal fan is outside the interval needed by
the entry proof. The latest certified negative endpoint was \(13/240\).
The table counts accepted cells, excluding failed proposals.
Checking the partition by itself cannot establish a sign. The runner
repeats the directed sweeps. It assumes the interval code's binary64
rounding, subnormal and compiler conditions, as well as the core
continuation and fixed-radius comparison lemmas.

## 3. The quarter-phase entropy is nonpositive on the whole cone

For the normalized phase \(1/4\) use \(z=.0362\mu^{-1/4}\),
\(x=z/(.0000151\mu)\). With \(\mu\) even in the wider interval
\(100.153465564052\pm10^{-12}\), the label is in group 8,
\(8/64<w<9/64\). It is reached, for example, by
\(p_n=z/(\eta\mu^n)\) for sufficiently large \(n\) in the entry proof.
The following bound is for the *entire closed tile*, including the
transported errors.

Use the same \(L,M,K,E,X\). Put \(s=A_1(KM/L)\). In restart units the
scalar derivative is \(N=\psi_X=Es/K^2\). The optical constraint
\(\partial_X\log g=2XN^2,\ g(0)=1\) gives
\[
 \partial_y\log g=2y Ls^2/K^3,\qquad
 D=(1-2m_H/X)^{-1}=\frac{gK}{A_0(gL)} .
\]
The second identity follows by changing variables in
\(\bar g(X)=X^{-1}\int_0^X g(u)\,du\). It is regular at the axis.
In particular this upper-bound calculation needs neither the inverse
radius chart nor any untrapped evolution after restart.

The checker encloses the polynomials on 16,384 closed intervals of \(y\),
inflates by the signed errors, then uses positive radial moments.
For piecewise constant lower and upper data each normalized moment is
monotone between consecutive grid points. Enclosing both endpoints
therefore covers the entire cell. For the log integral the exact weight
on cell \(i\) is \((2i+1)/16384^2\). Positivity permits the hull of
endpoint integrals. The implementation uses the existing padded prefix
sums and interval exponential. The checked upper bound is
\[
 1\le D\le1815582534760119/562949953421312<7/2 .
\]
Now \(f(D)=D-1-2\log D\) is convex, \(f(1)=0\), and
\(f(7/2)<0\) by the Arb check. Hence the
[radial entropy identity](../../../plan/centre_cone/explicit_algebra_variational.md#7-a-universal-entropy-ceiling-and-a-dynamical-barrier)
implies
\[
 (B^2 Y(B))'=B[f(D(B))-8m_{\rm scalar}(B)^2]\le0 .
\]
Regularity gives \(B^2Y(B)\to0\) at the axis. Therefore \(Y(B)\le0\)
for **every** \(0<B\le1\). The proposed positive clock threshold
fails for every admissible core and every truncation on this restart.
The dissipation identity excludes earlier cuts along the same generators.
It leaves later regular cuts open. This obstruction is independent of
the positive trapping proof in §2.
