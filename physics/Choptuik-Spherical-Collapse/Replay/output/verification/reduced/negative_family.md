# Negative transfer for the fixed transverse family

[Checker](negative_family.py) · [Guarded transport](negative_family_sweep.py) ·
[Record](negative_family.json) · [Ray and boundary data](negative_family.gz) ·
[Tests](../../../tests/test_reduced_negative_family.py)

Use the same rising turn, physical family and initial generator as in the
[positive transfer](family_proof.md). For every sufficiently small
\(p<0\), put
\[
 t_j=\eta p\mu^j=-u_j,\qquad R_j=R_0 e^{-jT},\qquad
 W_j=(-1)^jw(jT,\cdot).
\]
Take \(d=0.0000151,\ U=24d=0.0003624\) and choose any \(n\) with
\(u=u_{n-1}\in[U/\mu,U]\). Then the inner solution is regular through
\(R_n\). For each closed group containing \(x=u/d\), the distance
from \(W_n\) to the reflected polynomial in §4, in the norm
\(\|a\|_{q_w}=\sup |a|/q_w\), is bounded by the group's `q_error`.
All 14 launches use four predecessor comparisons. Even adding
\(41\cdot10^{-14}\) in this norm costs less than .975 of the respective
[prefix allowance](negative_core.md). The maximum is on group 13.

There is also **one set of 516 boundary enclosures** valid at every
earlier turn \(0\le j<n\) and on RT itself. This includes all intermediate
times and the moving section. It supplies the prior strips for the
[exterior comparison](negative_exterior.md). No gluing, choice of an exit
ray or summation of errors over a diverging number of turns is required.
The parameter neighbourhood in this assertion is existential.

## 1. Sign of the actual trajectory

The [section identities](section_proof.md) give
\(\eta=\Lambda\mathcal J Z=\Lambda\mathcal J D\),
\(|\eta-1|<2.32\,10^{-15}\), where \(Z\) is the fixed initial direction,
\(D\) is the refined rational direction and \(\Lambda\) is normalized
on the growing eigenvector \(v\). Put \(V=\mathcal J^{-1}v\),
\(f=w_*(0,\cdot)\), and
\[
 G(t)=P+tD+t^2Q_2,\quad
 m=100.15346556405219474910905,\quad
 \mu_\pm=m\pm5.50\,10^{-14}.
\]
Here \(P,Q_2\) are the rational RT and quadratic templates.
The [source](source_proof.md), [common slope and embedding checks](family_proof.md#1-initial-direction-and-the-small-trajectory)
give \(100<\mu_-\le\mu\le\mu_+\),
\(\|f-P\|_{q_w}\le B=41(2\,10^{-39})\) and
\(\|V-D\|_{q_w}\le105\epsilon\), \(\epsilon=2.62\,10^{-17}\).
These input calculations concern the tangent at zero.

In [the small-trajectory proof](operator_transfer.md#7-one-real-family-up-to-the-first-quantitative-reset)
use \(|p|,u_j\) for sizes, keeping \(p\mathcal J Z\) as the actual initial
variation. The linear term is
\(t_jv+p A^j(\mathcal J Z-\eta v)\), with the parenthesized vector in
\(\ker\Lambda\). Its transient is bounded by \(C|p|80^j\).
The remaining errors are bounded by
\(C\sum_{l<j}\mu^{j-1-l}u_l^2\le C u_j^2/[\mu(\mu-1)]\)
by the same sup and slope induction. Thus for \(u_j\) sufficiently small,
\[
 \|W_j-f\|_{q_w}\le C u_j,\qquad
 E_j=\frac{\|W_j-f-t_jV-t_j^2Q_2\|_{q_w}}{u_j^2}
 \le C_1+C_2(80/\mu)^j/u_j.
\]
The scalar sign in \(W_j\) restores the rising orientation once at each
fixed radius clock. The growing multiplier of this map is positive, so
the actual label on every restored launch stays negative.

## 2. Reset on the later side of the clock

For \(b=6\,10^{-6}\) the signed step is
\[
 K_0\ge1,\quad K_0u_j\le b,\quad E_j\le .02 K_0
 \quad\Longrightarrow\quad E_{j+1}<.015 K_0.                 \tag{1}
\]
Here are the dependencies when extending the [moving-section argument](family_proof.md#2-proof-of-the-moving-section-estimate)
to \(t=t_j\in[-b,0]\).

* In [the shape residual](shape_residual.py), `bounds` and `higher`
  use separate coefficient norms and weights \((2^{14}b)^i/b^2\)
  for each degree \(i\ge2\), including the jumps. On either side these
  bound the quotient after taking out \(t^2\). The exact base and
  first variation cancel the first two coefficients identically.
* In [the forcing calculation](forcing_kernel.py) the raw field
  majorant has nonnegative coefficients \(P_0\). Replacing the first
  two orders uses \(P_1=P_0+e_0+e_1 z\) with nonnegative error bounds
  in \(z=|t|\). Every product difference between majorants has
  nonnegative coefficients. Its terms of degrees at least two can
  therefore be evaluated at \(b\) after division by \(z^2\).
  The field radii use \(P_1(b)-P_0(0)\), symmetric around the
  zero-node polynomial. Displacement from the exact center costs
  only the nonconstant terms and the first-order replacement, also
  bounded by this radius.
* [The common Jacobian check](shape_kernel.cpp) reconstructs the
  exact RT center from the zero node and the dual allowance, then
  multiplies the density by \(\exp([-z,z])\) and widens the momentum
  in both directions. The record verifies radii greater than
  \(10^{-4}\) for both and shared matrices on 1,032 substeps.
  [The swept maxima](mass_tubes.py) for the homogeneous and forced
  nonnegative responses \(A_h,F\) are below 38 and .000208.
  The additional error costs \(K_0t^2(F+.02A_h)\), with
  \(K_0t^2\le b^2\). Even the displacement plus
  \((100+\max F)b^2\) is below .000047646. These are full-path
  checks. First contact stays strictly inside the signed domain.

The clock and the final transfer require new real intervals. In
[the root check](phase_reset.py) the clock is \(S=\tau-\log E\) for
\(E=\int_0^1 L\,dy\). Write \(B_E\) for its base mean density and
\(B_E+tE_1\) for the surrogate mean at the same time. On
\([.513140,.513146]\) the candidate root \(\tau_*+\lambda t\)
satisfies the inclusion
\[
 \lambda\in
 \frac{E_1/(B_E+[-b,0]E_1)+[-b,b]\max(F+.02A_h)_Z}
      {1-B_{E,\tau}/B_E}.
\]
The log-density error divided by \(|t|\) costs at most
\(K_0|t|\max(F+.02A_h)_Z\). The denominator uses the entire time
window independently of the numerator. At either endpoint the same
mean-value comparison gives the sign of \(S-T\), since all candidate
locations are strictly internal. Monotonicity gives the unique
crossing. The new bounds are
\[
 -.795502<\lambda<-.795422,\qquad
 .51314013802<\tau<.51314491128.
\]
The shift for a negative label is **later**. The interval for the
exact reset in `family_proof.reset_transfer` now uses \([-b,0]\) in
every signed occurrence, also in the outgoing derivative
\(f'+\mu t(V'+\mu t Q_2')\). Its squared range includes \(K_0t^2\).
The zeroth- and first-order cancellations use the signed eigenvalue
and hold for both signs of \(t\). The common RT third derivative
estimates are taken from the background component of the family
record. The nominal quotient and perturbation row together cost
less than \(92.227K_0t^2\) on 32,768 closed cells. Dividing by
\(\mu^2\) gives a coefficient below .0092, proving (1).

## 3. Uniform entry and four finite comparisons

The intervals of \(|p|\) are
\([U/(\eta\mu^n),U/(\eta\mu^{n-1})]\). They meet exactly.
Take \(.02K_0>C_1+1\), \(K_0\ge1\), and let \(m_0\) replacements
\(K\gets\max(1,.8K)\) bring \(K\) to one.
Choose \(k>m_0+6\) sufficiently large, then put \(i=n-k\).
The size through \(i+m_0+4\) can be made arbitrarily small by this
choice, uniformly in \(n\). Impose the qualitative range, the early
tolerance specified below and \(K_0u_{i+m_0}\le b\). Now
\(u_i\ge U/\mu^k>0\), so the transient in \(E_i\) is eventually below
one uniformly. Apply (1) from \(i\), using \(.015<.8(.02)\).
Once \(K=1\), \(u_{n-2}\le U/\mu_-<b\) permits all remaining
resets through \(n-1\). In particular \(E_j<.015\) for
\(i+m_0+1\le j\le n-1\).

For any \(i+m_0+5\le j\le n-1\), compare the four predecessors
from \(j-4\) through \(j\) with polynomial labels starting at
\(-u_j/\mu^4\) and multiplied by \(m\) at each step. Write
\(h_4(v)\) for the price for \(u_j\le v\) obtained by the
[exact rational recurrence](family_proof.md#3-from-the-small-packets-to-the-finite-wave).
Start with \(r=v/\mu_-^4\) and \(h=B+105\epsilon r+.015r^2\).
At each step use
\[
 h\gets A(h+B)+F_0r^2+D_0\,10^{-28}+J_w(r)+J J_c(r),
 \qquad r\gets mr .
\]
The \(J_w,J_c\) are the unsigned degree-nine function and clock
prices plus their disk tails. The terminal detuning adds
\[
 B+v\max\{(m/\mu_-)^4-1,1-(m/\mu_+)^4\}
 (\|D\|_{q_w}+(v+r)\|Q_2\|_{q_w}).
\]
All prices are increasing in the input majorant. Signed physical
coefficients are summed before taking norms.

[The graph](graph_residual.md) is reconstructed on
\([-3.63\,10^{-6},0]\) with the signed outgoing argument \(mt\).
Its proposed clock lies in \([.51314013824,.51314302580]\), over
\(10^{-7}\) inside \([.5131400,.5131432]\). The function coefficients
are reweighted on the **new physical image**. The disk is unchanged
because it is centered at zero. The resulting bounds on
\((A,F_0,D_0,J)\) are \((1489.532,.013786,462.834,131.033)\).
Each predecessor passes the domain and clock inequalities, including
the signed segment and the \(10^{-10}\) clock and field bounds.
On every finite comparison the bounded \((\log L,M)\) enclosures give
continuation by the [characteristic argument](wave_proof.md).
In particular \(L>0\), and the relabeling at the true clock is
increasing and fixes the edge. Uniqueness identifies the developments
when two comparisons use different packets for one physical return.

Thus \(\|W_j-G(-u_j)\|_{q_w}\le h_4(U)<1.856\,10^{-12}\) on these
turns. Through \(i+m_0+4\) impose this same upper allowance by the
qualitative \(O(u_j)\) estimate in §1 and \(B<h_4(U)\). This explains
the early tolerance used in choosing \(k\). On the last return the
sharper value \(h_4(x_+ d)\) is available for every group with right
endpoint \(x_+\). At zero amplitude the base error alone suffices.

## 4. The last signed return and all earlier boundary values

Use \(\theta=2u/U-1=x/12-1\) with the nine labels
\(-lU/8\), \(0\le l\le8\). [The cut residual](negative_cut.py)
certifies the 129 proposals over the entire parameter interval,
including the launch quotient from the **refined** negative template.
For the first three momentum rows the constant and divided prices
replace the undivided prices. The [sweep](negative_family_sweep.py)
authenticates these actual charges and all 1,161 raw packets against
that reconstruction.

* On each of 516 steps and 1,024 radial cells the independent
  [range checker](range_kernel.md) reconstructs the seven field boxes.
  The two source columns are checked against the actual comparison,
  and the third has zero forcing. The [Jacobian](jacobian_kernel.md)
  is independently rebuilt entry by entry on the \(10^{-4}\) segment
  with radial defect allowance \(2^{-19}\).
* [Integer transport](transport_kernel.py) checks the matrix actions,
  initial fields, jumps, incidences with 4,096 origins, and each
  accepted tube and endpoint. There are 1,548 channel updates and
  6,492,782,592 matrix products. At input distance \(h\) the
  log-density and momentum errors are bounded by the nonnegative
  channels \(C+(u/U)B_s+h A_s\). Their combined swept maximum, even
  using \(h=10^{-11}\), is below \(4.233\,10^{-10}\).
  This strictly closes the comparison on every turn in §3.
* The same range checker encloses all eight constrained quantities
  again on a narrower segment of radius \(2^{-23}\) with radial
  allowance \(2^{-30}\). Both are strict by the charged residuals and
  the just proved swept bound. In units of the instantaneous label
  scale \(a\), let \(r'=r/a\), \(N=a\psi_r\), \(w'=a h_r\).
  The extra arrays in `negative_family.gz` give outer-cell intervals for
  \(q=r'N, k=g/\bar g-1, Q=r'w'\), intersecting with \(k\ge0\),
  and the supremum bound on \(|Q|\) over all radial cells.
  Restore \((-1)^j\) on \(q,Q\) in the physical orientation.
  These arrays cover each preceding return individually, including
  RT, through its actual clock. The exterior inequalities allow both
  signs. Their use requires no scalar additive constant.

For the true section the final-slab errors are the maxima over its
four substeps. The signed targets \(V_\theta\) interpolate the nine
reflected cut files directly. At a label \(y\) set \(K=A_0L\),
\(E=K(1)\), \(X=yK/E\), \(S=\tau-\log E\). The node residuals are
\[
 S-T,\qquad EM+L^2 V_\theta(X).
\]
The plus sign incorporates reflection at the output. Apply the
[integer composition and ninth-order remainder](family_proof.md#the-nine-node-graph)
on \([.51313,.51344]\) with these negative nodes. Across the full
strip \(L>.218, E>.29, S_\tau>3.304\) on the proposal. Its time lies
more than \(9\,10^{-6}\) inside the strip and the actual time displacement
is below \(3.027\,10^{-10}\). The continuous clock and wave residuals
before moving the section are below \(1.71\,10^{-19}\) and
\(7.694\,10^{-18}\). The same secant and two-integral differential
as for the positive cut now give
\[
 \|W_n-V_\theta\|_{q_w}
 \le 4.229\,10^{-16}+1.918\,10^{-11}\,u/U+1680.849\,h_4(x_+d).
\]
The record uses the unshortened outward prices. There is no subgroup
refit. The launch and all nine targets are on the fixed incoming ray,
with physical radius unit \(R_n\) after the change of labels.
Since \(15/64<24/\mu_+\), the 14 closed groups cover every required
phase. The extra allowance uses \(1/q_w<41\) at the reflected cut.

## Replay and scope

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
p=output/verification/reduced
.venv/bin/python -B "$p"/negative_family.py
.venv/bin/python -B "$p"/negative_cut.py
.venv/bin/python -B "$p"/negative_family.py --rebuild
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_negative_family.py
~~~

The first command uses the archived sweep, recomputing both signed
physical graphs and the reset. The next two independently repeat the
polynomial charges and guarded transport from `tmp/stage4-late` and
`tmp/stage4-negative`. The transport additionally checks the whole
bundle for equality. `inspect()` checks hashes and repeats the scalar
comparisons and joins. All modes rely on the common RT, tangent,
small-return and [arithmetic](machine_kernel.md) results. The same
positive transfer record supplies its all-phase RT derivative maxima.
This argument ends at the launch, with the earlier physical boundary
enclosures as a second output. Later decay and global exterior
continuation are separate implications.
