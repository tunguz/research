# From the compact family to the signed cut

The [independent family proof](family_proof.md) recomputes the moving
section bounds and the two predecessor recurrences for the actual member.
The original entry comparison below retains the earlier allowances.

[The checker](entry.py) verifies the scalar inequalities in the
[single-trajectory reduction](../../../plan/centre_cone/mass_exponent_reduction.md).
Its [record](entry.json) gives a conditional positive-side result for the
[specified smooth family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
with \(c=10^{-50}\) and the compact taper \(\Theta(r)=\theta(\log r-4)\)
in initial radius units. For all sufficiently small \(p>0\), the actual wave
at a radius \(R_n\) belongs to a signed launch group. All 47 groups pass,
including the allowance for a further \(10^{-14}\) in ordinary wave sup norm.
The largest fraction of an allowance used is at most \(0.958813094855\)
in group 44. The ordinary tolerance is extra space at the cut. The transient
has already been paid inside the weighted cubics.

Run these commands from the repository root. The optional `--write` on
the first command regenerates the JSON record.

~~~sh
.venv/bin/python -B output/verification/reduced/entry.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_entry.py
~~~

## What is checked

The [trial reconstruction](trial_source.md) and
[moving-clock calculation](phase_source.md#3-moving-the-small-positive-return)
independently supply the launch and time estimates used below.
The [combined source record](source_proof.json) checks these against
the same comparison budgets.

The program runs [the dominant-line checker](dominant.py), matches its RT
reference and half-turn with the background record and uses its wider
bounds. It recomputes the physical slope estimate, the rescaled positive
return inequalities, both polynomial error recurrences including the
clock, and each launch allowance. The arithmetic uses 192-bit Arb intervals
and exact rationals. Binary64 upper endpoints in the pinned records are
read as dyadics and increased by one spacing, including for the conversion
of the isolated upper clock bounds to binary64. The first seven lines alone
of the signed section log supply the nominal trial information. The clock
table supplies only interval endpoints, group numbers and input tolerances.
No prior marginal sphere or old trapping time enters the test.

The inputs include the raw profile and archived enclosures. Their hashes
identify the inputs but cannot establish their inequalities. Specifically
the argument assumes the RT and optical chart bounds, the two
[ray comparisons](../audit/signed/comparison.md), the signed section
enclosures and the [finite graph and physical transfer](../../../plan/centre_cone/bondi_stage4_precise.md).
The last input includes the density and clock tests of
[the packet calculation](../../../plan/centre_cone/bondi_stage4_precise.py#L171)
and the graph gains of the
[scaled cut](../../../plan/centre_cone/bondi_stage4_scaled_cut.md).
The standalone entry program takes these enclosures as inputs.
The [combined run](report.json) with the residual ledger independently
[reconstructs the wave and clock series](graph_residual.md), optical
embedding and physical gains, then feeds these new bounds to the same
two scalar recurrences. For example the depth-three constant is bounded
by \(6.086469\,10^{-16}\). The allowance comparison still uses the
published upper cubics on all groups. The producers’
regularity, characteristic continuation and symmetry arguments, and
the analytic implications below, remain mathematical hypotheses or
proofs for review. The [terminal check](terminal.py) and exterior bound
are separate. Entry alone gives no trapped sphere or mass inequality.

## The physical slope before the matched return

Use \(H\) with \(\|f\|_H^2=|f(0)|^2+\|f_x\|_2^2\),
\(\mathcal J W=J^2 W(Y)\), \(J=-Y_x>0\). Write \(A\) for the signed
fixed-clock variation, \(D=\mathcal J W_1\) for the rational trial,
\(Av=\mu v\), \(V=\mathcal J^{-1}v\), \(\ell v=\ell D\), \(\Lambda v=1\).
The dominant result gives
\[
 \|v-D\|_H<6.73\,10^{-17},\quad
 |\mu-m|<1.50\,10^{-13},\quad
 m=100.15346556405219474910905,\qquad
 \|\Lambda\|<231 .
\]
For the gauge-corrected direction \(Z\) of the family,
\(\mathcal J Z-D\) belongs to the two symmetry lines with multipliers
\(1,\rho^{-1}<3\), by the
[fixed-clock identities](../../../plan/centre_cone/bondi_dilation_gauge_defect.md#fixed-time-eigenfunctions).
Applying the left functional gives \(\eta=\Lambda\mathcal J Z=\Lambda D\),
\(|\eta-1|<1.6\,10^{-14}\). The physical launch uses this normalization
throughout. No numerical projection of the nonlinear trajectory is required.

The optical transport has the form \(A=W+K\) with
\(Wf=-e^T\rho^2f(\rho x)\) and \(K:C^0\to C^1\) bounded by
[radial constraint gain](../../../plan/centre_cone/hypothesis_lwp_proof.md#14-global-real-analyticity-and-derivative-gain-of-the-radial-constraints)
and variation of constants. Since \(q_0=e^T\rho^2<1\), the series
\(v=(\mu-W)^{-1}Kv\) converges in \(C^1\). The same argument at each
fixed order yields smoothness. Put \(L_*=\|(V-W_1)'\|_\infty\).
The optical embedding gives \(\|V-W_1\|_\infty<7\,10^{-16}\).

For the second column of the [dual transport](../../../plan/centre_cone/bondi_stage4_shape_dual.py#L93)
use \(W_1+\theta(V-W_1)\), \(\theta=\min(10,.002/L_*)\), set to 10
at zero. Its value and slope errors fit \(10^{-13},.002\) by construction.
Those are the two actual entry radii of the comparison. No eigenvector
identity is used in that transport. Subtract the first column for \(W_1\),
multiplying its four absolute errors by \(2^{14}\) before adding them to
the already unscaled second column. Both columns use the same base, labels
and polynomial proposal. The second column can be used for \(V\) itself
after the slope estimate.

For terminal errors \(a,b,c,d\) in \(L,M,L_\eta,M_\eta\), respectively,
the physical derivative of the [reflected response](../audit/signed/section.md#geometry-reflection-and-derivative-units)
is bounded by
\[
 \frac{E_+^2 d}{L_-^3}+\frac{222E_+ b}{L_-^2}
 +\left(\frac{1500+28\cdot111}{L_-}+\frac{624000}{E_-}\right)a
 +\frac{28E_+ c}{L_-^2}.
\]
Here \(E_-=.29,E_+=.31,L_-=.20\). The last follows from the packet test
\(L_{\rm pol}>.21\) at zero and the base error. In these units
\(\partial_y=(E/L)\partial_\eta\) and
\(L=e^{-T}J(x)/(\rho J(\rho x))\), giving \(|L_y/L|<111\).
The two primitive terms use \(|w_*''|\le24000\) and
\(|(bw_*'+(2w_*-3n)b'+2yn^3G)'|<600000\). Here \(n=A_1w_*\),
\(G=g/\bar g(1)\), so \(|n'|\le167\) and \(|G'|,|b''|\le392\)
by \(b''=2n^2G-2b'/y\), \(b'/y=2A_2(n^2G)\). The combined derivative
cost is at most \(0.0244148777<.03\).

For the first-column residual alone, the
[degree-768 approximation](../audit/signed/section.py#L217) of its nominal
optical derivative has its uniform remainder already added to its
\(L^2\) bound. Shifted Legendre expansion gives
\(\|P\|_\infty\le769\|P\|_2\) by summing \(2j+1\). Applying 769 to
the whole bound is conservative. Conversion from optical to physical
derivatives costs \(j^3\|f'\|_\infty+2j^4\|J_x\|_\infty\|f\|_\infty\)
with \(j=2.625\). Use \(\|D'\|_\infty\le\|D'\|_2+\|D''\|_2<16\)
for the detuning term. The converted nominal error, first-column terminal
correction and detuning together cost less than \(10^{-8}\). By linearity,
\[
 \theta\mu L_*<.03+10\,10^{-8}<.002\mu .
\]
Hence \(\theta=10\) and \(L_*<.000031\). This resolves the initial
slope requirement before using the matched data on the true variation.

## From one real trajectory to the two launches

Let \(R_j=R_0 e^{-jT}\), \(W_j\) be the signed physical wave there,
\(f_j=\mathcal J(W_j-w_*)\), \(t_j=\eta p\mu^j\). The labels \(t_j\)
are fixed by the initial parameter. The spectral gap \(70.2<80<\mu\)
gives the bounds \(C\mu^j\) and \(C80^j\) on \(H\) and on
\(H\cap\ker\Lambda\), respectively. Since \(K\) maps \(C^0\) into \(H\),
expanding \(A^j=W^j+\sum_{l<j}A^{j-1-l}KW^l\) gives \(C\mu^j\)
on \(C^0\) as well.

For smooth data of small sup size \(h=\|f\|_\infty\), \(D_f=\|f'\|_\infty\),
the [one-slab estimate](../../../plan/centre_cone/mass_exponent_reduction.md#1-linear-inputs-and-one-real-trajectory)
gives \(D_f^+\le dD_f+Ch\) for \(q_0\rho<d<1\), and a sup residual
\(Ch(h+D_f)\) after subtracting \(Af\). The derivative contraction comes
from differentiating the true homogeneous term
\(-e^T(\Phi')^2 f(\Phi)\) with \(\Phi=\rho\,{\rm id}+O(h)\) in \(C^2\).
The velocity displacement times the current derivative is paid in the
sup residual. Thus under \(h_l\le M t_l\), \(D_{f_l}\le C_M t_l\).
Duhamel costs at most \(C_M' t_j^2/[\mu(\mu-1)]\). Take \(M\) above
twice the linear bound and then take the small range sufficiently short.
Starting at \(p\mathcal J Z\), the linear complement gives
\[
 \|f_j-t_j v\|_\infty\le C(t_j^2+t_j(80/\mu)^j).
\]
This proves a qualitative estimate on the real family with no numerical
choice of onset and no stable-manifold input.

Use the polygonal weight \(q\) and the prescribed quadratic \(Q_2\).
Write \(E_j=t_j^{-2}\|W_j-w_*-t_jV-t_j^2Q_2\|_q\).
For \(K\ge1,\ Kt_j\le6\,10^{-6},\ E_j\le .02K\), the
[positive comparison](../../../plan/centre_cone/bondi_stage4_shape_transport.md#small-input-return-and-restart)
gives \(E_{j+1}<.014224K\). Indeed the corrected reference uses the
exact constant and linear terms. In units \(Kt_j^2\) the remaining
forcing and jumps cost \(1/K\) of their unit bounds. The positive
homogeneous and forced arrays share the same origins. The checker tests
the segment margin, moving-clock window, the broad section parameters,
and \(142.24/\mu^2<.014224<.8(.02)\). The homogeneous bound 38 uses
the running maximum over all 129 slabs. On these inputs,
\(\|W_j-w_*\|_q\le4t_j\), also usable in the early exterior comparison.

Set \(d_p=.0000151,\ u_*=22d_p\), and take
\(p\in[u_*/(\eta\mu^n),u_*/(\eta\mu^{n-1})]\).
Consecutive intervals meet, \(u=t_{n-1}\in[u_*/\mu,u_*]\), and
\(b_n=t_n\in[u_*,\mu u_*]\). For \(i=n-k\) in the small range,
\(E_i\le C_1+C_2(80/\mu)^i/t_i\). Choose \(.02K_0>C_1+1\),
\(K_0\ge1\). After a fixed number \(m_0\) of updates
\(K^+=\max(1,.8K)\) this reaches one. Take \(k>m_0+11\) large enough
for the small range, the requested early RT proximity, and
\(K_0\mu^{m_0-k}\mu u_*\le6\,10^{-6}\). Fix \(k\) before taking
\(n\) large. Then \(t_i\ge u_*\mu^{-k}>0\) and the second term in
\(E_i\) is below one. This starts the iteration. For the subsequent
unit updates \(t_{n-2}\le u_*/\mu<6\,10^{-6}\) suffices. In particular
the two inputs at \(n-4,n-5\) satisfy the bound \(.014224\).

## Recomputing the two cubics

The rational wave at label \(a\) is \(P+a W_1+a^2Q_2\). The physical
background polynomial satisfies \(\|P-w_*\|_\infty<2\,10^{-39}\).
The 129 knots give \(1/q<41\), and the archived anchored embedding
into this norm is below 106. Use \(U=24d_p\), \(B=41(2\,10^{-39})\)
and \(\mu_-=m-1.50\,10^{-13}\). For depth \(k=3,4\), set
\(p_j=m^j/\mu_-^k\) to bound the actual polynomial inputs
\(m^j u/\mu^k\). Start at \(n-1-k\) with
\[
 h_0(u)=B+106(6.73\,10^{-17})p_0u+.014224(p_0u)^2.
\]
Let \(A,F,D\) be the signed gains for a weighted input, forcing and a
unit error in both terminal fields. The small clock residual gain need
not be imported separately. In the
[physical transfer](../../../plan/centre_cone/bondi_stage4_precise.md#transfer-to-the-true-section),
the two normalized integrals for a unit log-density error have masses
\(X\) and \(1-X\). For the physical clock coefficient \(f\) and radial
derivative \(P'\) of the target, their contribution is at least
\[
 X|w+(1-X)P'+f|+(1-X)|w-XP'+f|\ \ge |w+f|.
\]
The row also pays \(2|w|\). Thus the same weighted unit gain \(D\)
covers \(|f|/q\), with no independence assumption on the fields.

With \(J_i\) the archived weighted wave defects plus \(4D\) times the
absolute clock defects through degree nine, add the tail
\[
 (41\cdot74+4D\cdot .60)\frac{(r/.00075)^{10}}{1-r/.00075}
\]
to form \(J(r)\). The gain 4 converts the exponential clock defect
using the packet's \(1/4\) lower bound. Propagate
\[
 h_{j+1}=A(h_j+B)+F(p_j u)^2+D\,10^{-28}+[J(p_j u)]_{\le3}.
\]
The brackets collect powers at least three into \(u^3\) by bounding
the quotient at \(U\). Nonnegativity justifies the same endpoint
for every swept tube and clock test. The terminal \(10^{-28}\)
uses the joint base and scaled trial errors before division, since
\(p_j U<3.63\,10^{-6}<2^{-14}\). For log density divide the absolute
error by the conservative floor .20. At the end add \(B\) and
\(\max_\mu |(m/\mu)^k-1|u(3.09+(1+p_k)U)\), with the maximum over
the two endpoints of the multiplier interval.

Each input polynomial is below \(10^{-11}\) on \([0,U]\). The separated
last return is bounded by
\(4.3507\,10^{-16}+1.924\,10^{-11}u/U+1689.079 h_k(u)\).
The extra digit in the constant is checked against both the historical
and [enlarged terminal table](../cold/comparison_check.md#the-scaled-terminal-table)
calculations. In both logs the first printed cost precedes the
three changes to the subgroup templates. The checker adds their maximum
before comparing to the constant. The [independent face check](signed_transfer.md)
bounds this addition by \(2.1978\,10^{-22}\). The coarser constant \(4.351\,10^{-16}\) alone would miss
the published depth-three constant. Replace \(u=b_n/\mu\) by
\(b_n/\mu_-\) in this upper polynomial. Both coefficient rows fit the
[published cubics](../../../plan/centre_cone/bondi_stage4_scaled_cut.md).
The two comparisons enclose the same trajectory by uniqueness.
For each closed group with upper endpoint \(x_+\) the checker verifies
\[
 \min_{k=3,4} B_k(\mu_+d_p x_+) +41\,10^{-14}<{\rm allowance}.
\]
The adjacent groups cover \([7/32,22]\) and \(22/\mu>7/32\).
This finishes the transfer at \(R_n\).

## Scaling consequence

Since \(R_n/R_0=(\eta p/b_n)^\gamma\), \(\gamma=T/\log\mu\), any
positive constants \(L,H\) proved separately to satisfy
\(L R_n\le M_f\le H R_n\) yield
\[
 L\left(\frac{\eta}{\mu u_*}\right)^\gamma p^\gamma
 \le M_f/R_0 \le
 H\left(\frac{\eta}{u_*}\right)^\gamma p^\gamma .
\]
The record encloses \(\gamma\) between \(0.373960716012573\) and
\(0.373960716012575\). The estimates give no numerical positive onset
for \(p\), and do not identify a limiting prefactor.
