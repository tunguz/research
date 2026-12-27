# Positive transport from a reset to the two mass estimates

[Overview and replay](README.md) · [Exact bounds](certificate.json) · [Paths](paths.json) · [Independent controls](controls.md)

## Claim and hypotheses

Take the signed family, RT solution and growing-mode normalization of
[the transfer theorem](../../paper/stage4_transfer/stage4-transfer.tex).
Use its regularity, characteristic equations, power bounds and identification
of the reflected physical section. Assume the estimates and equations of the
[independent one-turn proof](../turn-reconstruction/proof.md) through its
moving-section comparisons. In particular its predecessor estimates, positive
cut and refit, edge estimates and taper must refer to this same family.
For the exterior conclusion use also the continuation, matching, marginal
sphere and fixed-member mass lemmas specified below.

For \(0<p\le3.11\,10^{-90}\) put \(t_j=\eta p\mu^j\),
\(\epsilon=.0000151,\ U_+=22\epsilon\). Use \(m_*=100.15346556405219474910905\),
\(\mu_\pm=m_*\pm5.5\,10^{-14}\), \(\mu_-\le\mu\le\mu_+\)
and \(|\eta-1|\le1.12\,10^{-15}\). The first index \(n\)
with \(t_n\ge U_+\) exists since \(\mu>1\) and satisfies
\[
 (1+1.12\,10^{-15})\,3.11\,10^{-90}\,\mu_+^{43}<U_+,
 \qquad n\ge44,\qquad 7/32<22/\mu\le x=t_{n-1}/\epsilon<22.
\]
The first inequality needs the precise upper multiplier. Rounding it
up to 100.154 here would lose the window. In contrast, that relaxation
suffices for the phase cover and the lower mass calculation.
[The scale checks](collect.py) use the trial ray interval for \(T\)
and the [directed logarithm](cylinder/dyadic.py) for
\(43/115<\gamma=T/\log\mu<.374\).

Under these hypotheses the comparison proves, on the entire final
slab at each phase,
\[
 |\log(L/L_p)|<.000222,\qquad |M-M_p|<.000175.
\]
Here \(L_p,M_p\) are the actual proposal polynomials defined below.
The same paths give \(1/61<L\le1,\ |M/L^2|<969\) from launch to
the terminal face. Combining them with the independent trapping,
periodic exterior and cylinder estimates gives
\[
  .03010450 < M_f/(R_0p^\gamma) <345755 .
\]
The rest of this note gives the numerical argument and identifies where
the analytic hypotheses enter.

## 1. One polynomial for the entrance error

Let \(X\) be the upper endpoint of a closed group. We prove a single
majorant valid for every \(X\in[0,22]\) for the scalar error recurrence.
At the refit use the worst of the three applicable error bounds, always
using the appropriate polynomial fit for the actual group. The argument
does not extend any one fit outside its domain.

[entry.py](entry.py) uses the positive and predecessor columns from
the independent moving sections and the residual polynomials from the
independent templates. All coefficients used are nonnegative. Given an
input amplitude \(rX\), replace every residual polynomial \(J\) by
\[
 \mathcal C_r J=J_0+J_1rX+
              r^2 X^2\sum_{j\ge2}J_j(22r)^{j-2}.
\]
This upper bound holds term by term. Put \(B_0=41(2\,10^{-39})\),
\(\delta_0=2\,10^{-25}\), start at
\[
 r=\epsilon/\mu_-^4,\qquad
 H=B_0+105(1.85\,10^{-17})rX+.015r^2X^2 .
\]
Use the four successive predecessor returns in
[§5 of the one-turn argument](../turn-reconstruction/proof.md).
For each one, using the inhomogeneous and initial columns \(F,A\)
and the section clock gain \(C\), replace
\[
 H\gets A(H+B_0)+F((rX)^2+\delta_0)+\mathcal C_r J_w+C\mathcal C_r J_c,
 \qquad r\gets m_* r .
\]
The input ball and bracket inequalities are checked at 22 on each
step, which suffices throughout by positivity. After the fourth,
add to \(H\)
\[
 B_0+\epsilon X\max\{(m_*/\mu_-)^4-1,1-(m_*/\mu_+)^4\}
           (3.0824+.192(\epsilon+r)X).
\]
This pays for the discrepancy between the nominal fourth output and
the true detuning. The resulting \(H(22)<10^{-11}\) fits the positive
cut. Let \(B,D,A_+,C_+\) be the constant, normalized, input and clock
columns there. The final requirement is bounded by
\[
 B+DX/24+A_+H+J_{w,+}(1)+C_+J_{c,+}(1)+\max_i e_{\mathrm{refit},i}
   +41\,10^{-14}.
\]
With exact fractions its three coefficients, multiplied by \(10^{12}\),
are strictly below \(.411,1.996,2.981\). The difference
\[
 .62(1+2X+6X^2)-(.411+1.996X+2.981X^2)
\]
has positive leading coefficient and negative discriminant. Thus it
suffices to start **every** positive prefix with log-density error zero
and momentum error
\[
 \mathcal B(X)w(y),\qquad \mathcal B(X)=10^{-12}(1+2X+6X^2)
\]
for the polygonal weight \(w\) of the same section. The required
fraction is strictly below .62. This proof uses neither the list of 47
budgets nor the 47 evaluated requirements. As a separate control, the
old allowances are all strictly smaller than these new ones. The unit
density and reflected cut wave are inputs before the first jump.

## 2. Time and phase charts

[atlas.py](atlas.py) partitions \([7/32,22]\) downwards beginning
at 22 with widths \(2,1,1/2,1/4,1/8,1/16,1/32\) repeated
\(6,2,10,4,8,8,9\) times. Each group \([l,u]\) lies in
one length-eight fit \([8f,8f+8]\). Interpolate at the nine
integer phases of that fit on each of 240 successive prefix slabs of
duration \(1/500\). Both outer fits may extend beyond the required
phases. All estimates for a physical solution are applied on its
group, with no extrapolation of an error bound.

In a suffix put \(\omega=(x-l)/(u-l)\). Count the consecutive slabs
\(N_g\) and detect refinement by the extra half-node files. Use
\(j/8\) before a split and \(j/16\) on the two half intervals
afterwards with the middle node shared. At the two ends of the last
slab infer candidate speeds by rounding \(2^{24}1000L_z/L_y\)
at the axis and \(z=0\) to integers. The speed \(\beta\) is
**defined** by their affine interpolation divided by \(2^{24}\).
The quotient is only a proposal rule. Exact transport defects test
that choice. Thus a suffix slab has physical label duration
\(\beta(\omega)/500\) and
\[
 \tau_{\rm end}=(240+N_g\beta(\omega))/500.
\]
The first 22 groups have four closed bins each, the remaining 25
have eight. Every split lies on a bin boundary. The speeds at the
two bin endpoints give the exact duration interval.

Each slab has seven proposed fields \((L,M,W,K,N,G,D)\) in
\(z^iT_j(2y-1)\), with \(z\in[-1,1]\) and \(y\in[0,1]\),
and raw integers in units \(2^{-104}\). In a patch the coefficients
are interpolated in normalized phase \(\lambda\in[-1,1]\) with
nodes \((j-4)/4\). At a transition, evaluate the preceding
right-face polynomial at the nine current phases before subtracting
the new left face. In parent ordinal coordinates these arguments
are \(l-8f+(u-l)j/8\) at a prefix exit and \((j+8b)/2\) at
entry to half \(b\). The exact restrictions reproduce all powers
through eight. At the very first face the comparison uses \(L=1\)
and the reflected cut coefficients, in the orientation of the
verified refit. Their raw hashes match the one-turn template inputs.
Jumps have degree at most eight, including at the split.

## 3. Polynomial errors on the entire patch

Put \(C=L(z,0),\,P=(yK)_y,\ H=2yKLGN^2\) and
\(B=1000\partial_z+\beta(y-1)\partial_y\).
Use the sum of absolute coefficients in both variables as a norm.
[nodes.cpp](nodes.cpp) charges
\[
\begin{aligned}
 &\|P-L\|,\quad \|LW-M\|,\quad \|K(2PN+yKN_y-W)\|/2,\\
 &\|G(z,0)-1\|+\|G_y-H\|,\quad \|K(2PD+yKD_y-H)\|/2,\\
 &\|BL+\beta CLD\|,\quad \|BM+\beta M-\beta CLN(H-3LD)\|.
\end{aligned}
\]
The two halves follow by multiplying by \(y\), integrating and
dividing by \(y^2\). For instance the third derivative part becomes
\((y^2K^2N)_y\). The same argument gives the constraint for \(D\).
The first and fourth equations are integrated from zero. These
integrated quantities extend continuously to zero.

The [independent signed Laurent arithmetic](../negative-independent/defects.md)
applies here with precision **144** and step denominator **500**.
For \(\beta=a/b\) use integer multipliers \(1000,b\) successively
on the time derivative and \(a\) on the other terms. The first five
denominators are \(2^{145}\), the last two \(b\,2^{145}\).
Derivatives and multiplication by \(y\) act on exact inputs.
The product bound adds the propagated input errors, one unit per
omitted tiny row product and a unit per represented frequency for
truncation. Integer packing separates signed coefficients using a
radix greater than twice the full coefficient bound. Thus cancellation
is legitimate even for signed products. Each payload is hashed from
the very buffer sent to the arithmetic worker.

For \(A_j f(y)=\int_0^1 t^j f(ty)\,dt\) the norm is at most
\(1/(j+1)\). For the integrated equations use absolute coefficient
masses at each phase degree, setting \(C\) by evaluating at the
axis first. With juxtaposition denoting nonnegative phase convolution,
the seven nonlinear majorants before the speed factor are
\[
 0,\ LW,\ K^2N+KW/2,\ KLN^2G,\ K^2D+2K^2LGN^2/3,\
 CLD,\ 2CLN(KLN^2G)+3CLNLD .
\]
Only degrees above eight are needed. Multiply the last two by
\((|\beta_0|,|\beta_1|)\) for \(\beta=\beta_0+\beta_1\lambda\).
In these rows also add to degree nine
\[
 |\beta_1|\big\|((y-1)\partial_y+s)F_8\big\|,
 \qquad (s,F)=(0,L),(1,M).
\]
This term accounts for linear advection and damping. The derivative
in \(z\) has no such term. For a radial row \(a_i\) of \(F_8\),
the transformed coefficient is
\((s+i)a_i+(2-\mathbf1_{i=0})\sum_{j>i}(-1)^{j-i}ja_j\)
by the Chebyshev derivative identity. This is the reverse sum
in [prices.py](prices.py).

If \(I\) denotes degree-eight interpolation, write the residual
as \(IP+(1-I)P\). Exact Bernstein ordinates on 128 subintervals
give \(\|I\|<10.976\). On 64 subintervals bound
\(d_j=\|\lambda^j-I\lambda^j\|_\infty\) through **degree 65**.
The coefficient of a degree-\(j\) product in the integrated
residual is bounded by the corresponding majorant \(b_j\). A
sufficient whole-patch charge is
\[
 10.976\max_{\rm nodes}e+\sum_{j=9}^{65}d_j b_j.
\]
Only now divide both dynamic rows by the minimum patch speed.
Every term is rational and each final charge rounds upward to a
multiple of \(10^{-80}\). The [proposal controls](controls.md)
obtain the cardinal and alias bounds by a separate Newton construction.

## 4. The comparison and its verification

[fields.py](fields.py) and [fields.cpp](fields.cpp) use the
[closed-cell arithmetic](../negative-independent/ranges.md). Restrict
the nine-node phase polynomial to each requested interval before
taking the Bernstein hull. In phase row \(b\), let \(a_{kj}\) be the
transformed coefficients. On a cell with time width \(2/s\) and
Chebyshev-coordinate width \(2/n_r\), the extra charge beyond the
four vertex values is
\[
 \sum_{k,j}|a_{kj}|
 \left(\frac{k(k-1)}{2s^2}+\frac{j^2(j^2-1)}{6n_r^2}\right).
\]
This follows by two successive linear interpolation estimates.
The arithmetic proof linked above bounds errors in both the vertices
and this curvature charge. Here \(k\le16,\ j\le192,\ n_r=512\),
and \(s\) is one of \(2,4,8,16,32\), all within that proof's
limits. Use 2 substeps on the first 190 prefix slabs, then 4.
Count remaining suffix slabs including the current one. Use 4 if
more than 16 remain, 8 for 5 through 16, 16 for 2 through 4, and 32
on the last slab. Positive lengths and exact adjacency imply coverage.

### State, source and derivative

For the exact constrained solution set \(Z=\log L,\ C=L(0)\),
\(R=yK,\ U=M/L^2,\ W=M/L,\ d=(G-b)/R\). The equations are
\[
 \begin{aligned}
 K&=A_0 L,\quad N=A_1(KW)/K^2,\quad
 G=\exp(2y^2A_1(KLN^2)),\quad b=A_0(LG)/K,\\
 d&=2yA_2(K^2LGN^2)/K^2,\qquad
 D_\tau=\partial_\tau+(y-1)\partial_y,\\
 (D_\tau Z,(D_\tau+1)M)&=(-Cd,CL^2(2RGN^3-3dN)).
 \end{aligned}
\]
In the proposal \(D\) approximates the exact \(d\). Use
[the signed comparison lemmas, §§1–3](../negative-independent/sweep.md)
for these equations. They are pointwise at fixed label time and
independent of the sign, duration and choice of phase coordinates.
Here are the precise uses.

* [Constraint recovery](../negative-independent/bounds.hpp) applied
  at radius zero bounds the residual of the *constrained* source at
  the proposed primary pair, giving the two forcing prices \(f_i\).
  This includes the error between the proposed and reconstructed
  auxiliary fields. The primary density residual is divided by the
  positive density floor. The Volterra inverse for the lapse acts
  on the integrated defect with positive kernel.
* On a common error ball of radius \(g\) in both primary coordinates,
  use \(|e^z-1|\le g/(1-g)\), propagate the integrated errors,
  and evaluate the signed differential. This produces a matrix
  \(A_{ij}\) of nonnegative two-by-two blocks for the radial cells.
  Its derivative bound is valid on the whole ball. In particular the
  signed integrals are combined before taking magnitudes and the
  variations of \(C\) and \(L(y)^2\) include their point evaluations
  without a cell width. The first-cell quotient uses
  \(\int_0^y x/y^2\,dx=1/2\). The implementation is
  [jacobian](../negative-independent/kernel.hpp).
* On the proved smaller radius, repeat the constraint bounds for
  \(L,U,N,G\). The exact \(L\le1\) follows directly from \(D_\tau Z
  =-Cd\le0\) and \(L=1\) at launch. A numerical upper cap on \(L\)
  need not equal one.

### Closed origin bins and a simultaneous upper solution

The new [sweep](march.cpp) propagates a single pair of errors per
closed bin in \(v=1-e^{-\tau}(1-y)\), constant along each characteristic.
There are 2048 bins. Use the maximum over both endpoints for the launch
weight since all its knots are grid points. At entry to a slab add
\[
 \left(j_L/(l_{\min}-j_L),\ j_M\right)
\]
to each pair, using the minimum of the new proposed density on the
first substep and testing \(l_{\min}>j_L\). This bounds the log
difference by the mean value theorem. The first jump and the initial
weight allowance are both charged.

Let \(B_i\) be all origin bins meeting the outward range of \(v\)
on closed radial cell \(i\) during the strip. This range uses the
left endpoint and earliest time for the minimum, right endpoint and
latest time for the maximum. The clock interval starts at one,
with both endpoints of the **accumulated** \(e^{-\tau}\) and all
origin pairs passed from prefix to suffix. Write \(a_b\) for the
incoming pair in bin \(b\), \(h_+\) for the time width upper bound.
For nonnegative pairs \(T_i\) form the componentwise maxima
\[
 \begin{aligned}
 P_b(T)&=\max_{i:\ b\in B_i}\big(f_i+\sum_{j\le i}A_{ij}T_j\big),\\
 E_i(T)&=\max_{b\in B_i}a_b+h_+\max_{b\in B_i}P_b(T).
 \end{aligned}
\]
An empty maximum of nonnegative prices is zero. Construct **all**
\(P_b\) using one frozen \(T\). Accept only if \(E_i(T)\le T_i\)
for every row and both coordinates, and \(\max_i\|E_i(T)\|_\infty<g\).
Any trial modification requires another complete price calculation.

For a proof, up to first contact with the guard let \(d_+(t)\)
be the maximum positive excess of the actual absolute errors over
the proposed \(T_i\) on their closed cells. Every earlier cell on a
ray with origin in bin \(b\) contributed to \(P_b\), so the absolute
source difference, including forcing, is bounded there by
\(P_b+\|A\|_\infty d_+(t)\) componentwise. The source derivative is
evaluated along the segment between actual and proposed states.
Both propagators are at most one. Integration gives
\[
 d_+(t)\le\|A\|_\infty\int_0^t d_+(s)\,ds .
\]
Grönwall gives zero. Substituting back proves the sharper \(E_i\)
bounds and excludes first contact, even when the disposable \(T_i\)
exceed the guard. The local continuation argument for bounded states
in §1 of the signed comparison applies on every step.

If \(d_-\le e^{-h}\le d_+\) on this strip, the outgoing prices are
\[
 a'_{b,Z}=a_{b,Z}+h_+P_{b,Z},\qquad
 a'_{b,M}=d_+a_{b,M}+(1-d_-)P_{b,M}.
\]
Only origins still present need this estimate. The live interval
shrinks monotonically, so an absent origin never reenters. At group
or bin seams, each admissible chart bounds its own solution at its
own elapsed time. Uniqueness identifies their shared physical history.

### Arithmetic and coverage

The C++ calculation runs under upward rounding, represents intervals
by upper bounds for \(-x,x\), swaps endpoints for negative multipliers,
tests the rounding environment including subnormals, disables contraction
and rejects invalid operations, overflow and division by zero. The
[step exponential](../negative-independent/bounds.hpp) uses consecutive
alternating sums of orders 8 and 9 with \(0<h\le1/64\). A separate
[absolute clock check](collect.py) uses integer outward Horner arithmetic
at scale \(2^{112}\) for the degree 19 and 20 alternating sums at
\(\tau/4\), raised to the fourth power. With \(0<\tau/4\le1\)
the two powers bracket the exponential. At every strip endpoint the
program checks enclosure at both extremal times computed directly
from the phase speeds, prefix length and exact substep index. Thus
a local time increment cannot silently replace an accumulated clock.

The [path summaries](paths.json) record exact dyadic endpoints, plan,
range, trace and output hashes and the initial prefix hash of each
suffix. The accepted maxima require at most four simultaneous tests,
with no guard enlargement. The largest ratio of accepted error to
guard is below .836. The 46,572 path slabs comprise 200,684 complete
substeps. Both terminal maxima use **every** substep of the last slab.

## 5. Joining to trapping and the two exterior comparisons

[The crossing driver](crossing.py) reconstructs the ordered 575 terminal
payloads on 66 patches directly from the atlas. The shared identifier
contains group, slab count, node index, patch count, rational speed and
decompressed payload hash for every entry. The positive prices and
crossing calculation independently obtain this same identifier.
The right-face interpolants therefore agree identically, including
the shared node of a split. The input tube in the
[trapping proof](../../paper/stage4_trapping/stage4-trapping.tex)
allows \(1/2000,1/2500\). It contains the whole tighter pair proved
above. The density lower bound used to return to physical units is
also relaxed to the larger log tube, by an odd Taylor lower bound.

Apply the [independent crossing calculation](../trapping-independent/README.md)
on the resulting data. The 992 leaves form a rational partition
subordinate to the phase bins and patches. On each leaf use its own
upper phase \(x_+\), upper time \(\tau_+\), lower mean density
\(E_-\) and lower area variable \(S_-\) at first marginality. Since
\(R_j=R_0 e^{-jT}\), the physical estimates are
\[
 \frac{r_A}{R_n}\ge E_-e^{-\tau_+}\sqrt{S_-},\qquad
 \frac{m_A}{R_0p^\gamma}\ge
 \frac{E_-e^{-\tau_+}\sqrt{S_-}}2
 \left(\frac{1-1.12\,10^{-15}}{100.154\,\epsilon x_+}\right)^{43/115}.
\]
Indeed \(t_n=\mu\epsilon x\), \(m_A=r_A/2\), and the base in the
power is greater than one. The [fresh result](crossing.json) gives
\(r_A/R_n>.00411136\) and \(m_A/(R_0p^\gamma)>.03010450\).
The two minima need not lie on the same leaf. To transfer the second
inequality to \(M_f\) use the [escaping-cut mass floor](../../paper/stage4_mass/escape.tex).

For the upper bound use the following order of implications.

1. Up through \(s=(n-4)T\) the one-turn induction gives matched errors
   below \((1.7\,10^{-7},8.5\,10^{-8},1.1\,10^{-6})\) on \(Q,q,k\).
   The [boundary calculation](../turn-reconstruction/boundary/README.md)
   proves the four trace discrepancies below \(2\,10^{-14}\), taper
   entry below .0077 and every applicable joint strip inequality.
   The [contact calculation](cylinder/proof.md) thus gives the divided
   barrier throughout this exterior interval, including the edge.
2. At \(i=n-4\ge40\) the [periodic proof](periodic/proof.md) uses
   the same four dyadic fields and the same \(T,\nu\) as the boundary
   calculation. The narrower initial strip \(4.8\,10^{-6}\) needs
   at most .21 additional clock time. The full travel bound
   \(68.887<40T\) covers \(1\le v\le2\,10^{17}\) in launch units
   \(R=3000R_i\). The energy at \(x=r/R=1\) is below .000159,
   the incident harmonic error below .000246. Farther out the
   divided barrier gives \(|Q|\le.35\).
3. On each finite escaping cut the [cylinder proof](cylinder/proof.md)
   uses the previous step and \(r_A/R_n>.004\) in the late pairing.
   In the enhanced calculation the energy improves strictly from
   .006 to below .005898. The moving boundary has
   \(X(s)=(1+1.8s)^{.55}\), with \(X'(0)=.99<1\). Its parameters
   are checked together in this calculation. No feedback into
   the earlier comparison or trapping inputs occurs.
4. Let \(Y_+\) denote the unrounded energy upper endpoint. The cylinder
   mass is bounded by \(R(1-e^{-2Y_+})/2\). For **each fixed member**
   use [null infinity and the mass limits](../../paper/stage4_mass/infinity.tex)
   to identify the limiting cylinder mass with \(M_f\).
   Since \(\eta p\mu^n\ge U_+\),
   \[
    \frac{M_f}{R_0p^\gamma}
     \le1500(1-e^{-2Y_+})\,e^{4T}(\eta/U_+)^\gamma<345755 .
   \]
   This uses the full interval bounds, including the small normalization
   error. It permits phase-dependent modulation. The estimate gives
   no assertion of a limiting mass coefficient as \(p\downarrow0\).

The spacelike end inequalities in [the end calculation](cylinder/proof.md)
add the short-trace assumptions there. Identifying the spacetime with
the maximal Cauchy development uses the separate
[global realization argument](../../paper/global_cauchy/README.md).
The certificate checks finite inequalities and algebra. Its validity
as a statement about the continuum family depends on the stated analytic
arguments and arithmetic model.

