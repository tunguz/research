# Reference turn, section and reserved collar

[Verifier](verify.py) · [Certificate](certificate.json) · [Direct radial integrals](cross.py) · [Controls](test_axis.py)

## Result and inputs

Take the analytic RT solution with its weighted correction
\(\epsilon=2^{-277}\), parity, gauge, optical and physical identities
as in [the Stage 3 supplement](../../../paper/stage3_graph/stage3-graph.tex).
This calculation uses only the refined [RT coefficients](../../../output/verification/inputs/rt/README.md)
and the [degree-192 trial](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
for the two projection coefficients. It uses no return tables,
spectral estimates, Arb, Acb or FLINT.

The following are strict bounds. The clock \(s\) is the physical
log-radius increment, \(t\) is the optical increment, \(T\) is one
physical half-period and \(n\) is the scalar observable at the center.

| Quantity | Lower bound |
|---|---:|
| \(ds/dt\) for all phases | .2470982074 |
| \(n_s\) on \([0,.08]\), and \(-n_s\) on \([T-.08,T+.08]\) | 15.60007 |
| \(-n_s\) on \([T-.0001,T+.0001]\) | 18.72904 |
| \(n\) on \([.08,T-.08]\) | 1.405277 |
| \(n(T-.08)\) | 1.442444 |
| \(-n(T+.08)\) | 1.405277 |
| \(J\) throughout the optical collar \([-10^{-12},0]\) at every phase | 3.03773393 |

This proves the background turn and supplies the signed slope,
positivity and timing tests for the perturbed return argument.
The graph proof also uses the collar with one quarter of its
input width reserved. The output margin in that case exceeds
\(1.439588\,d\).

## 1. Recovering time, the log Jacobian and the axial trace

The [independent integer phase locator](../../trial-reconstruction/rays/README.md)
reads and checks the RT dyadics, their dimensions, multiplicities and
parities. It computes \(\nu,T,\rho,\phi\) directly on the
\(2^{-400}\) grid. Write \(h=\log 2/\nu\) and \(\sigma=\phi+t\).
The true decreasing root of \(\omega_4(\phi-h,0)\) is isolated
by a sign bracket with a uniform derivative bound including the
weighted correction. Hence \(n(0)=0\) exactly. A phase interval
is used for all finite coefficient evaluations. We use the same
scalar parameters in the radial and optical arguments.

Write
\[
 B=\omega_2(\sigma,1),\quad U=\omega_2(\sigma-h,0),\quad
 V=\omega_4(\sigma-h,0),\qquad c=\nu-B.
\]
For the incoming label \(x\), define
\[
 q_i(x)=\omega_i(\sigma-\log(1+x)/\nu,(x-1)/(1+x)),\quad
 H=\frac{q_2}{\nu(1+x)},\quad E=e^{-\int_0^x H},\quad
 Y=(1-x)E,\qquad J=-Y_x=E+YH .
\]
At \(x=1\), \(J=e^{-I}\) for \(I=\int_0^1 H\,dx\) and
\(J_x/J=-2H(1)\). Substitution in
\((\partial_t+\nu x\partial_x)\log J=c-\nu-cb_y\)
using \(b_y(s,0)=0\) gives \(I'=B-U\). The prime here
is optical time. The physical observable and derivative are
\[
 n=-e^I V/(2\sqrt2\nu),\qquad
 n_s=-e^I(V'+I'V)/(2\sqrt2\nu c).
\]
Compute the nonconstant modes of \(I\) by division of the
trace difference by \(im/2\), where the even indices \(m\) start
at 2. The exact mean of the difference vanishes by periodicity.
We check compatibility of the enclosed means. The unknown trace
errors cost at most \(2\epsilon\) each in \(I'\) and the nonconstant
part of \(I\), since all nonzero frequencies in this difference
have modulus at least one. The loss for \(V'\) is at most
\(64\epsilon\) by \(m/2\le64(65/64)^m\).
The actual time \(s(t)=\int_0^t c\) uses the constant coefficient
times \(t\) and the difference of the nonconstant primitive at
\(t\) and zero. The omitted trace costs at most \(7\epsilon\).
The uncertainty in \(\nu\) is already included.

### Mean integral by positive geometric approximation

In \(z=(x-1)/(1+x)\) the constant mode to integrate has weight
\(1/(\nu(1-z))\) on \([-1,0]\). With \(K=191\), replace
\(1/(1-z)\) by
\[
 p_K(z)=\frac12\sum_{k=0}^K((1+z)/2)^k .
\]
The remainder is nonnegative and bounded by \(2^{-K-1}\).
Generate the Chebyshev coefficients of \(p_K\) exactly with
denominator \(2\cdot4^K\), using \(p_k=1/2+(1+z)p_{k-1}/2\).
For every radial degree \(j\) multiply by the mean coefficient
and use \(2T_jT_l=T_{j+l}+T_{|j-l|}\). Integrate using
\(T_{j+1}/(2j+2)-T_{j-1}/(2j-2)\) for \(j\ge2\)
and integrals \(1,-1/2\) for \(j=0,1\). The integer denominator
covers all these primitives. Add the geometric remainder times
the absolute mass of the mean coefficients and \(\epsilon\)
for the true coefficient correction, using \(\log 2<1\).
Divide this interval by the positive \(\nu\).

### Closed window proof

Use the [independent directed scalar primitives](../../turn-reconstruction/boundary/fixed.py)
at scale \(A=2^{176}\). Signed interval multiplication uses all
four endpoint products. Square roots use integer square root.
The interval exponential reduces to arguments of modulus at most
\(1/2\) and uses the degree-52 polynomial with a one-unit remainder
before outward squaring. The trigonometric powers at \(t/2\) use
Taylor sums through degree 110 and signed recurrence. At the midpoint
here \(|t/2|<4\). Successive scalar term truncations have total effect
at most \(110e^4/A\) per Taylor sum, and the analytic remainder is
below one unit. Complex multiplication by an exact unit preserves
length. Each step therefore costs at most
\(3\sqrt2(110e^4+1)/A+\sqrt2/A\), using the bound 2 on the
computed component magnitudes. Even 449 such steps cost less than
\(2^{32}/A\). Add \(m\) times the input angle radius.

Rotate the exact signed traces at the enclosed initial phase,
using all 450 index slots. In each complex coefficient use the two
component midpoints and charge both radii. Add the preceding basis
error times the component mass, then one unit for the final integer
division. For a retained polynomial \(F\) of optical frequencies
\(m/2\), bound its variation on a cell with midpoint \(t_c\)
and radius \(r\) by
\[
 r\,|F'(t_c)|+\frac{r^2}{8}\sum_m m^2
 (|\Re F_m|+|\Im F_m|).
\]
Add the unknown RT correction directly to the resulting function
bound, including for differentiated fields. No derivative estimate
on the omitted terms is needed to extend a retained polynomial.

Begin with 512 equal subdivisions of \(2\pi\), bisecting when any
required strict inequality fails. The 587 accepted closed leaves
are checked for exact rational adjacency from zero to one in units
of \(2\pi\). On every leaf test all physical windows it could
meet, including ambiguous endpoints and both sides of each seam.
For example use the interior test if
\(s^+\ge.08\) and \((T-s)^+\ge.08\). Use the left endpoint
slope test whenever \(s^-\le.08\). Parity reverses the scalar
and its derivative after \(T\) and repeats the metric, giving the
post-turn windows from the start of the same calculation.
Positivity between the two slope windows and strict monotonicity on
them yield exactly the two opposite simple zeros per full period.

## 2. Section jets

Write \(J_0=J(0,0), J_1=J(0,1)\), \(D=J_x(0,1)/J_1\).
The cone value of \(q_2\) at label zero uses radial argument
**minus one**, whereas the clock uses **plus one**. We get
\(J_0=1+q_2(0)/\nu,\ J_1=e^{-I(0)},\ D=-U(0)/\nu\) and
\(b_0=\nu J_1/c(0)\).
For \(d_i=\partial_x^i q_4(1)\) at the rising phase, the two
composed arguments have derivatives
\((-1/(2\nu),1/2)\) and \((1/(4\nu),-1/2)\). Use
\(T_j^{(i)}(0)=j^i\cos((j-i)\pi/2)\) for \(i=0,1,2\).
The two complex disks of radius .01 lie in the weighted domain
since \(e^{.005}<65/64\) and the radial focal sum is less than
\(41/20\). Thus first partial derivatives of the correction
cost at most \(100\epsilon\), second partials at most
\(20000\epsilon\), including mixed ones.

From \(n=-q_4/(\sqrt2\nu(1+x)J)\), \(q_4(1)=0\),
\(\partial_y=-J^{-1}\partial_x\) and \(f=2n+yn_y\), obtain
\[
 f'(0)=\frac{3d_1}{2\sqrt2\nu J_1^2},\qquad
 f''(0)=-\frac{2(d_2-(1+3D)d_1)}{\sqrt2\nu J_1^3}.
\]
For \(a=w_{*,s}\) at launch, the physical equation gives
\(a(0)=b_0 f'(0),\ a'(0)=b_0 f''(0)-2 f'(0)\).
The first value agrees with \(2n_s(0)\). For
\(v_b=f+yf'\) the two jets are \(0,2f'(0)\).
The computation proves
\[
 3.037863<J_0<3.037864,\quad .414335<J_1<.414336,\quad
 160.543042<f'(0)<160.543043,\quad
 37.459392<a(0)<37.459393,\quad
 12027.68957<2a(0)f'(0)<12027.68958.
\]

For the trial \(W_1=2N_1+yN_1'\) with shifted Chebyshev
coefficients \(n_j\) of \(N_1\), its value and derivative are
\(2\sum(-1)^jn_j\) and \(-6\sum(-1)^jj^2n_j\) at zero.
Use the exact quantities
\[
 c_a=W_1(0)/a(0),\qquad
 c_b=(W_1'(0)-c_a a'(0))/(2f'(0)).
\]
Then \(W_1-c_a a-c_b v_b\) has both jets zero by construction.
The computed intervals enclose \(c_a\) between
\(-.027775618312,-.027775618311\) and \(c_b\) between
\(-.013371264772,-.013371264771\). The projection on the
unstable eigenspace is a separate spectral argument.

## 3. A direct all-phase collar estimate

The window calculation also bounds \(1+q_2(0)/\nu>3.03773394\)
at **every** optical phase. To extend this through \(-l\le x\le0\)
with \(l=10^{-12}\), put \(u=2l/(1-l)\). On
\([-1-u,-1]\),
\[
 |T_j|\le e^{j\sqrt{2u}},\qquad |T'_j|\le j^2e^{j\sqrt{2u}} .
\]
Indeed \(\operatorname{arcosh}(1+u)\le\sqrt{2u}\), and
the derivative has nonnegative Chebyshev coefficients summing to
\(j^2\) by the sine quotient formula. Bound the finite reference
correspondingly with maximum degree 1349, summing complex coefficient
magnitudes by upward integer square root. The correction uses the
weighted norm. A .01 disk about each radial argument remains in the
ellipse, so the correction costs \(\epsilon,64\epsilon,100\epsilon\)
in value, optical partial and radial partial. The total weighted
component norm also lies below 2.447.

For the resulting absolute bounds \(M,M_t,M_z\) put
\[
 P=M/(\nu(1-l)),\qquad
 R=(M+M_t/\nu+2M_z/(1-l))/(\nu(1-l)^2).
\]
Then \(|H|\le P,\ |H_x|\le R\) by direct differentiation.
Use \(E\le e^{lP},\ Y\le(1+l)e^{lP},\ |J|\le E+YP\).
Thus \(|J_x|\le(E+|J|)P+YR<200\) and
\(J>3.03773394-200l>3.03773393\) uniformly.

For \(0<d\le10^{-50}\) and \(\Delta=2d/(3J_0)\), put
\(\lambda=\sup|J_x|\Delta/(3J_0)\). This bounds the launch
quadratic Taylor remainder divided by \(d\), and only increases
with \(d\). The check uses \(d=10^{-50}\) and proves
\(4\Delta<l,\ e^{\nu(2\pi+.1)}<4\). Uniformly in the width we obtain
\[
 \begin{aligned}
 (Y_0(-\Delta)-1)/d&\le 2/3+\lambda<.666667,\\
 (Y_0(-\Delta/\rho)-1)/d&\ge2/(3\rho)-\lambda/\rho^2>1.919451,\\
 (Y_0(-3\Delta/(4\rho))-1)/d&\ge1/(2\rho)-9\lambda/(16\rho^2)>1.439588 .
 \end{aligned}
\]
The cone quantities \(2.87<\rho^{-1}<2.88,\ q_0=e^T\rho^2<.676\)
give the reported limiting exterior costs and the stricter tests
\(q_0\sqrt\rho<.40,\ q_0\rho<.24,\ q_0\rho^2<.09\).
This geometry concerns the reference and leaves the neighborhood size
in the nonlinear graph argument existential.

## 4. Independent integral check and replay

[The direct check](cross.py) integrates all 225 temporal modes of
the log Jacobian without the trace derivative identity. Omit the
common rotation by \(\phi\). For the reference parameter \(\nu_0\)
round \(1/(2\nu_0)\) down to \(\omega\) on a \(2^{-200}\) grid
and use \(2\omega\) also in place of \(1/\nu_0\).
Set \(p=im\omega,\ \psi=2^{-p}\). The moments
\[
 M_j=2^{-p}\int_1^2 T_j(1-r) r^{p-1}\,dr,\qquad
 E_j=(-1)^j-T_j(0)\psi
\]
use \(r=1-z\). Integrating by parts yields
\(M_0=(1-\psi)/p\) with limit \(\log2\),
\((p+1)M_1=E_1+M_0\) and
\((p+2)M_2=E_2+4M_1-2M_0\).
Integrating the derivative identity for \(T_{j-1}\) in the
mean calculation gives, for \(j\ge3\),
\[
 (p+j) M_j=E_j-\frac{j}{j-2}E_{j-2}
        +2jM_{j-1}+j\left(\frac{p}{j-2}-1\right)M_{j-2}.
\]

Measure errors in units \(2^{-2816}\). Sum the first 1024 terms
of \(2\operatorname{atanh}(1/3)\), losing at most 1025 units
including the tail. For \(e^{-i\omega\log2}\), order 512
Taylor at modulus below 3 has remainder below one unit.
The complex Horner rounding costs at most \(2e^3\) units.
The angle error costs at most \(4\cdot1025+1\) further units.
Taking up to 449 successive powers including complex rounding
therefore costs less than \(2^{32}\) units by geometric summation.
In the moment recurrence the two propagation factors have moduli
at most 2 and 3, since \(|p-(j-2)|\le|p+j|\).
Each local error including both endpoint terms costs less than
\(2^{36}\) units. For the first three moments use the displayed
initial equations directly. Induction bounds every moment error by
\(2^{40}(7/2)^j\) units, below \(2^{-304}\) in absolute value
through degree 1349.

The direct mean fell inside the independent mean enclosure. At
nonzero frequencies compare \(2\omega\sum_j c_{mj}M_j\) with
\((B_m-U_m\psi)/(im/2)\), where the two trace coefficients are
taken before rotation. The sum of computed absolute real and imaginary
differences was below \(1.8\cdot10^{-62}\). This diagnostic concerns
the rounded frequency. Arithmetic errors cost less than \(2^{-295}\)
in the sum by the reference mass bound 3. Returning to the true
frequency costs less than \(10^{-52}\) by
\(|\omega-1/(2\nu)|<2^{-200}+18\epsilon\), \(m\le449\),
\(|\log(r/2)|<1\), the same mass bound and the trace corrections.
This check supplements the analytic identity used in the proof.

Run from the repository root with Python 3.12 and a fresh destination.

~~~sh
set -e
s=review/return-reconstruction/axis
p=.venv/bin/python
w=$(mktemp -d)
"$p" -B -E -S "$s/verify.py" --out "$w/axis" --jobs 4
cmp "$s/certificate.json" "$w/axis/certificate.json"
"$p" -B -E -S "$s/verify.py" --out "$w/other" --cells 1597 --jobs 4
"$p" -B -E -S "$s/test_axis.py" -v
~~~

The serial rerun reproduced both the certificate and cell bytes.
Starting with 1597 cells produced 1661 leaves and passed all gates.
The ten tests include independent power-basis moments, harmonic
probes, both window seams, reversal, rejection of a perturbed trial
and rejection of a gap. Multiprocessing uses POSIX fork. Reported
pairs are closed integer endpoints in units \(2^{-176}\) except for
the additional RT scalar pairs at \(2^{-400}\). Printed floats
serve only as diagnostics.

