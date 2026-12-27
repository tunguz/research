# A rational strip estimate and certification on all temporal panels

[Strip arithmetic](rational_strip.py) · [Knot and panel verification](panels.py) ·
[Controls](test_time.py) · [Per-knot integers](rows.json) · [Receipt](certificate.json)

## Claim and inputs

Let \(H\) have norm squared \(|f(0)|^2+\int_0^1|f'|^2\), \(P\) project onto
the anchored polynomials of degree at most 80 and \(Q=1-P\). We enclose
\(NP-B_f P\), where \(B_f\) is an explicit piecewise quintic with dyadic
matrix coefficients. Each half interval has its own polynomial. Estimates
include both endpoints even at the cyclic seam. No matching of endpoint
values is needed.

Assume the weighted Stage 1 correction, the RT parity conventions,
the [optical source and clock identities](../../../output/verification/reduced/continuum_source.md),
and the fresh spatial estimates at the true rising-turn origin
\(s_j=\phi+2\pi j/1024\). The strip calculation takes only the pinned
[raw RT table](../../../output/verification/inputs/rt/README.md).
For interpolation we use the new spatial samples, their full packet
allowance \(a\), and their high-output band bounds. The discrete errors
include omitted radial modes. Any use of the result in a finite evolution
requires the same temporal polynomial and phase convention.

## Certified bounds

The run used the freshly rebuilt spatial arrays directly. The proposal
and spatial digests agree. All 80,621,568 power coefficients on the
2,048 panels passed the Newton residue check. The receipt records
the temporal array SHA-256
`25953161887c5883b8312794f901275fb42734b9d959bef20c86e59094c25a13`.

The full knot allowance satisfies \(a<3.038151\cdot10^{-15}\).
In the low-output proof below, \(r<1.078343\cdot10^{-11}\),
\(B_6<2.598780\cdot10^{-8}\) and \(r_f<5.602397\cdot10^{-11}\).
These give the uniform estimates
\[
 \|B_f\|_\infty<45.79516,\qquad
 E_P<1.979175\cdot10^{-10}.
\]

Every entry is a strict upper bound obtained by rounding the corresponding
exact fraction upwards. The three leading rows give the full-output errors
for the spectral comparison. The last three split its first input band.

| Input degrees | High output at knots | \(B_2\) | High output everywhere | Full error everywhere |
|---|---:|---:|---:|---:|
| 0–48 | 3.948058e-7 | 1.510450e-9 | 3.949946e-7 | 3.949946e-7 |
| 49–64 | 1.316631e-4 | 1.492400e-7 | 1.316818e-4 | 1.316818e-4 |
| 65–80 | 1.371498e-2 | 2.756872e-6 | 1.371533e-2 | 1.371533e-2 |
| 0–16 | 1.143765e-10 | 7.417678e-11 | 1.236485e-10 | 2.333673e-10 |
| 17–32 | 1.406417e-9 | 7.918789e-11 | 1.416316e-9 | 1.430078e-9 |
| 33–48 | 3.948041e-7 | 1.459032e-9 | 3.949864e-7 | 3.949865e-7 |

## Uniform complex continuation

Keep the real scale \(\nu\in\nu_0+[-\epsilon,\epsilon]\) fixed, with
\(\epsilon=2^{-277}\). First take the finite reference on
\(|\Im s|\le3/5\). Separately at real \(s\), add the correction fields
multiplied by \(\zeta/\epsilon\) for \(|\zeta|\le\eta=10^{-4}\).
This second family requires the unknown fields only on the real domain.
A shared upper bound covers both families.

Set \(Z=1-x\), \(A=(1+x)^{-1}\), \(z=ZA\),
\(q_i=\omega_i(s-\log(1+x)/\nu,-z)\), \(c=\nu-\omega_2(s,1)\), and define
\[
 H_c=1+zq_2/\nu,\quad
 I(z)=\int_z^1\frac{q_2(u)}{\nu(1+u)}\,du,\quad
 E=e^{-I},\quad J=EH_c,\quad y=ZE,
\]
\[
 P_g(z)=\int_0^z\frac{u q_4(u)^2}{(1+u)\nu^2 H_c(u)}\,du,
 \qquad G=\frac{\nu}{c}\exp(P_g-I(0)).
\]
All ray quantities in the integrals are evaluated at their integration
point. For the physical solution \(y_x=-J\),
\(n=-q_4 A/(\sqrt2\nu J)\) and \((\log g)_y=2yn^2\) with unit central
value give \(g=e^{P_g}\). Since \(J(1)=e^{-I(0)}\), the clock identity
\(c=\nu J(1)\int_0^1 Jg\,dx\) gives \(G=g/\int Jg\).
Away from the physical solution the displayed exponential defines a
holomorphic extension whose denominators are checked directly. We never
assume the clock identity for arbitrary complex perturbations.

### Spatial cells and the signed clock

For field index 2 or 4 let \(d_{mn}\) be the complex dyadic RT coefficient
and \(w_j=2-\mathbf1_{j=0}\). For positive \(m\) the paired Fourier terms
at frequency \(m/2\) are bounded by \(2\cosh(3m/10)\) times the modulus
of the radial coefficient. This follows by pairing the two exponentials,
including the real ray shift. The zero mode is real. Form the trace at
\(+1\) by summing the full \(w_n d_{mn}\) first, retaining the signed zero
mode. The real part of the resulting \(c\) stays positive.

For the radial estimate use 2,048 **equal intervals in \(z\)**. At their
endpoints compute \(T_n(-i/2048)\) by the exact integer recurrence for
\(2048^n T_n(-i/2048)\), then floor in units \(1/S=2^{-112}\).
For \(m<80, n<88\) combine complex coefficients in each time row before
taking moduli by integer square roots rounded up. Keep the signed real
constant mode. Define
\[
 L_{ab}=\sum_{m,n}w_m w_n
 (|\Re d_{mn}|+|\Im d_{mn}|)\cosh(3m/10)(m/2)^a n^{2b}.
\]
These full-table sums bound mixed derivatives. Indeed
\(T_n'=n U_{n-1}\) is a nonnegative Chebyshev sum of total weight \(n^2\)
by the finite sine quotient. Repeated differentiation costs at most
\(n^{2b}\).

At both endpoints add in modulus the omitted part of \(L_{00}\), plus
\[
 L_{00}/S+L_{02}/(8\cdot2048^2)+\eta.
\]
The second term controls the interior error of **linear interpolation
with the time argument fixed**. For each desired point choose that
point's shifted time and use the same time at both bounding endpoints.
The endpoint estimates hold for every such time. This handles the ray
shift without differentiating it in this interpolation step. The linear
remainder in complex modulus follows by applying a norming real functional.
Taking the smaller and larger endpoint real bounds, and the larger modulus,
now covers the entire cell. The final term pays for the second family.

On cell \([(i-1)/2048,i/2048]\), write \(r=i/2048\),
\(l\le0\le u\) for bounds on \(\Re q_2\) enlarged to include zero, and
\(v_j\) for the field moduli. With \(\nu_-\) a positive lower endpoint,
\[
 h_i=1+r l/\nu_-\le\Re H_c,\qquad |H_c|\le1+r v_2/\nu_-.
\]
Upper sums of \(-l/((2048+i-1)\nu_-)\),
\(u/((2048+i-1)\nu_-)\) and
\(r v_4^2/((2048+i)\nu_-^2h_i)\) bound respectively
\(-\Re I,\Re I,|P_g|\) at every endpoint and interior point. These are
the cell suprema of the positive weights times the cell lengths. The
calculation gives
\[
 \Re c>.23956,\quad \Re H_c>.47336,\quad
 -.886<\Re I<1.636,\quad |P_g|<10.119,\quad |G|<42241.
\]

### Operator norm on the two families

For the auxiliary family add to each \(L_{ab}\), \(a+b\le3\), the term
\[
 \eta 2^{-a}\max_{m\ge0}m^a(64/65)^m\,
 \max_{n\ge0}n^{2b}(4/5)^n .
\]
This follows by factoring out the weighted coefficient sum. Ratios of
successive positive terms decrease, so the first nonincrease gives the
maximum. Along a ray, substitute into this majorant Taylor series the
increments bounded coefficientwise by
\((t+t^2/2+t^3/3)/\nu_-\) and \(2(t+t^2+t^3)\). Replace each constant
term by its cell supremum. This gives derivative caps divided by the
factorial for \(q_2,q_4\) through order three.

Write \(h=A q_2/\nu\), \(R=H_c^{-1}\), \(F=E^{-1}\), and
\(U=q_4 A/(\sqrt2\nu)\). Differentiate \(H_c R=1\) recursively using the
lower bound on \(\Re H_c\). The two exponential recurrences follow from
\(E'=-hE,F'=hF\). For \(G\), only the first derivative is needed and
\(G'=-G Z A^2 q_4^2 R/\nu^2\). For
\(\mathcal H_j v=\int_0^1 t^j v(1-t+tx)\,dt\)
the Taylor coefficient at order \(k\) costs at most the corresponding
one for \(v\) divided by \(1+j+k\).

Take \(f\in PH\), \(\|f\|=1\). Then \(|f|\le\sqrt2\) by integrating from
the anchor and \(|f'|\le80\) since
\(\sum_{j=0}^{79}(2j+1)=80^2\) and \(|P_j|\le1\) on the real interval.
Use the following expressions in the majorant algebra, replacing every
sum by addition of absolute caps and products by ordinary convolution.
\[
 n=-UFR,\quad w=2n-ZR n_x,\quad V=\mathcal H_1(fR),\quad e=F^2 V,
 \qquad \ell=\int_x^1 4ynJe\,dx',
\]
\[
 D=G\left(\ell-\int_0^1 JG\ell\,dx\right),\quad B=F\mathcal H_0(JD),
 \quad t=2ZF^2,\quad a_c=E^2J,\quad b_y=t\mathcal H_2(a_c n^2 G).
\]
In \(\ell\), \(4ynJe=-4ZUFV\), so the value cap uses
\(\int_0^1 Z\,dx=1/2\). In the source, \(J^2 w_y=-J w_x\), giving
\[
 Nf=cJ\left[-w_x B+J\left((2w-3n)t\mathcal H_2
 (a_c(2nGe+n^2D))+(6yn^2G-3b_y)e+2yn^3D\right)\right].
\]
Only the first two coefficients of this expression are used. They need
\(w\) through order two and \(n\) through order three. Padding unused
higher entries of short jets with zeros never feeds a required entry.
The Euclidean combination of the value cap and first derivative cap
bounds the anchored operator norm by \(M<1.243\cdot10^{29}\).

The denominator checks and integration over fixed compact intervals give
holomorphic dependence with values in \(\mathcal L(PH,H)\), also after
taking the one required spatial derivative. Cauchy's coefficient bound in
\(\zeta\) at real time gives the correction
\(D_*=M\epsilon/(\eta-\epsilon)<5.116\cdot10^{-51}\).
The finite reference source is periodic since its dependence on field
4 is even. Shifting each Fourier coefficient contour to the appropriate
strip boundary yields a trigonometric polynomial \(S_K\) of degree 194
with
\[
 \|NP-S_K\|_\infty\le b =
 D_*+2M e^{-3(194+1)/5}/(1-e^{-3/5})<8.481\cdot10^{-22}.
\]
All exponential estimates here use rational Taylor bounds. Positive
arguments are halved to at most \(1/2\), summing through degree 30 plus
twice the next term, then squared back upwards. The negative exponent
uses the alternating upper truncation of degree 32. For cosh we use
\((u+1/u)/2\), increasing on \([1,\infty)\), with \(u\) an upper power
of \(\exp(3/10)\). All rational shortcuts round outwards, including
the correction, which is rounded on the finer scale \(S^{-3}\).

## Between knots

Let \(V\) be a projection of \(S_K\), possibly restricted to an input
band. At the knots suppose its error from a matrix sequence, extended by
zero rows if necessary, is at most \(e\). Let \(d_j\) be the maximum
Frobenius norm of the sequence's centered cyclic differences of even
order \(j\), with spacing \(h=2\pi/1024\). Then
\[
 h^j\|V^{(j)}\|_\infty\le B_j=
 \frac{d_j+2^j e}{1-\tfrac12(194h)^2(1/4+j/12)}.
\]
To prove this, choose a real norming functional at a point where the
derivative has peak norm \(m\). Applied to \(V^{(j)}\) it gives a real
trigonometric polynomial \(p\) with \(p\le m\) and zero derivative at
that point. The scalar Bernstein inequality twice gives
\(\|p''\|_\infty\le194^2m\). Indeed if a degree \(k\) scalar polynomial
had derivative greater than \(k\|p\|_\infty\), a sinusoid of frequency
\(k\) and amplitude slightly above \(\|p\|_\infty\) could be chosen to
cross there with smaller positive slope. Alternating signs of the
difference at the extrema force a zero in each of the \(2k\) gaps, and
in that increasing gap two additional zeros, impossible by polynomial
degree. Negation covers the opposite derivative.

The difference divided by \(h^j\) averages the derivative at the nearest
knot plus \(j\) independent uniform shifts in \([-h/2,h/2]\), by repeated
integration. The second moment about the peak is at most
\(h^2(1/4+j/12)\). Taylor's inequality bounds this average from below,
while perturbing the samples costs at most \(2^j e\). This proves the
formula including the cyclic seam. The code uses \(\pi<22/7\), also
immediate by integrating \(x^4(1-x)^4/(1+x^2)\) over \([0,1]\), and
checks positive denominators.

### Low output

Put \(U_0=2^{42}\). Decode the binary64 samples and truncate towards
zero in units \(1/U_0\), producing signed integer matrices \(X_j\).
For each entry of the original low sample \(v\), the discrepancy from
\(X/U_0\) is charged by
\(\lceil2^{40}|U_0v-X|\rceil/(2^{40} U_0)\) using the exact integer
ratio of \(v\). Let \(r\) be the peak Frobenius cap so obtained. The
same test works for any alternate low matrix proposal. Apply the difference
estimate with \(e=a+b+r\), \(j=6\).

On the unit knot interval interpolate at nodes \(-2,-1,0,1,2,3\).
Pairing the six factors symmetrically gives absolute product at most
\(225/64\). The sum of absolute cardinal values at \(x\in[0,1]\) is
\[
 (89-26v^2+v^4)/64\le89/64,\qquad v=2x-1,
\]
by expanding the six cardinal polynomials with signs \(+,-,+,+,-,+\).
Lagrange's remainder applied after a norming functional is therefore
bounded by \(225B_6/(64\cdot6!)\), and sampling error contributes at
most \(89e/64\).

Use \(x=(i+u)/2\) on each half, \(i=0,1\), \(0\le u\le1\).
The proposal comes from rational Vandermonde elimination, followed by
coefficientwise flooring on the \(1/U_0\) lattice. Decode the stored
binary64 coefficients \(q_p/U_0\) back exactly. As a separate check,
at each integer \(s_j=2j-i\) form
\(Y_j=X_j-\sum_{p=0}^5 q_p s_j^p\). For the six local nodes, the
interpolant minus the stored polynomial in integer units is exactly
\[
 R(u)=\sum_{r=0}^5 \frac{\Delta^r Y_{-2}}{2^r r!}
 \prod_{m=0}^{r-1}(u-s_{-2+m}).
\]
Compute every coefficient of \(3840R\) by integer arithmetic and require
it in \([0,3840)\). This tests every signed floor independently of the
proposal stencils. Nonnegativity gives \(\|R(u)\|\le\|R(1)\|_F\).
Taking the largest such charge divided by \(U_0\) gives \(r_f\), hence
\[
 \|PNP-B_f P\|_\infty\le
 E_P=b+225B_6/(64\cdot6!)+89e/64+r_f.
\]
Additionally convert the stored coefficients to Bernstein controls
\(\sum_{p\le j}\binom jp q_p/\binom5p\), all on a denominator of ten.
Convexity bounds the polynomial norm by the largest control Frobenius
norm divided by \(U_0\).

### High output and the full estimate

On an input band \(\Pi\) of width \(w\), truncate the 176 stored high rows
toward zero and use \(e=a+b+\sqrt{176w}/U_0\), \(j=2\). The allowance
\(a\) covers the infinite output beyond the stored rows as well.
Linear interpolation of the **exact** high projection of \(S_K\)
costs at most \(B_2/8\). If \(m_\Pi\) bounds \(\|QN\Pi\|\) at the knots,
convexity between endpoints gives
\[
 E_{Q,\Pi}=m_\Pi+2b+B_2/8,\qquad
 \|(N-B_f)\Pi\|_\infty\le(E_P^2+E_{Q,\Pi}^2)^{1/2}.
\]
The two occurrences of \(b\) compare with the true operator at the
endpoints and inside, respectively. The final step uses orthogonal
outputs. It treats six bands, including the three smaller subbands
of degrees 0–48.

### Arithmetic checks

For NumPy signed sums the code first bounds the maximum input times the
sum of absolute weights by less than \(2^{63}\). The Bernstein control
cost is at most 60 after scaling. For the independent Newton check every
Horner step has its own overflow guard. Since \(|s_j|\le6\), demand
\(|Y_j|\le\sum_{p=0}^5 6^p=9331\). Forward differences cost at most
\(32\) times this and the Newton products have coefficient sum at most
\(7^5\), so \(6\cdot9331\cdot32\cdot3840\cdot7^5<2^{63}\) bounds every
accumulator. All sums of squares use Python integers. Binary64 is used
for transport, with explicit sign, exponent and mantissa decoding,
subnormal handling and rejection of nonfinite or out-of-range values.
No floating-point product or interpolation accuracy assumption is used.

## Replay and trust

Run from the repository root after reconstructing the spatial samples.
Set `SPACE` to the directory containing `spatial.npy`, `spatial_tail.npy`
and their `certificate.json`. Choose a new output directory.

~~~sh
.venv/bin/python -B review/spectral-reconstruction/time/rational_strip.py
.venv/bin/python -B review/spectral-reconstruction/time/panels.py \
    --spatial "$SPACE" --out tmp/spectral-reconstruction/time/replay
.venv/bin/python -B -m pytest -q -p no:cacheprovider \
    review/spectral-reconstruction/time/test_time.py
~~~

The first command is optional. The full verifier rebuilds the strip
internally and matches the shape, band order, coverage and both array digests
against the spatial certificate.
It checks every input digest again before issuing its receipt. The option
`--low-alternate FILE.npy` substitutes an untrusted low proposal at the
lattice projection only. The mandatory error computation still compares
it against the fresh spatial samples entry by entry.

The result `temporal.npy` is C-order binary64, axes panel, power, output
and input, with shape \((2048,6,81,81)\). Each entry is a proven exact
multiple of \(2^{-42}\). The output log `rows.json` records, per knot,
the squared low residual at scale \(2^{82}\), the squared sixth difference
and six high squared second differences at scale \(2^{42}\), then for each
of the two panels the two squared integer norms from the Newton and
Bernstein checks (scales \(3840\cdot2^{42}\) and \(10\cdot2^{42}\)).
Scales here apply before squaring. The receipt preserves hashes of this
log and the temporal array along with exact rational ceilings.

The ten local tests cover altered spatial data, signed truncation and binary64 extremes,
overflow guards, a cyclic difference straddling the seam, signed degree
five data, intentional faults of one lattice unit at every power in both
halves, failed comparison bounds, the Chebyshev and derivative recurrences,
Taylor bounds and invalid reciprocal separation. The mathematical
calculation trusts Python integers, fractions and integer square roots,
checked fixed-width NumPy operations, binary serialization and the host
runtime. It uses no FLINT or Arb operations. The projected-source estimate
alone supplies neither the high-input estimate nor a proof of the finite
evolution, root count or nonlinear claims.
