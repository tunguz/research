# RT rays for the Stage 2 spatial columns

[Producer](rays.py) · [Certificate](certificate.json) · [Direct checks](control.py) · [Check record](control.json) · [Tests](test_rays.py)

The producer reads only the [refined RT table](../../../output/verification/inputs/rt/README.md).
It uses dense real matrix products for the radial sums, the time synthesis and
the cosine projection. All 450 by 1,350 modes are accounted for in each field.
It imports no project modules. The separate control program reads the same
table and the newly produced knots, with its own parser, phase calculation
and Taylor expansions. Both programs trust Python integers and the outward
ball arithmetic of python-flint, including its elementary functions and,
for the producer, its polynomial and matrix operations.

## Result and inputs

Assume the analytic RT solution with the Stage 1 correction bound,
reflection parities and [RT to Bondi chart](../../../output/verification/reduced/rt_geometry.md).
Write \(\nu\) for the true scale and let \(\phi\) be the rising turn
defined below. For \(0\le i<1024\) and \(0\le x\le1\), set
\[
 t_i=\phi+2\pi i/1024,\quad
 c_i=\nu-\omega_2(t_i,+1),\qquad
 q_{a,i}(x)=\omega_a\left(t_i-\frac{\log(1+x)}{\nu},
                        \frac{x-1}{x+1}\right),\quad a=2,4 .
\]
The reflected ray starts at \(-1\). The clock uses \(+1\). These are
knots in RT time. Bounds between time knots need a separate argument.

Each numbered file contains its index i, the scalars nu and c, and the two
rays q2 and q4. For a ray the integer arrays \((A,E)\) specify
\[
 P(x)=2^{-224}\sum_{j=0}^{768} A_j T_j(2x-1),\qquad
 \|\partial_x^k(q-P)\|_\infty\le 2^{-224}E_k,\quad 0\le k\le3 .
\]
A scalar uses one coefficient and one error. The certificate gives the
maximum integer errors. These decimal upper bounds cover both fields
and every time knot.

| Order | Uniform absolute error |
|---:|---:|
| 0 | \(3.95\,10^{-65}\) |
| 1 | \(1.73\,10^{-59}\) |
| 2 | \(1.26\,10^{-53}\) |
| 3 | \(1.07\,10^{-47}\) |

Each scalar error is at most \(2^{-224}\). The output digest hashes the
1,024 numbered files in increasing order, with each file's final newline.

## Phase and clock

The raw decompressed SHA-256 is verified before parsing. The parser checks
the dyadic exponent \(-650\), dimensions, real means, Fourier and radial
parities and the sign and gauge of the first scalar mode. With
\(d_j=2-\mathbf1_{j=0}\), each complex pair \(v_{mn}\) scaled by \(2^{-650}\)
contributes
\[
 d_m d_n T_n(\xi)\Re(v_{mn}e^{im t/2}).
\]
Here \(v\) denotes the already scaled pair. We use
\(\epsilon=2^{-277}\), \(\alpha=65/64\), \(\beta=5/4\).
The hypothesis bounds the sum of the scale error and the four coefficient
errors, weighted by \(d_m d_n\alpha^m\beta^n\) on absolute real and
imaginary parts, by \(\epsilon\). Thus trace corrections on the real
interval cost at most \(\epsilon\), and first time derivatives at most
\(64\epsilon\) since \(m/2\le64\alpha^m\).

For the reference polynomials \(A(z),B(z)\), sum the field 4 rows
against \(T_n(0)=1,0,-1,0,\ldots\) and field 2 against \(T_n(1)=1\),
respectively. Their real parts at \(z=e^{it/2}\) give the two
reference traces. Write \(M_k=\sum_m |A_m|(m/2)^k\) and let
\(a(t)=\Re A(e^{it/2})\). The true axis trace has opposite signs
at \(1/4,3/8\), positive first, and its derivative is at most
\[
 a'(5/16)+M_2/16+64\epsilon<-0.9
\]
throughout that bracket. The complement from \(3/8\) to \(1/4+2\pi\)
is covered by 198 consecutive cells of width \(1/32\), starting at
\(3/8\). On each cell the midpoint value of \(a\) plus
\(M_1/64+\epsilon\) is negative. Odd Fourier parity then gives one
decreasing zero modulo \(4\pi\), and one increasing zero displaced by
\(2\pi\). Sign bisection encloses the decreasing zero \(u\). If a midpoint
trace interval \(V\) straddles zero, the mean value theorem confines
the root to the midpoint plus or minus \(\sup|V|/D\), where \(-D<0\)
is the certified upper slope bound.

The axis at \(x=1\) uses \(u=\phi-\log(2)/\nu\). The chart identity
\(n=-q_4/(\sqrt2\,\nu(1+x)J)\), \(J>0\), makes this the rising
physical zero. Indeed, with \(b_0=B_0\), the true clock obeys
\[
 c(t)\ge\nu-b_0-\epsilon-\sum_{m>0}|B_m|>0.24 .
\]
Even Fourier parity gives its integral over a half echo in
\(2\pi(\nu-b_0+[-\epsilon,\epsilon])\), with the scale interval already
charged in \(\nu\). The computation evaluates \(B\) anew at each knot
and enlarges by the correction allowance. Enclosures for \(\nu,\phi\)
are used throughout, including in the finite reference field.

## Dense synthesis and interpolation

Put \(N=768,\ x_l=(1+\cos(\pi l/N))/2,\ y_l=(x_l-1)/(x_l+1)\).
A real basis matrix evaluates \(T_n(y_l)\) using
\(T_{2h+p}=2T_hT_{h+p}-T_p\) for \(p=0,1\) and \(2h+p\ge2\).
Multiply by the raw, multiplicity-weighted real and imaginary coefficient
rows. Rotate each resulting complex amplitude at mode \(m\) through
\(m(\phi-\log(1+x_l)/\nu)/2\). The time matrix contracts the rotated
real and imaginary parts against
\((\cos(\pi im/1024),-\sin(\pi im/1024))\).
Thus all entries enclose samples of the finite reference.

For \(b_0=b_N=1\) and \(b_j=2\) otherwise, multiply these rows by
\[
 C_{lj}=\frac{b_l b_j}{2N}\cos(\pi lj/N).
\]
To check this normalization, the \(b_l\)-weighted sum of
\(\cos(\pi la/N)\) equals the real part of the full \(2N\)-term
root-of-unity sum, zero unless \(2N\mid a\). Applying the cosine product
identity gives the inverse for every column, including degrees 0 and
\(N\). Higher harmonics agree at the nodes with degree
\(\min(j\bmod 2N,(-j)\bmod 2N)\).

For the Bernstein ellipse of parameter \(r>1\) in \(2x-1\), set
\[
 d=(r+r^{-1}-2)/4,\quad p=1-d,\quad z=4d/p^2 .
\]
The filled ellipse satisfies \(|x|+|x-1|\le1+2d\). Thus
\(\Re(1+x)\ge p>0\), \(|x|-\Re x\le2d\) and
\(|\arg(1+x)|\le(r-r^{-1})/(4p)\).
For \(y=(x-1)/(x+1)\),
\[
 \left(\frac{|y-1|+|y+1|}{2}\right)^2
   =1+\frac{2(|x|-\Re x)}{|1+x|^2}\le1+z .
\]
Hence time and Chebyshev growth factors per index are at most
\(L=\exp((r-r^{-1})/(8p\nu))\) and \(W=\sqrt{1+z}+\sqrt z\).
Indeed, the time extension averages the two opposite exponentials with
conjugate coefficients. The radial extension is
\(T_n((w+w^{-1})/2)=(w^n+w^{-n})/2\), with \(1\le|w|\le W\).

For \(r=13/10\), the code checks \(L<3/2,\ W<131/100\). The cap
\(M\) sums every absolute real and imaginary part of the reference
with multiplicities and integer weights
\(\lceil(3/2)^m\rceil\lceil(131/100)^n\rceil\).
Using the Laurent coefficient integral on \(|w|=r\) for the transformed
function in \(2x-1\) gives Chebyshev coefficients bounded by
\(2Mr^{-j}\). Markov's inequality applied repeatedly and rescaled to
\([0,1]\) costs at most \((2j^2)^k\) for each harmonic or its alias.
Absolute convergence through derivative order three then bounds the
interpolation error by
\[
 4M(2h^2)^k r^{-h}/(1-(1+1/h)^{2k}/r),\qquad h=N+1.
\]
The denominator uses the largest successive-term ratio, checked below one.

For the unknown field correction use \(r=201/200\). Here \(L<\alpha\)
and \(W<\beta\), so its analytic pullback is bounded by \(\epsilon\).
Every radius \(d\) disk centered on \([0,1]\) lies in this ellipse
by the triangle inequality for the two focal distances. Cauchy's
estimate adds \(k!\epsilon/d^k\) directly to the derivative error.
This avoids interpolating the unknown correction. In particular, a change
in the true scale or phase has already been included in the sampled
reference and the uniform ellipse bounds.

Finally the producer floors the midpoint of each coefficient on the
\(2^{-224}\) grid and charges the upward ceiling of the absolute ball
difference from that grid point. Each such charge enters derivative
order \(k\) multiplied by \((2j^2)^k\), with the order zero factor one.
Integer shifts implement ceilings and floors even for negative inputs.
The two analytic errors are summed and rounded up separately from the
coefficient charges.

## Separate point and derivative checks

The control program uses a 384-bit working precision, a fresh Newton
proposal for the axis crossing and a sign check on either side with
radius \(2^{-266}\). It checks the slope again and evaluates the clock
by direct trigonometric sums. For each \(x_0=0,1/2,1\), put
\(s=(x-x_0)/(1+x_0)\) and choose \((q,b)=(1,2),(3,4),(1,1)\),
respectively. Then \(y=1-b/(q(1+s))\). The integers
\(U_{nk}=q^n[s^k]T_n(y)\) satisfy
\[
 U_{n+1,k}=2\sum_{j=0}^k a_jU_{n,k-j}-q^2U_{n-1,k},
 \qquad (a_0,a_1,a_2,a_3)=(q-b,b,-b,b).
\]
Contract these integers with the table over a common denominator
\(q^{1349}2^{650}\). Multiply the resulting jets by the binomial series
of \((1+s)^{-im/(2\nu)}\) through degree three, and by
\(k!/(1+x_0)^k\) at each resulting order. Direct sine and cosine
sums now evaluate the finite reference derivatives. The correction
uses Cauchy's estimate at the smaller radius \(1/200000<d\).

The delivered polynomials and their derivatives are evaluated separately
using integer Chebyshev recurrences at \(2x_0-1=-1,0,1\).
The direct interval enlarged by the correction must lie within each
delivered error bound. All 24,576 field checks and 2,048 scalar checks
passed. These point checks test implementation and conventions. The
ellipse argument supplies coverage of the full spatial interval.

## Reproduction

Run from the repository root with python-flint. The certificate and
control JSON files are outputs. The checked-in copies are useful for
comparison only.

~~~sh
s=review/spectral-reconstruction/rays
w=tmp/spectral-reconstruction/rays
.venv/bin/python -B "$s/rays.py" --out "$w" --jobs 6
.venv/bin/python -B "$s/control.py" --out "$w"
.venv/bin/python -B -m pytest -q -p no:cacheprovider "$s/test_rays.py"
cmp "$w/certificate.json" "$s/certificate.json"
cmp "$w/control.json" "$s/control.json"
~~~
