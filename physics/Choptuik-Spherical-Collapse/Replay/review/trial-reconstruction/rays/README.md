# Stage 2A. From the RT coefficients to the true launch rays

[Generator](build.py) · [Control computation](test.py) · [Pinned certificate](certificate.json)

This step assumes the real analytic solution and weighted correction estimate
from Stage 1, its parity and gauge, and the optical chart identities. The
only numerical input is the refined [RT table](../../../output/verification/inputs/rt/README.md).
The generator extracts the raw bytes and checks their SHA-256. No phase,
clock, nodal, or polynomial result is an input. The standard library
suffices. In particular, all decisions use integers or exact fractions.

From the repository root, choose a fresh output directory. Python 3.10 or
newer supports the strict length checks. The optional parallel path uses
POSIX fork. One worker uses no multiprocessing.

~~~sh
d=review/trial-reconstruction/rays
w=tmp/trial-reconstruction/rays
python3 -B -S "$d/build.py" --out "$w" --jobs 8
python3 -B -S "$d/test.py" --out "$w"
~~~

The first command generates rays.json and certificate.json. Only the
second reads a pinned certificate. It compares certificates and checks
the digest of the generated rays. The two files reproduced byte for byte
with 1, 8 and 16 workers.

## Output contract

Scalar pairs in rays.json denote \((c\pm e)/2^{320}\).
For each field \(i=2,4\) the entry q\(i\) contains 1,025 integer coefficients
\(c_j\) and four nonnegative integers \(E_k\). Set
\[
 p_i(x)=2^{-320}\sum_{j=0}^{1024}c_jT_j(2x-1),\qquad
 f_i(x)=\omega_{i,\mathrm{true}}\left(
 \phi-\frac{\log(1+x)}{\nu},\frac{x-1}{x+1}\right).
\]
There is **no halving** of either endpoint coefficient. For every
\(0\le k\le3\) the claim is
\(\|\partial_x^k(f_i-p_i)\|_{\infty,[0,1]}\le 2^{-320} E_k\).
The derivatives are ordinary derivatives in \(x\). The following bounds
round upward for both fields. The output integers retain more precision.

| Order | Uniform error |
|---:|---:|
| 0 | \(4.489\,10^{-79}\) |
| 1 | \(3.138\,10^{-73}\) |
| 2 | \(3.949\,10^{-67}\) |
| 3 | \(5.915\,10^{-61}\) |

| Scalar | Lower endpoint | Upper endpoint |
|---|---:|---:|
| \(\nu\) | 0.1683070789634499695101349790428574207210 | 0.1683070789634499695101349790428574207211 |
| \(T\) | 1.7227262011139106749857559727881918622210 | 1.7227262011139106749857559727881918622211 |
| \(\phi\) | 4.4219874778161759380075709027270345634930 | 4.4219874778161759380075709027270345634931 |
| \(\rho\) | 0.3473214476856493752735204234824907549412 | 0.3473214476856493752735204234824907549413 |

## Arithmetic

Inside the generator intervals are closed integer endpoint pairs in units
\(1/Q=2^{-400}\). Multiplication takes all four corners before floor and
ceiling. Negative integer scaling swaps endpoints, and inverses require
strict positivity. The output conversion encloses both endpoints after
fixing each midpoint on the coarser grid. The console displays a floating
approximation of each error for convenience only.

* Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\) uses 100
  rational terms for each arctangent with the next term as upper correction.
* For \(0\le x\le 1\), write \(z=x/(2+x)\). Twice the first 145 terms of
  the atanh series enclose \(\log(1+x)\) after adding an interval from
  zero to \(9/(4\cdot291\cdot3^{291})\). This follows by dominating the
  positive tail by a geometric series at \(z=1/3\).
* For \(|u|\le4\), real and imaginary-argument exponentials use the
  first 161 Taylor terms. Each retained term uses interval arithmetic.
  By the integral remainder the error per component is at most
  \(81\cdot4^{161}/161!\), since \(e<3\). Complex multiplication
  followed by repeated addition of indices gives all harmonic intervals.

## Axis, clock and orientation

Write \(D=2^{650}\). Each Fourier and radial pair \((a,b)\) is multiplied
by \((2-\delta_{m0})(2-\delta_{j0})\) at parsing. With these multiplicities
included, its contribution to the real field is
\[
 D^{-1} T_j(\xi)\{a\cos(mt/2)-b\sin(mt/2)\}.
\]
The code checks the raw dimensions, frequency parities, real zero modes,
odd radial parity of field 1 and the reference Fourier gauge. In field 4
the index \(m\) is odd. In field 2 it is even. The axis trace
\(A(t)=\omega_{4,\mathrm{ref}}(t,0)\) and the cone trace
\(B(t)=\omega_{2,\mathrm{ref}}(t,1)\) follow by summing **all** radial
coefficients with weights cycling through \(1,0,-1,0\) and with all weights
one, respectively. Write \(M_k(F)\) for the sum over frequencies of the
absolute real plus absolute imaginary trace coefficients, divided by \(D\)
and multiplied by \((m/2)^k\) within the sum. These are derivative bounds.

Let \(\epsilon=2^{-277}\). Stage 1 bounds the scale correction and each
field correction by \(\epsilon\), with field weights
\((65/64)^m(5/4)^j\) including multiplicities. Hence all true real traces
have errors at most \(\epsilon\) and their time derivatives have errors
at most \(64\epsilon\), using \(m/2\le64(65/64)^m\).
Let \(\nu_0,b_0\) be the reference scale and constant coefficient of
\(B\). The cone clock has derivative \(\nu-B_\mathrm{true}(t)\).
The computation gives
\[
 \nu_0-b_0-2\epsilon-M_0(B)+|b_0|>0.240788,
 \qquad T\in 2\pi(\nu_0-b_0+[-2\epsilon,2\epsilon]).
\]
Indeed the nonconstant even frequencies integrate to zero over \(2\pi\).
The scale ranges over \(\nu_0\pm\epsilon\), and \(\rho=\exp(-2\pi\nu)\).

On \([1/4,3/8]\) the true axis trace starts positive and ends negative.
Its derivative is bounded above by the enclosure of \(A'(5/16)\) plus
\(M_2(A)/16+64\epsilon\), giving a bound below \(-0.978767\).
The complementary segment from \(3/8\) to \(1/4+2\pi\) is covered by
198 closed cells of length \(1/32\). Each midpoint upper bound for \(A\)
plus \(M_1(A)/64+\epsilon\) is below \(-0.022374\). The true field
changes sign under a shift by \(2\pi\). These signs and strict slope
therefore isolate every crossing up to this symmetry. The generator
bisects the decreasing crossing. At a midpoint of unresolved sign, the
true root is at distance at most the largest absolute endpoint of the
corrected midpoint interval divided by the certified lower slope magnitude.
Intersection with this bracket is justified by the mean value theorem.

If the decreasing axis crossing has time \(u_*\), its launch time is
\(\phi=u_*+\log(2)/\nu\). The resulting section is the rising one.
Indeed the axis value of \(n\) is the negative of this trace times a
positive factor by the optical identity and \(J>0\), the latter checked
in the chart calculation. The physical clock increases. The certificate
records the axis bracket, slope upper bound and complementary ceiling in
units \(1/Q\). The clock floor is an exact fraction.

## Interpolation on the optical ray

For the ellipse of parameter \(R>1\) in \(2x-1\), put
\(a=(R+R^{-1})/2,\ b=(R-R^{-1})/2,\ d=(a-1)/2,\ p=1-d\).
The code checks \(p>0\). Thus the logarithm has a common analytic branch,
and the absolute imaginary part of the time is at most \(b/(2p\nu)\).
The growth per Fourier index is at most \(\exp(b/(4p\nu))\).
On the ellipse boundary,
\(|x|=(a+\cos\theta)/2,\ \Re x=(1+a\cos\theta)/2\). Consequently
\[
 \left(\frac{|\xi+1|+|\xi-1|}{2}\right)^2-1
 =\frac{2(|x|-\Re x)}{|1+x|^2}\le \frac{4d}{p^2},
 \qquad \xi=(x-1)/(x+1).
\]
If \(4d/p^2<((B-B^{-1})/2)^2\), this places \(\xi\) inside the
radial ellipse of parameter \(B\). In particular \(|T_j(\xi)|\le B^j\).
The boundary bounds extend to the interior by analyticity.

The finite reference uses \(R=13/10\), with tested time and radial
factors \(3/2,131/100\). For each index the generator rounds each
factor's power up to an integer, multiplies these two weights, and sums
against the absolute components of the original table. The resulting
bounds \(M_2<21.039,\ M_4<43.181\) are stored as fractions under
weights. Here subscripts indicate **fields**. The reference is always
evaluated with the true uncertain \(\nu,\phi\). In particular there is
no comparison at a rounded launch phase.

By the Laurent coefficient formula the shifted Chebyshev coefficient
at \(j>0\) has absolute value at most \(2M_i R^{-j}\).
At the Lobatto nodes \(x_j=(1+\cos(j\pi/N))/2\) with \(N=1024\),
a mode above degree \(N\) agrees with the mode obtained by reducing
its index modulo \(2N\) and reflecting into \([0,N]\). Both modes have
ordinary derivative of order \(k\) bounded by \((2j^2)^k\), by
iterating Markov's inequality on the shifted interval. For \(h=N+1\)
the cost of all aliases and omitted modes is at most
\[
 \frac{4M_i (2h^2)^k R^{-h}}{1-(1+1/h)^{2k}/R}.
\]
The denominator uses a checked upper bound below one on successive ratios.
The unknown RT correction uses a separate ellipse of parameter \(201/200\)
with factors tested against \(65/64,5/4\). The weighted norm bounds its
analytic value there by \(\epsilon\). A disk of radius \(d\) centered
at any real point of the interval fits inside this ellipse by the
sum-of-distances test. Cauchy's estimate adds
\(k!\epsilon/d^k\) to the ordinary derivative error.
The certificate's charges include both terms, rounded up in units
\(2^{-320}\).

## Nodal uncertainty and transform

For node evaluation only, round every reference component after
multiplicities to units \(1/S=2^{-320}\). Sum all absolute rounding
errors with their exact numerators. This includes every component
rounded to zero. Real trigonometric and Chebyshev factors have absolute
value at most one, so this sum bounds the value error. At each node use
\[
 T_{2j}=2T_j^2-1,\qquad T_{2j+1}=2T_jT_{j+1}-T_1
\]
on the interval for \(\xi\). Replace the resulting intervals by grid
midpoints and charge the largest half-width rounded upward times the
absolute mass of the rounded coefficients. The remaining Fourier sum
uses integer dot products with the radial midpoints and interval
harmonics. These are bounds for nodes of the full finite reference.

Write \(z_j\pm r_j\) for the actual resulting node intervals,
\(C_l\pm r_C\) for the cosine table with a common upper radius,
\(w_j=1\) at the endpoints and \(2\) inside, and
\(d_k=N(1+\mathbf 1_{k=0\ \mathrm{or}\ N})\).
Discrete cosine orthogonality gives a coefficient midpoint and error
bound, in physical units,
\[
 \frac{\sum_j w_j z_j C_{kj}}{d_k}
 \quad\pm\quad
 \frac{\sum_j w_j(r_j+|z_j|r_C)}{d_k}.
\]
Cosine indices use reflection and period \(2N\). This error formula first
uses the true cosine times the sample error and then the sample midpoint
times the cosine error. The generator adds the exact cost of rounding
the coefficient midpoint to \(1/S\). Each coefficient error is propagated
through order \(l\) with factor \((2k^2)^l\), including factor one at
order zero. Thus the node errors enter only through degree-\(N\)
polynomial derivatives. The analytic interpolation and correction costs
already cover the rest.

## Independent controls

The second calculation reparses both full tables using a regular
expression. At \(x=0,1/2,1\) it differentiates the finite reference at
the **exported scalar midpoints**, retaining every mode. If \(\xi=a/b\),
the integer sequence \(p_{j,k}=b^j T_j^{(k)}(\xi)\) obeys
\[
 p_{j+1,k}=2a p_{j,k}+2kb p_{j,k-1}-b^2p_{j-1,k}.
\]
One common denominator permits exact radial summation before applying
the chain rule. The time exponential's \(k\)-th derivative is its value
times \(\prod_{j<k}(-im/(2\nu)-j)/(1+x)^k\). The control uses rational
logarithm terms and separately rounded Taylor monomials followed by
sequential complex powering. With \(U=2^{380}\), the base error is at
most \(256/U\) from at most 161 monomial roundings, two angular units
and a Taylor remainder below one unit. Each further power costs at most
\(514/U\) because its previous approximate modulus is checked below two.
The error times the absolute derivative mass is included before checking
all 24 inclusions. These tests diagnose implementation mistakes. Uniform
validity follows from the preceding enclosure argument.

Synthetic controls exercise the extrema of signed products, including
1,024 negative scalar examples, every DCT-I basis vector at degree 32,
and rejection of five invalid inputs. No claim here independently
establishes Stage 1 existence, the optical identities, or any transport
comparison.
