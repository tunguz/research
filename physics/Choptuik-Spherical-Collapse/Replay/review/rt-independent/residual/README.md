# Exact Stage 1 reference residual

[Certificate](certificate.json) · [Driver and norms](proof.py) ·
[Products and linear equations](res.cpp) · [Controls](test_residual.py)

For the two [RT dyadic tables](../../../output/verification/inputs/rt/README.md)
let \(A=(\mu_A,\omega_A)\) be the first, and
\(B=(\mu_B,\omega_B)\) the refined reference in the file named
RefAplusB. Write \(\mathcal Q=S\Xi\Gamma_2\) for the selected primary
bilinear map. In the joint reference norm the following strict upper
bounds hold.

| Quantity | Upper bound |
|---|---:|
| \(\|\omega_A\|\) | \(14.426\) |
| \(\|\mathcal Q(\omega_A,\cdot)\|\) | \(10.137\) |
| \(\|\Gamma_2^\sharp(\omega_A,\cdot)\|\) | \(7.436\) |
| \(|\mu_B-\mu_A|\) | \(43\cdot2^{-40}\) |
| \(\|\omega_B-\omega_A\|\) | \(94\cdot2^{-32}\) |
| \(\|\omega_B-\omega_A\|+2^{-277}\) | \(2^{-25}\) |
| \(\|S\Omega^+(\mu_B,\omega_B)\|\) | \(15312135\cdot2^{-320}\) |

These are polynomial and operator bounds for the contraction argument.
They require no assumption of existence of the desired spacetime.
Existence requires the separate inverse, nonlinear and constraint
arguments.

## Reproduction

The driver accepts the two raw references only as numerical inputs,
checking SHA-256 on the original bytes after lossless decompression.
It compiles its own executable and creates all prime and transform data
in a fresh temporary directory. Run from the repository root with
Python 3.12, a C++20 compiler supporting 128-bit integers on a 64-bit
long ABI, and GMP with C++ headers and libraries. Set GMP_PREFIX to
their installation prefix if needed. FLINT and Arb are unnecessary for
this part.

~~~sh
.venv/bin/python -B -S review/rt-independent/residual/proof.py --workers 8
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/rt-independent/residual
~~~

The first command performs the full calculation and requires the
result to agree byte-for-byte. Add the flag --write only to issue a
new certificate. Exact dyadic results for every norm are rounded
upward once onto a \(2^{-400}\) lattice in the report. The report
also contains hashes of the decimal strings of the full integer
weighted sums.

## Data and norm

Time frequency \(m\) represents \(e^{im\tau/2}\); a radial index \(n\)
represents Laurent degree \(n\) in \(r\), with
\(\xi=(r+r^{-1})/2\). Negative radial indices copy the positive ones,
and negative time indices use complex conjugation. Thus the published
Chebyshev coefficients on nonnegative indices represent \(c_n T_n\),
where \(c_j=2-\mathbf 1_{j=0}\). The contribution of a single
coefficient \(z\) is
\[
 c_m c_n(65/64)^m(5/4)^n(|\Re z|+|\Im z|).
\]
The fields have only even \(m\) except field four, which has odd \(m\).
Field one has only odd \(n\). Check these properties together with
reality at \(m=0\) and \(\Re v_{4,1,0}=0\) by parsing all entries.
The first table has \(41\times101\) entries per field with scalar and
field denominators \(2^{32},2^{70}\). The second has
\(450\times1350\) with both denominators \(2^{650}\). Zero extend and
left shift the coarse field by 580 bits before subtraction.

Each absolute sum in radius is evaluated as an integer. With highest
index \(d\), start at zero and for \(j=d,\ldots,0\) multiply the
accumulator by five and add \(c_j a_j4^{d-j}\). The common denominator
is \(4^d\) times the field denominator. Repeat in time with 65 and 64
in place of 5 and 4. This gives exactly the specified real coefficient
norm. The native bounds for the reference and its difference have
additional denominator \(2^{6\cdot449+2\cdot1349}\). A second reader
using Python arrays checks the coarse norm with direct integer powers.

## Signed kernels

Use the notation of [RT, §3](https://arxiv.org/abs/1203.3766v1).
Split fields two through four into their even and odd radial parts
and write the seven sectors in order as
\(\omega=(a,b+c,d+e,f+g)\). The selected quadratic polynomial times
four is
\[
 P(a,b,c,d,e,f,g)=
 \begin{pmatrix}
 4[(b-d)a-2be+2fg]\\
 a^2-4ac+8b^2-4c^2\\
 4(f^2-g^2-b^2)-a^2+4ac\\
 8(bf-cg)
 \end{pmatrix}.
\]
The projection to these polynomials and the sharp equations uses the
separate geometric identities. For the unit input type \(u\), the
primary convolution kernel is
\((P(v+u)-P(v)-P(u))/8\). Here \(u\) is an algebraic sector unit,
so each entry of this polarized difference is linear in the
coefficient tuple \(v\). The sharp kernels in order of odd field one
and even and odd field two are the columns of
\[
 \tfrac12\begin{pmatrix}
 2(b-d)&-a-2e&2(b+d)\\
 a-2c&-a+4b-2c&-a+4b-2c
 \end{pmatrix}.
\]

The real 1-norm on complex numbers is submultiplicative. The exponential
weights obey the same product bound by the triangle inequality on
the two signed indices. The input sectors have disjoint supports by
field and parity, so their norms add. Take the largest column sum
after combining the signed kernel coefficients at each site. This
bounds the operator on all input modes by weighted convolution.
At pure sector units the largest output sums over the first input
sector are \(1,3,1,1/2,1,1,1\) for the primary equation and \(1,2,3\)
for the sharp equation. Both bilinear norms are therefore at most 3.
At \(\omega_A\) the calculation accumulates the full kernel norm of
every column with integer powers before taking the maximum.

## A transform with both parity indices folded

All transform inputs are the integer numerators from the second table.
Let \(u\) be the time Laurent variable and \(r\) the radial one. For
time and radial parities \(s,p\), store
\(u^s r^p C(U,V)\) with \(U=u^2,V=r^2\). Positive indices
\(m=2h+s,n=2k+p\) correspond to \(h,k\). Their reflections use
\(-h-s,-k-p\), with time conjugation. Every sector has a unique
pair of parities. Both signed time partners and both radial partners
are entered, agreeing at duplicated axes. The seven arrays \(a,\ldots,g\)
below are polynomials in \(U,V\) after stripping the single factors.

Multiplication by \(U\) is required for two odd time inputs, and by
\(V\) for two odd radial inputs. Consequently the four folded output
polynomials are
\[
 \begin{aligned}
  &4[(b-d)a-2be+2Ufg],\\
  &Va(a-4c)+8b^2-4Vc^2,\\
  &4[U(f^2-Vg^2)-b^2]-Va(a-4c),\\
  &8(bf-Vcg).
 \end{aligned}
\]
Their stripped factors are \(r,1,1,u\), respectively. The full
physical output support obeys \(|m|\le898,\ |n|\le2698\). The folded
indices lie between \(-449,449\) and between \(-1349,1349\).
Lengths \(1024,4096\) therefore separate all output exponents
modulo the two transform lengths. The extra positive positions for
\(m=899\) and \(n=2699\) must give zero, which is checked explicitly.
The radial array is also tested for the expected reflection.

For each of 22 primes select \(q=k2^{32}+1\), with \(2^{29}<k<2^{30}\)
odd, and the element \(\zeta=3^k\bmod q\). The native program checks
\(2^{61}<q<2^{62}\), oddness, and \(\zeta^{2^{31}}=-1\bmod q\).
For every prime divisor \(p\) of \(q\) the image of the element has
order exactly \(2^{32}\), forcing \(p\ge2^{32}+1>\sqrt q\).
Thus \(q\) is prime. Coprimality between the moduli is also tested
by the CRT inversions.

Use \(\zeta^{2^{32}/l}\) for a transform of length \(l\).
Ordinary radix-two butterflies on bit-reversed input evaluate at
all powers of this root. Indeed, separating even and odd terms in
each length-\(2w\) polynomial gives the two length-\(w\) evaluations
and the twiddle times the odd one enters with opposite signs on the
two halves. The frequency reversal after the same transform gives
evaluation at the inverse roots. The two-dimensional calculation
applies a transform along each axis with an intervening transpose.
Orthogonality of the roots shows that forward evaluation,
multiplication and the two inverse transforms recover the cyclic
products times \(1024\cdot4096\).

Embed \(i\) as the order-four root. For each output coefficient
the two time partners have images of \(x+iy,x-iy\). Add the two
values and divide by twice the transform area to recover \(x\).
Subtract them and multiply by \(-i\) divided by the same denominator
to recover \(y\). The normalization is checked in the field.

## Native arithmetic and unique lift

Set \(D=2^{64}\). In Montgomery representation, multiplication uses
\(z=xy\), \(h=-z/q\bmod D\) and \((z+qh)/D\), subtracting \(q\)
once if needed. The negative inverse of \(q\) is checked modulo \(D\).
Each input to that product is between zero and \(q-1\).
Since \(z<2^{124}\), \(qh<2^{126}\), their sum fits unsigned 128 bits.
The numerator is divisible by \(D\) and the quotient is strictly below
\(2q\). Residue sums fit unsigned 64 bits. Wraparound is used only
in calculations modulo \(D\). The largest transform address is below
\(2^{22}\) and all sizes and integer indices are bounded by the checked
production dimensions. GMP holds all arbitrary-length integers.

Let \(Q\) be the product of moduli. For each modulus compute
\((Q/q)[(Q/q)^{-1}\bmod q]\). Sum the products of these factors
and the ordinary output residues using exact integer arithmetic.
Reduce modulo \(Q\) and subtract \(Q\) when above its midpoint.
If \(M\) denotes the integer absolute mass of the seven signed input
arrays including both real and imaginary parts, each output has
integer absolute mass at most \(24M^2\), since the sum of absolute
multipliers in any expanded row is at most 24. The checked inequality
\(48M^2<Q\) proves each centered lift is the true coefficient.
In production the two sides have bit lengths 1311 and 1364.
The calculation also checks each lifted coefficient against the cap.

## Linear terms and final sum

With \(Xv=(v-v(\tau,0))/\xi\), the projected linear term is
\[
 [\partial_\tau+\mu_B((1+\xi)\partial_\xi+1)]\omega_B
 +\mu_B X(0,a+2c,-a,2g)^t
\]
where only odd indices are kept on the first row, and the letters
denote the original physical fields with their factors and scales.
The coefficient of the radial operator is
\((n+1)v_n+2\sum_{j>n}jv_j\) from the derivative of \(T_j\).
The coefficient of \(X\) is
\(2(v_{n+1}-v_{n+3}+v_{n+5}-\cdots)\) by matching the nonconstant
coefficients after multiplication by \(\xi\). Its inputs here are
odd. Use descending sums and alternating accumulators. The time
derivative is \(im/2\). In units \(2^{-1302}\), therefore, multiply
the radial integer term by \(4(2^{650}\mu_B)\) and the rotated time
term by \(m2^{651}\), then add the lifted quadratic term.

Take the weighted norm of these signed sums on the whole support.
The four sums have denominator \(2^{1302+6\cdot899+2\cdot2699}\).
Upper bounds on the four rows in units \(2^{-320}\) are
\(1644339.33,2789640.17,5843455.64,5034699.10\), respectively.
The sum is strictly below \(15312135\) in those units.

## Independent controls and trust

The tests expand dense signed synthetic tables, including 650-bit
coefficients, as ordinary monomials in \(\xi\) and signed time powers.
They use direct convolution, polynomial differentiation and division,
and exact binomial expansion back into Laurent coefficients. Every
quadratic and final coefficient and the weighted sums are compared
to the native implementation. Additional checks cover polarization,
the real coarse table, invalid parity, gauge, reality, scale, insufficient
CRT capacity and invalid or duplicated moduli.

The numerical proof assumes ordinary CPython integer, Fraction,
compression and I/O semantics and correct GMP, C++20 compiler, memory,
threading and hardware behavior. Distinct workers own distinct prime
outputs and later distinct time rows. The only shared coefficient
data during each stage are read-only. This calculation uses neither
an earlier residual ledger nor an inverse proposal.
