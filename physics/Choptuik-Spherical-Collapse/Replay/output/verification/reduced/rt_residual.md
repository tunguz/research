# Exact reference residual for the RT equations

[Driver](rt_residual.py) · [Modular product](rt_residual.cpp) ·
[Results](rt_residual.json) · [Tests](../../../tests/test_reduced_rt_residual.py)

This calculation verifies the polynomial inputs to the
[RT contraction estimate](rt_contraction.py) directly from the
[coarse reference](../inputs/rt/RefA.dat) and
[refined reference](../inputs/rt/RefAplusB.dat.xz). Let
\((\mu_0,v_0)\) be the coarse pair and \((\mu,v)\) the refined pair.
The norms below are the real weighted coefficient sums specified in
[the geometric transfer](rt_geometry.md#fourier-and-chebyshev-conventions).
Write \(S\) for selection with regularized division by \(\xi\) and
\(\Xi\) for multiplication by \(\xi\).

| Input | Verified upper bound |
| --- | ---: |
| \(\|v_0\|\) | \(16\) |
| \(\|S\Xi\Gamma_2(v_0,\cdot)\|\) | \(21/2\) |
| \(\|\Gamma_2^\sharp(v_0,\cdot)\|\) | \(8\) |
| \(\lvert\mu-\mu_0\rvert\) | \(43\,2^{-40}\) |
| \(\|v-v_0\|\) | \(94\,2^{-32}\) |
| \(\|v-v_0\|+2^{-277}\) | \(2^{-25}\) |
| \(\|S\Omega^+(\mu,v)\|\) | \(15312135\,2^{-320}<2^{-294}\) |

These are direct checks of \(\mathcal L_1,\mathcal L_2,\mathcal L_3\)
and \(\mathcal L_1^\sharp,\mathcal L_2^\sharp\) of
[Reiterer and Trubowitz](https://arxiv.org/abs/1203.3766). The last
sharp input uses the full correction radius by the triangle inequality.
The finite inverse and exterior operator estimates are separate.
In particular the small polynomial residual by itself proves no
existence statement.

## Signed kernels and norms

All field coefficients have denominator \(2^{70}\) on the coarse
\(41\times101\) grid and \(2^{650}\) on the refined \(450\times1350\)
grid. The respective scalar denominators are \(2^{32}\) and \(2^{650}\).
Both references pass the digest, dimension, reality, time parity,
spatial parity and gauge checks. The refined pair is read independently
in [the geometry check](rt_geometry.py). The difference uses zero
extension of the coarse grid and the exact shift by 580 bits for its
field numerators.

For convolution by a fixed field the operator norm is bounded by the
kernel norm. This follows from submultiplicativity of the exponential
weights and of \(|\Re z|+|\Im z|\). Split the input into the odd
radial part of field 1 and the even and odd radial parts of each of
fields 2, 3, 4. For the sharp system split into the odd first part and
the even and odd second parts. These are disjoint coefficient sets
whose norms add. For each input sector the operator is convolution by
a vector of kernels. In the first primary output one keeps the odd
part of the product, hence the kernel parity opposite to the input.
Taking the maximum of the seven or three column sums bounds the
respective operator on the full infinite-dimensional space.

The function kernels computes these signed multipliers with common
numerators scaled by four or two. The [symbolic column test](../../../tests/test_reduced_rt_residual.py)
substitutes each sector into the [polarized expressions](rt_geometry_algebra.py)
for both parities of the fixed coefficient. All signs combine before
taking absolute values. Time parity makes the fourth coarse field
disjoint from the first three. At each retained nonnegative \((m,n)\)
one adds real and imaginary absolute values, multiplied by
\[
 c_mc_n(65/64)^m(5/4)^n,\qquad c_i=2-\delta_{i0}.
\]
For a nonnegative radial row \(a_j,\ 0\le j\le d\), the descending
Horner iteration gives the integer
\(\sum c_j a_j 5^j 4^{d-j}\). Dividing by \(4^d\) and charging the
time weight gives the exact norm. In the result file a field ending
in times_2pN is the ceiling after multiplication by \(2^N\). The
total defect uses a single final ceiling after summing all four exact
fractions.

## Linear polynomial

Set \(Xf=(f-f(\tau,0))/\xi\), and denote the odd part by \(f_o\).
After selection, the linear term is the parity-preserving first row
of \(D^++\mu\) and the three full rows, plus
\[
 \mu X(0,\ v_1+2(v_2)_o,\ -v_1,\ 2(v_4)_o)^t .
\]
For a fixed time frequency \(m\) and coefficient row \(a_n\),
\[
 [(1+\xi)f_\xi+f]_n=(n+1)a_n+2\sum_{k>n}ka_k,\qquad
 [Xf]_n=2\sum_{\ell\ge0}(-1)^\ell a_{n+1+2\ell}.
\]
The first identity is used only at odd \(n\) for the first row.
Every numerator divided by \(\xi\) in the second term is odd, so its
contribution occurs only at even \(n\). Accumulating the alternating
sum downwards explains the sign reversal when updating the running
value. The time term is \(im/2\). In common units \(2^{-1302}\) a
refined integer coefficient \(a\) contributes \(im\,2^{651}a\) in
time and \(4(2^{650}\mu)\) times the radial integer combination above.
The tests expand finite rows into monomials, differentiate and divide
by \(\xi\) directly.

## Quadratic polynomial and transforms

Write the first field as \(a\), the even and odd radial parts of the
next fields as \(b,c\), \(d,e\) and \(f,g\), respectively.
All letters here are the integer Laurent polynomials before division
by \(2^{650}\). The four products for \(4S\Xi\Gamma_2(v,v)\) in the
same units \(2^{-1302}\) are
\[
 \begin{aligned}
 R_1&=4[(b-d)a-2be+2fg],\\
 R_2&=a^2-4ac+8b^2-4c^2,\\
 R_3&=4(f^2-g^2-b^2)-a^2+4ac,\\
 R_4&=8(bf-cg).
 \end{aligned}
\]
The [projection test](../../../tests/test_reduced_rt_geometry.py)
checks these expressions against the full five-row formulation.
Only the first product is odd in the radial variable.

For time index \(m=2h+s\), use \(s=1\) for the fourth field and zero
otherwise. The transformed index is \(h\) and conjugation reflects to
\(-h-s\). A product of two fourth-field terms contributes an extra
power in \(h\), represented by the time root of unity at each node.
The highest physical frequencies are 898 in the even sector and 897
in the odd sector. The packed support is contained in \([-449,449]\),
strictly shorter than the time transform length 1024. The extra odd
output at 899 must vanish. Radial Laurent indices run from \(-1349\)
to \(1349\) before multiplication, hence at most \(2698\) in absolute
value afterwards. The radial transform length 8192 also prevents
aliasing.

The radial coefficients are even under reversal of Laurent index.
Writing \(H=8192/2\), transform nodes \(j\) and \(H-j\) represent
opposite \(\xi\). Their half-sum and half-difference give even and
odd values. Only \(0\le j\le H\) need storage. Reversing the transforms
recovers both time partners, so their half-sum and their difference
divided by \(2i\) recover real and imaginary coefficients.
Normalization divides by \(1024\cdot8192\) once.

## Integer arithmetic

The driver checks 43 distinct primes \(p<2^{31}\), all equal to one
modulo 8192. Their product \(Q_{\rm CRT}\) exceeds \(2^{1332}\).
The native code checks primality by trial division, and verifies that
the chosen radial root has power 8192 equal to one and power 4096
equal to minus one. Its power 2048 represents \(i\). The radix-two
butterflies use bit-reversed input and twiddles
\(\zeta^{\pm8192j/(2k)}\) for length \(2k\). At each stage the two
length-\(k\) transforms combine by splitting the exponent into its
even and odd parts. Both the forward and inverse transforms are
unnormalized.

Signed inputs use 21 little-endian 32-bit limbs. Starting modular
Horner evaluation with \(-1\) for a negative input implements sign
extension. The code checks little-endian representation. Arithmetic
inside the transform uses Montgomery form with \(B=2^{32}\) and
\(ip=-1\bmod B\) for the stored inverse \(i\). For a product \(x\)
the reduced integer before the final subtraction is
\[
 [x+((xi)\bmod B)p]/B .
\]
Here \(x<2^{31}p\), including during mixed-radix reconstruction when
the second operand can be an ordinary digit from a larger prime.
The numerator is divisible by \(B\) and less than \(3\cdot2^{62}\).
The quotient is below \(3p/2\), so one subtraction suffices.
Residue sums fit 32 bits. Multiplying by the ordinary integer one
takes a transformed value out of Montgomery form.

For successive primes \(p_i\), let \(P_i=\prod_{j<i}p_j\).
The mixed-radix digit for residue \(a_i\) is
\[
 d_i=(a_i-\sum_{j<i}P_jd_j)P_i^{-1}\pmod{p_i}.
\]
The \(P_j\) and inverse multipliers used in the modular operations
are encoded, the digits are ordinary integers. The native sum
\(\sum_i P_i d_i\) uses 22 little-endian 64-bit words, with 128-bit
products and checked final carry. Since \(Q_{\rm CRT}<2^{1333}\),
doubling it still fits the storage. Distinct primes are evaluated
independently. The lift partitions output slots into disjoint ranges.
For a representative \(X\) above \(Q_{\rm CRT}/2\), subtract the
full product using two's-complement subtraction with checked borrow.

Let \(M\) be the total unweighted absolute mass of the extended input
arrays, with real and imaginary parts counted separately. Each of the
four quadratic rows has sum of absolute numerical multipliers at most
24 when expanded as displayed. Thus each individual real or imaginary
coefficient has absolute value at most \(24M^2\). The driver requires
\(64M^2<Q_{\rm CRT}\). Consequently the centered lift is the unique
integer result. The final scan checks the product size, spatial parity
and last odd frequency, adds the exact linear rows and sums the weighted
norm without rounding.

## Replay and independent tests

~~~sh
.venv/bin/python -B output/verification/reduced/rt_residual.py --workers 8
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_rt_residual.py tests/test_reduced_rt_geometry.py
RT_RESIDUAL_LIVE=8 .venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_rt_residual.py
~~~

The native build requires clang++ and a little-endian machine.
The driver creates a fresh temporary directory for the quadratic
product on every run, using about 2 GB of scratch space.

The default native test changes only the grid and input dimensions.
It compares every coefficient on dense signed synthetic data at all
43 primes after reconstruction with an independent exact integer
polynomial convolution. Real and imaginary parts occupy separate
coefficient blocks and the input uses both Laurent indices explicitly.
The opt-in test repeats the full production calculation, requires
the resulting record to match, and independently compares every
stored time row after radial evaluation at Laurent variable \(z=2\).
This uses integer substitution with powers of two to clear negative
indices. It tests the finite polynomial only, so it needs no analytic
extension to \(\xi=(z+1/z)/2=5/4\). This last test checks one radial
functional per time row. The all-entry justification rests on the
arithmetic and support arguments above.
