# Integer proof of the seven nodal residual prices

[Native calculation](audit_integer.cpp) · [Full run](audit_integer.md) ·
[Transfer from nodes to every phase](audit_transfer.md)

## Statement at one node

Use the seven input arrays \(l,m,w,k,n,g,d\) in powers of normalized
time \(t\) and shifted Chebyshev polynomials \(T_j(2y-1)\). Every
integer coefficient is in units of \(2^{-104}\). Put
\[
 F=k+yk_y,\qquad c=l(t,0),\qquad H=2yglkn^2,\qquad
 Vp=2h^{-1}p_t+\beta(y-1)p_y .
\]
The inverse base step is 250 or 500. The speed is a positive rational
\(\beta=a/b\). For every point of \([-1,1]\times[0,1]\) the seven
new numbers bound the following coefficient masses, in this order.

| Column | Exact quantity to enclose |
|---|---|
| \(K\) | \(\|F-l\|\) |
| \(W\) | \(\|lw-m\|\) |
| \(N\) | \(\frac12\|k(kyn_y+2Fn-w)\|\) |
| \(G\) | \(\|g(t,0)-1\|+\|g_y-H\|\) |
| \(D\) | \(\frac12\|k(kyd_y+2Fd-H)\|\) |
| \(L\) | \(\|Vl+\beta cld\|\) |
| \(M\) | \(\|Vm+\beta(m-cln(H-3ld))\|\) |

Here \(V\) already includes multiplication by the speed relative to
the physical transport derivative. Both the linear reaction in \(M\)
and its nonlinear source get that factor. In the first five rows the
averaging identities and the separate axis cost convert differential
bounds into [bounds on the primitives](audit_transfer.md#what-is-being-proved).
The metric defect at zero cannot be recovered by integrating its derivative.

## Exact lifts and derivatives

On \(|z|=1\), set \(2y-1=(z+z^{-1})/2\). Then
\(T_j=(z^j+z^{-j})/2\). The mass is the sum of absolute values
over all time powers and Laurent frequencies. It bounds the supremum,
agrees with the time and Chebyshev coefficient mass and is submultiplicative
by the convolution triangle inequality.

The working denominator is \(U=2^{152}\). A row stores its center
\(x_0\) and one copy of each pair \(x_{\pm j}=x_j\). The weight is
\(|x_0|+2\sum_{j>0}|x_j|\). The lift shifts by 48 bits at zero and 47
bits at positive indices. The axis uses the alternating signs at
\(z=-1\). A time derivative moves time row \(i\) to \(i-1\) and
multiplies by \(i\).

For radial differentiation, expand
\[
 \frac{d}{dy}T_j(2y-1)=2j U_{j-1}(2y-1),\qquad
 U_{j-1}=\sum_{i=0}^{j-1} z^{j-1-2i}.
\]
Thus each nonnegative index \(j-1,j-3,\ldots\) receives \(4j x_j\),
including zero when it occurs. The descending parity accumulators
implement precisely these two sums. Multiplication by
\(y=(2+z+z^{-1})/4\) adds half the original mode and quarters at
adjacent indices. Both copies of mode one reach zero. The code checks
divisibility by four and allows differentiation and multiplication by
\(y\) only on exact inputs. In particular no derivative acts on a
rounded product. All other linear combinations add error radii after
absolute scalar multiplication.

## Exact integer convolution with a bounded remainder

A stored object represents a midpoint polynomial \(A/U\) with an error
of mass at most \(e/U\). Let \(A_*,B_*\) denote the integer midpoint
masses of two factors and \(e,f\) their integer error radii. Before
rounding the new midpoint, charge the integer radius
\[
 \left\lceil\frac{(A_*+e)(B_*+f)-A_*B_*}{U}\right\rceil .
\]
Multiplication of the two error balls gives exactly the three cross terms
in this expression. This remains valid if either midpoint vanishes.

For each factor remove the largest common power of two up to \(U\)
from its midpoint coefficients. Call the two shifts \(s_A,s_B\) and
put \(s=s_A+s_B\). They are removed exactly. The following construction
is repeated for each output time exponent \(h\).

1. Take all nonzero row pairs \(i+j=h\). For a square, take the upper
   triangle with off-diagonal multiplicity two. Let \(p_i,q_j\) be the
   rows after shifting and \(D_{ij}\) the product of their weights
   times multiplicity. If \(2^s D_{ij}<U\), the entire pair contributes
   less than \(1/U\) to the polynomial norm. Omit it and pay one integer
   unit of error. The code tests this with the exact binary length.
2. For the remaining pairs set \(D=\sum D_{ij}\) and
   \(R=\max(r_i+r_j)\), where \(r_i,r_j\) are the radial degrees.
   If there are no remaining pairs, the midpoint row is zero. Otherwise
   choose
   \[
     w=1+\lfloor\operatorname{bitlength}(D)/32\rfloor,\qquad
     B=2^{32w}.
   \]
   Then \(D<B/2\). Each input digit fits as well, since the other
   nonzero integer row has weight at least one.
3. Encode a signed row of radius \(r\) as
   \(\sum_{k=-r}^r p_{|k|}B^{k+r}\), by subtracting the packed negative
   magnitudes from the packed positive magnitudes. Multiply the two
   integers, shift by \(B^{R-r_i-r_j}\), apply multiplicity, and sum.
   By distributivity the result is
   \(\sum_{k=-R}^{R} C_k B^{k+R}\), where \(C_k\) are the full signed
   coefficient sums. Each \(|C_k|\le D\). Cancellation before
   decoding causes no loss.
4. Add \(B/2\) at each of the \(2R+1\) digit positions. All digits
   now lie in \([0,B)\), so ordinary unsigned decoding recovers every
   signed \(C_k\) exactly after removal of the bias. The code verifies
   the total width and every reflected digit pair. GNU MP imports and
   exports least-significant 32-bit words first, consistently using
   native byte order within a word.
5. To return to denominator \(U\), multiply \(C_k\) by \(2^s/U\).
   If \(s\ge152\) this is exact. Otherwise divide by \(2^{152-s}\)
   toward zero, with error less than one unit for each of the
   \(2R+1\) frequencies. Add that full count to the error radius.
   Trim only zero outer entries. There is no prescribed output degree
   cutoff.

These operations give the claimed error invariant by induction on the
product tree. In particular \(H\) is formed as
\(((2yg)l)((kn)n)\). The last nonlinear term uses
\(((cl)n)(H-3(ld))\). This order differs from the two earlier producers.
The final scalar bounds are the integer midpoint weight plus the
error radius, with the factors of \(1/2\) and \(1/b\) applied exactly.
The emitted denominator is \(2Ub\) for all seven entries.

## Arithmetic limits

The reader accepts exactly seven nonempty arrays, at most 17 time
rows and 193 radial coefficients per row. It parses signed decimal
integers with at most 64 digits and rejects extra data. Clocks require
\(0<a,b\le2^{32}\), so \(2h^{-1}b<2^{42}\) on the permitted steps.
The build requires at least 64-bit signed `long` and 32-bit words.
All polynomial coefficients and error radii use arbitrary-precision
integers.

Here is a conservative check of the remaining native indices. Each
unscaled input mass is at most \(17\cdot193\cdot10^{64}2^{-104}<2^{121}\).
The radial derivative has norm at most \(2\cdot192^2<2^{17}\) on these
inputs. Up to eight field factors, one radial shift, and time degree at
most 128 suffice. The radial radius never exceeds \(8\cdot192+1=1537\).
Truncation toward zero and omission of time pairs cannot enlarge the
sum of the absolute convolution bounds. Thus \(H\) has unscaled
midpoint mass at most \(2(2^{121})^5\), \(cln\) at most \((2^{121})^3\)
and \(H-3ld\) at most \(5(2^{121})^5\). The remaining products have
at most six factors, with at most one differentiated factor and small
integer multipliers. Even the larger bound
\(2^{1400}\) covers every predivision weight sum including \(U^2\).
Consequently \(w\le44\), and all offsets, widths and bit shifts
in the array code fit 32 bits. The program aborts on any failed
shape, sign, exactness or packing check.

The trusted arithmetic here is the compiler, the C++ and Python
runtimes and GNU MP integer arithmetic. The [separate Python
calculation](audit_integer_challenge.py) uses a different product
tree, radix construction and rounding rule on selected physical
packets. Its purpose is to challenge these assumptions. The full
certificate comes from the exhaustive integer calculation.
