# All finite inverse columns

[Construction](construct.py) · [Integer transport](lines.cpp) ·
[Witness search](proposal.py) · [Column products](certify.cpp) ·
[Row products](rows.cpp) · [Certificate](certificate.json) ·
[Published limits](comparison.json)

## Statement

Let \(U\) denote one of the two transport-preconditioned linearizations
in the [equations](../../../paper/four_stage_review/echo.tex). The following
are bounds for **all** low range basis vectors \(e_i\), with no restriction
on the output of \(UV\). The candidate \(V\) maps low inputs to the
low domain and acts as the identity elsewhere. Its action on the infinite
complement is analyzed [separately](../exterior/README.md).

| System | Cut \(m<M,\ n<N\) | \(H\) | Low columns | Output rows | Maximum \(H\)-normalized defect, rounded up |
|---|---|---|---:|---:|---:|
| Primary | 58, 174 | 20, 60, 6, 25 | 34,887 | 93,297 | 0.457785851734 |
| Sharp | 26, 78 | 1, 1 | 2,925 | 17,355 | 0.513364392149 |

The maximum occurs at zero-based column 14873 in the primary system and
2924 in the constraint system. The signed integer products contributing
to the two checks numbered 2,912,490,262,002 and 35,018,811,384 per order.
Both multiplication orders gave identical integer numerators for every
column.

## 1. Domain, support and forcing

Write \(t=65/64\), \(R=5/4\), \(\mu=90359175/2^{29}\),
\(c_j=2-\delta_{j0}\). Real coordinates absorb the factors
\(w_{m,n}=c_mc_nt^mR^n\). The scalar carries weight one. The
component weights \(H\) apply on the range. Field one uses odd radial
degrees. The other fields use all radial degrees. Time indices are even
except in field four, where they are odd. At zero time frequency only
the real coordinate occurs. Keep the range coordinate \((4,1,0,\mathrm{real})\)
and replace that slot **in the primary domain** by the scalar.
No replacement occurs for the sharp system.

The domain and low range have the same dimension. The coarse field
has degrees at most 40 and 100. Linearized products add degrees.
Division by \(x\), transport inversion and differentiation in the
parameter cannot increase these envelopes. Thus the entire output lies
in \(f<M+40,\ j<N+100\). Order the low part first, then the remaining
rectangle, each in field, time, radial, real-before-imaginary order.
The two native programs derive the component weights separately. The
rational verifier independently generates all row and column indices.

The sole numerical input for the inverse is
[RefA.dat](../../../output/verification/inputs/rt/RefA.dat). Its SHA-256,
header, dimensions, gauge and symmetries are checked. In the notation
\(a,b,c,d,e,f,g\) for the first field and the even/odd radial sectors
of the other three, the selected quadratic term is

\[
 Q=\left((b-d)a-2be+2fg,\ a^2/4-ac+2b^2-c^2,\
 f^2-g^2-b^2-a^2/4+ac,\ 2(bf-cg)\right).
\]

For each primary input sector the generator differentiates both slots
of every monomial of \(4Q\). For the sharp input \(z,h_e,h_o\), use
four times the two linear forms
\[
 (b-d)z-(a/2+e)h_e+(b+d)h_o,\qquad
 (a/2-c)z+(2b-c-a/2)(h_e+h_o).
\]
These integer multipliers on raw field coefficients give units
\(2^{-72}\). The linear division numerators are respectively
\((0,a+2c,-a,2g)\) and \((0,z)\). In even Laurent notation
\(x^{-1}=2T_1(I+T_2)^{-1}\) on odd numerators, where \(T_j\)
takes a coefficient \(j\) places higher. For multiplier \(\gamma\),
add \(2\mu\gamma(-1)^k\) at displacement \((0,-1-2k)\).
Keep every possible shift for the low input. Denote the resulting complex
kernel in ordinary units by \(C_{u,v}\). Conjugate negative times and
reflect negative radial degrees for the background product only.

Put \(S=2^{48}\) and round each component of
\(S t^u R^v C_{u,v}\) to the nearest integer **before** folding.
For a signed input image \((\epsilon m,\delta n)\), take
\(u=f-\epsilon m,\ v=j-\delta n\). Include a negative partner only
at a positive index. The desired normalization before multiplicities is

\[
 S\,t^{f-m}R^{j-n} C_{u,v}
 = S\,t^u R^v C_{u,v}
 t^{-2m\,\mathbf 1_{\epsilon=-1}} R^{-2n\,\mathbf 1_{\delta=-1}} .
\]

A reflected division term cannot occur, since a reflected time or
radius makes the corresponding displacement strictly positive.
Approximate the attenuation factor by a nearest multiple of \(2^{-61}\).
Multiply the rounded stencil by that factor and round to the nearest
integer. An imaginary basis input multiplies by \(i\epsilon\), using
exact sign changes and permutation. On the time axis project the
sum onto the real line. Conjugation makes this exact for the true
forcing and projection does not increase the error. Separate rounded
images need not cancel exactly before projection.

Let \(w_j\) be the computed Gaussian integer and \(W_j\) the exact
scaled forcing. Each stored stencil component is checked below \(2^{49}\)
in magnitude. In one component, a reflected image costs at most
\[
 \tfrac12+2^{49}2^{-62}+\tfrac12=1+2^{-13}.
\]
There are at most four images. Hence in Euclidean modulus
\(|w_j-W_j|\le4\sqrt2(1+2^{-13})<6\).

For the scalar, form \((\dot J+G)\omega_A\) directly. On a fixed
row \(r\) and time \(f\), sum \((j+1)\omega_{r,f,j}\) and the suffix
\(2\sum_{k>j}k\omega_{r,f,k}\) over the row's eligible degrees.
For the division numerator \(b\) compute \(g_j=2b_{j+1}-g_{j+2}\)
on even indices, starting above the support with zero. Everything is
integer until the single nearest rounding in units \(S t^f R^j\).
The same error allowance applies. There is no identity component of
this scalar column.

## 2. Integer transport and enclosure

For row one let \(h=2\) and use odd \(j\). Otherwise \(h=1\).
Write \(\sigma=(4/5)^h\), \(D_j=\mu(j+1)+if/2\) and
\(E_j=\mu(j+h-1)-if/2\). Subtraction of the next undifferenced
equation cancels the upper suffix. The exact normalized line satisfies

\[
 D_j u_j = W_j-\sigma(W_{j+h}+E_j u_{j+h}).
\]

Zero continuation above the support supplies the top value. In
[lines.cpp](lines.cpp) let \(B=2^{29}\), \(d=5^h,\ e=4^h\).
With computed successor \(v_{j+h}\), round the two components of
\[
 \big[B(d w_j-e w_{j+h})-e(BE_j)v_{j+h}\big]/d
\]
to the nearest integers. Divide that Gaussian integer by \(BD_j\)
by conjugate multiplication and round each component to obtain \(v_j\).
All divisions use integer numerators and positive integer denominators.

The first rounding costs less than \(1/B\) in RHS modulus. Input
errors together cost at most \(6(1+\sigma)\). The last rounding
costs less than one in solution units. Since \(|E_j|\le|D_j|\),
with \(\beta_j=\max(\mu(j+1),f/2)\) we have
\[
 |v_j-u_j|\le 1+13/\beta_j+\sigma |v_{j+h}-u_{j+h}|.
\]
Sum over the line. Conversion to componentwise absolute sums and
downward propagation cost at most
\(\sqrt2/(1-\sigma)<8\). An integer upper bound per source index
before this factor is \(2+\lfloor13/\beta_j\rfloor\).

Use \(D=4S=2^{50}\) as the final integer denominator. For a field
input multiply \(v_j\) by \(4c_fc_j/(c_mc_n)\), always an integer.
For the scalar use \(4c_fc_j\). Add \(D\) at the input coordinate
of every field column. The radius sum uses \(c_j\le2\), the factor
8 above and the row weight. This gives a matrix \(A\) and charges
\(\eta_l\) with
\[
 \sum_k H_k\left|U_{kl}-A_{kl}/D\right|\le\eta_l/D .
\]
The [second calculation](../oracle/README.md) uses undifferenced
back substitution and exact rational coordinates, with ordinary
Chebyshev multiplication and division. It independently establishes
this same inequality for every column. Its largest ratio of actual
enclosed discrepancy to the allowed budget was below 5.39% in the
primary system and 3.78% in the sharp system.

## 3. A finite proposal and two full rectangular product proofs

[proposal.py](proposal.py) uses LAPACK to factor and invert the low
square. It rounds each candidate to \(V_{li}=q_{li}/2^{p_i}\).
The proof uses only the resulting integers. A poor factorization,
rounding choice or even a completely different search is harmless if
the integer tests pass.

Write \(G=2^{20}\) and \(B_{kl}=\lfloor A_{kl}/G+1/2\rfloor\).
Pay \(b_l=\sum_k H_k |A_{kl}-GB_{kl}|\) for **every** removed bit
and every entry rounded to zero. Let
\(Y_{ki}=\sum_l B_{kl}q_{li}\), with \(k\) over the entire rectangular
output, and let \(E\) be the coordinate inclusion. The defect satisfies

\[
 \frac{\|H(E-UV)e_i\|_1}{H_i}
 \le
 \frac{\sum_k H_k |G Y_{ki}-D2^{p_i}E_{ki}|
       +\sum_l b_l|q_{li}|+\sum_l\eta_l|q_{li}|}
      {H_iD2^{p_i}} .
\]
This is the triangle inequality with the two errors charged separately.
Both product programs also compute \(\sum_l|q_{li}|/2^{p_i}\).

* [certify.cpp](certify.cpp) traverses columns of \(V\). It stores
  each compressed column of \(A\) as ordinary signed 32-bit entries
  plus a separate list for larger entries. It computes each dot modulo
  \(2^{64}\) and proves that the signed lift is unique before using it.
* [rows.cpp](rows.cpp) builds the opposite sparse layouts for both
  matrices, accumulates one full output row at a time, and traverses
  the middle index in reverse order. It uses signed 64-bit arithmetic.
  It rounds via truncation and a signed remainder, and independently
  counts rows by field. It reads neither the column ledger nor any
  intermediate product from the first calculation.

The driver compares all three integer charges, mass, exponent, index
and denominator with the row output, without a rounding tolerance.
The [primary](primary.csv.xz) and [sharp](sharp.csv.xz) files contain
the complete CSV after XZ decompression. The column schema is

~~~text
i,field,m,n,part,p,mass,H,den,product,compression,matrix
~~~

Field numbering starts at one and column numbering at zero. Part zero
is real. The last three integers sum to the numerator of the bound.
The ordinary column norm is mass divided by \(2^p\). Every denominator
and index is rechecked in the [inverse argument](../join/README.md).

## 4. Arithmetic ranges

The code assumes little-endian C++20, signed 32- and 64-bit integers,
a signed 128-bit extension, arithmetic right shift and matching array
representations. Undefined-behavior trapping was enabled in the native
builds. The following bounds also apply to the arithmetic before the
individual size tests.

* In the line solve, \(BD_j\) and \(BE_j\) have real and imaginary
  parts below \(2^{35}\). Each component of \(w\) is below \(2^{51}\).
  The previous solution components are checked below \(2^{54}\).
  Thus a component just after division by \(d\) is at most
  \(2^{81}+(4/5)2^{90}+1<2^{90}\). Before this division the extra
  factor is at most 25. The conjugate product components are below
  \(2^{126}\), and adding half the squared denominator is safe.
  The final factor is at most 16. The radius summand per complex
  coefficient is at most \(60\cdot16\cdot8\cdot80\), with fewer
  than 94,000 terms. All file offset products use widened indices.
* Both product codes require \(|A_{kl}|<16D\). The compression
  loss is below \(2^{43}\) per column since there are fewer than
  \(2^{17}\) rows and each move costs at most \(2^{19}\) before
  a weight below \(2^6\). The compressed peak is at most \(2^{34}\).
  Before accepting the mass, absolute values widen signed input words
  and their sum is below \(2^{47}\). All preflight sums fit in
  signed 128 bits using \(\eta_l<D\).
* Both codes check \(0<\sum|q_{li}|<2^{31}\) and
  \(\sum_l |q_{li}|\max_k|B_{kl}|<2^{63}\). This bounds every
  signed partial product sum regardless of traversal. The largest
  observed value was 2,814,452,535,143,496,341. Multiplication by
  \(G\), identity subtraction and absolute value use 128 bits.
  With \(12\le p_i\le42\), all weighted residual sums are below
  \(2^{106}+2^{98}\). The other two charges are below \(2^{74}\)
  and \(2^{81}\). The integer proof uses no floating-point accuracy
  assumption on the inverse proposal.

## 5. Rechecking the published targets

The [comparison](compare.py) runs only after creation of the independent
ledgers. The six-word archived summaries have no inverse vectors. An
entrywise identity claim about those missing vectors would be unjustified.

For each column the fresh defect and the paired bound
\(\|Ve_i\|/(H_i(1-d_i))\) are strictly smaller than their published
counterparts. The raw candidate norms are often slightly larger.
To check simultaneous attainability of the **same three targets**, set
\(\alpha=1-2^{-20}\) on the low block only. Then
\[
 \|H(E-U\alpha V)e_i\|_1/H_i
 \le (1-\alpha)+\alpha d_i,\qquad
 \|\alpha Ve_i\|=\alpha\|Ve_i\|.
\]
The script compares these exact expressions, including the normalized
candidate norm, to all 37,812 respective archived limits and requires
strict slack. It records the smallest rational margins and their indices.
No scaling is needed or used in the new proof. The three internal
error terms and operation counts can differ between the two constructions.
