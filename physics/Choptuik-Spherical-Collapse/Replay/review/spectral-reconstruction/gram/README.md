# Independent evolution and Gram enclosures

[Program](build.py) · [Tests](test_gram.py) · [Panel ledger](panels.jsonl) · [Receipt](certificate.json)

This verification begins with the [fresh polynomial source](../time/README.md)
and the raw [RT data](../../../output/verification/inputs/rt/RefAplusB.dat.xz).
The scalar speed is enclosed by the first dyadic in that file enlarged by
\(2^{-277}\). The code checks the decompressed digest. It uses no previous
evolution, spectrum, finite matrix, interval report or solver. The
normalization and targets are the mathematical ones in the
[finite evolution specification](../../spectral-independent/evolution.md).

For every one of 256 blocks this computation encloses the exact transition
and **all entries** of the three observation and two control Grams of the
finite comparison. It also bounds all six squared causal Hilbert–Schmidt
costs from above. There are \(256\cdot 6\cdot81^2=10{,}077{,}696\)
matrix entries and \(1{,}536\) causal bounds. A positive semidefinite
matrix in each Gram enclosure exists by construction. Arbitrary choices
of entries from an enclosure need not give a positive semidefinite matrix.

The complete run passed all 2,048 endpoint overlap checks. The maximum
forward and reversed uniform solution errors were bounded respectively by
\(2355045\cdot 2^{-192}<3.752\cdot10^{-52}\) at panel 1274 and
\(2767644\cdot 2^{-192}<4.410\cdot10^{-52}\) at panel 1235.
The Bernstein bound \(\beta<45.796\) holds on every panel, with largest
computed bound at panel 1475. Indices start at zero. These errors apply to
the endpoint polynomials before block composition and binary export.

## Endpoint equations

Let \(h=\pi/1024\), \(u\in[0,1]\) and \(t=t_0+hu\) on one panel.
Write \(B(u)=\sum_{k=0}^5 B_k u^k\) for the new dyadic panel polynomial.
Finite binary64 inputs of magnitude at most 128 are scaled by \(2^{42}\).
This power-of-two shift is exact and stays in range. The integer round trip
is checked before using the exact dyadics in Arb.

In the anchored orthonormal basis, \(e_0=0\) and \(e_i=\sqrt{2i-1}\)
for \(1\le i\le80\) give the endpoint derivative functional.
The dilation generator \(-\nu x\partial_x\) is triangular by polynomial
degree with diagonal \(-\nu i\). Integration by parts on the derivative
coordinate yields
\[
 D+D^*=-\nu(\operatorname{diag}(0,1,\ldots,1)+ee^*).
\]
Thus \(D_{ij}=-\nu e_i e_j\) for \(i<j\).
Set \(H=h(D+B)\), and denote by \(V(t,s)\) its evolution in physical
time, so \(\partial_tV=(D+B((t-t_0)/h))V\). For the two initial values
\[
 U(u)=V(t_0+hu,t_0),\qquad
 W(u)=V(t_0+h,t_0+h(1-u))^*
\]
the equations are \(U'=HU,\ W'=H(1-u)^*W\), both with initial
value \(I\). Differentiating in the earlier time gives a minus sign,
cancelled by decreasing that time with \(u\). Thus the second generator
at power \(j\) is \((-1)^j\sum_{k=j}^5\binom{k}{j}H_k^*\).
The two final matrices satisfy \(U(1)=W(1)^*\). The verifier checks
entrywise overlap of these enclosures and uses \(U(1)\) for the block
transition.

## Direct polynomial defects

Define
\[
 \beta=\max_{0\le j\le 5}\left\|
 \sum_{k\le j}\frac{\binom jk}{\binom5k} B_k\right\|_F.
\]
The matrices inside are the Bernstein coefficients, by expanding each
power against \((u+1-u)^{5-k}\). Convexity gives \(\|B(u)\|\le\beta\).
The dissipativity identity above bounds both propagator norms over elapsed
fraction \(s\) by \(e^{h\beta s}\), also for the reversed adjoint.
Write \(g=e^{h\beta}\).

For either generator \(G\) solve from its own endpoint. The polynomial
\(A=\sum_{j=0}^{32}A_j u^j\) is defined by \(A_0=I\),
\((j+1)A_{j+1}=(GA)_j\) for \(0\le j<32\).
Arb encloses these exact coefficients. All omitted terms in the polynomial
ODE defect are evaluated directly. Variation of constants gives
\[
 \|Y-A\|_\infty\le d =
 g\sum_{j=32}^{37}\frac{\|(GA)_j\|_F}{j+1}.
\]
Here \(Y\) is the corresponding exact solution. This finite residual
identity includes the last coefficient of the degree-five generator.
An entrywise error interval \([-d,d]\) is added at the endpoint.

## Integrals and matrix order

Let \(P_i\) be the coordinate projections on degrees \(0\!:\!48\),
\(49\!:\!64\) and \(65\!:\!80\), and \(R\) either \(I\) or \(ee^*\).
In physical-time units
\[
 O_i=h\int_0^1 U^*P_iU,\qquad
 C_R=h\int_0^1 W^*RW.
\]
Direct monomial integration works for both. For \(K=P_i\) or \(R\)
form the triangle
\[
 L=\sum_{j=0}^{32} A_j^*K\left(
 \sum_{k<j}\frac{A_k}{j+k+1}+\frac{A_j}{2(2j+1)}\right).
\]
The full polynomial integral equals \(h(L+L^*)\).
The integrand error is bounded in operator norm by
\(\|K\|d(2g+d)\) by adding and subtracting \(Y^*KA\).
Add a symmetric interval of radius \(h\|K\|d(2g+d)\) to every entry,
with \(\|ee^*\|=6400\). This gives a two-sided enclosure of each actual
Gram. It contains that matrix as a common simultaneous choice for all
applications of that Gram, including mixed signed expressions.

## Causal bounds and concatenation

In local physical times \(0\le s\le t\le h\), let \(r=2\beta h>0\).
The exact integrated squared comparison is
\[
 T=\int_0^h\int_0^t e^{2\beta(t-s)}\,ds\,dt
   =h^2\frac{e^r-1-r}{r^2}.
\]
For rank \(m\) projection \(P_i\), the corresponding bulk causal square
is at most \(mT\). For input \(e\) one bound is \(6400T\).
Another follows by fixing \(t\) and differentiating
\(V(t,s)V(t,s)^*\) in \(s\). Its derivative dominates
\(\nu Vee^*V^*-2\beta VV^*\) in semidefinite order by the dilation
identity. Integrate over \(0\le s\le t\), compress with \(P_i\), take
the trace and integrate in \(t\). The resulting upper bound for the
trace-input square is
\[
 \frac{mh-\operatorname{tr}O_i+2\beta mT}{\nu}.
\]
Both upper endpoints are computed and the smaller is retained.

For earlier and later intervals with transition matrices \(F,G\),
respectively, the concatenated transition is \(GF\).
The observation Gram is \(O_{\rm early}+F^*O_{\rm late}F\), and the
control Gram is \(C_{\rm late}+GC_{\rm early}G^*\), by splitting
the integrals. For the causal cost, the two local triangles leave an
earlier-input, later-output rectangle. Factor at the common endpoint,
then integrate the squared Hilbert–Schmidt norm on the rectangle.
The result is exactly \(\operatorname{tr}(O_{\rm late}C_{\rm early})\)
for the selected pair. All these formulas use the enclosed true Grams.
Three binary concatenations combine eight panels. A nonnegative damping
rate \(\lambda\) scales each unweighted block transition by
\(e^{-8\lambda h}\) and reduces every integrated quadratic form and
squared causal cost, since the kernel factors have modulus at most one.
Thus the same unweighted upper Grams apply to both weights.

## Replay

Run from the repository root with a fresh output directory.

~~~sh
p=.venv/bin/python
d=review/spectral-reconstruction/gram
w=tmp/spectral-reconstruction/gram
"$p" -B "$d/test_gram.py" -v
"$p" -B "$d/build.py" --temporal tmp/spectral-reconstruction/panels/temporal.npy \
    --out "$w/repeat" --jobs 28
cmp "$d/certificate.json" "$w/repeat/certificate.json"
cmp "$d/panels.jsonl" "$w/repeat/panels.jsonl"
~~~

The 188-bit Arb run uses the Python runtime, python-flint, FLINT/Arb,
NumPy binary64 and signed integer decoding. Each ledger row gives the
panel number and three upper ceilings in units \(2^{-192}\), in order
the forward and reversed residual error bounds \(d\) and the bound
\(\beta\). The same scale applies to every endpoint of the binary output.
For each block, write \(F,O_1,O_2,O_3,C_I,C_{ee^*}\) in row-major
order. Then write six causal intervals \([0,H]\) with observation band
outermost and control \(I,e\) innermost. Each value is two signed
26-byte little-endian integers rounded down at the lower and up at the
upper endpoint. The large binary is regenerated locally and pinned by
SHA-256. Seven tests cover exact nilpotent dynamics and Grams in both
orientations, truncation against exponentials, noncommuting concatenation,
the dilation identity, triangle bounds, malformed data and signed export.
The calculation assumes the Stage 1 speed enclosure and the separate
continuous comparison for the polynomial. It does not prove the spectral
count or the nonlinear theorem.
