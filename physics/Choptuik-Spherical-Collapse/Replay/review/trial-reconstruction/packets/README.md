# Integer trial and face reconstruction

[Build script](build.py) · [Recorded input hashes and exact bounds](certificate.json) · [Tests](test_packets.py)

The inputs are the [prescribed mode](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
and 645 raw polynomial candidates. We use the mathematical definitions in
[the paper](../../../paper/four_stage_review/spectrum.tex) and the
[packet convention](../../trial-independent/defects.md).
The script uses only Python's standard library. It takes no earlier report,
function library, saved tangent, or previously computed trial as input.

From the repository root, with the raw candidates installed, run

~~~sh
p=review/trial-reconstruction/packets
out=$(mktemp -d)
.venv/bin/python -B -S "$p/build.py" --out "$out" --lin tmp/stage4-shape/lin
cmp "$p/certificate.json" "$out/certificate.json"
.venv/bin/python -B -S -m unittest discover -s "$p" -v
~~~

The build checks the mode file as bytes, then hashes each **decompressed**
packet in order of increasing slab \(i=0,\ldots,128\) and, within each slab,
increasing index \(q=-2,\ldots,2\). The input path relative to the supplied
directory uses the signed integer \(q\) as directory name and the three-digit
slab number with suffix .gz as filename. The aggregate pin is SHA-256 of the
645 concatenated binary SHA-256 digests. These pins were computed from the raw
files. The script checks the field count, dimensions, and integer types on
every slab. Only slabs 0 and 128 supply chart coefficients. The other slabs
are identified to allow checking that the separate evolution argument uses
these same candidates.

## Polynomial definitions

Every array in the generated data.json contains **numerators** with common
denominator \(B=3\cdot2^{164}\). The radius basis is
\(T_j(2y-1)\), with the entire constant coefficient at index zero.
No factor \(1/2\) is implicit. At the terminal slab \(y=\eta\), the ray
label. Each row of a packet gives radial coefficients for one power of
\(s=500\tau-2i-1\) with trailing zeros omitted. There are 24 rows.
For raw fields \(l,M,w,k,n,g,d\), only \(l,M\) enter the chart.

* **W** is \(W_1=2N_1+yN_1'\) with
  \(N_1=2^{-160}\sum_{k=0}^{192}a_k T_k(2y-1)\). Putting
  \(z=2y-1=\cos\theta\) gives, for \(k>0\),
  \[
   (1+z)T_k'(z)=k\left(1+2\sum_{j=1}^{k-1}T_j(z)+T_k(z)\right)
  \]
  by summing cosines. Continuity covers both endpoints. The suffix sums in
  the build implement this identity with \(B/2^{160}=48\). For an independent
  check, convert both series to powers of \(y\) by the Chebyshev recurrence.
  Each coefficient of \(y^i\) must satisfy
  \([y^i]W_1=(2+i)[y^i]N_1\).
* **start** gives the two bases \(L=l,M\) and two variations
  \(V=\delta L,U=\delta M\) on slab zero at \(s=-1\).
* **end** gives \(V,U\) on slab 128 as polynomials in **ordinary powers**
  of \(500\tau-257\), from degree 0 to 23. The largest stored radial degrees
  are 203 and 219 respectively. No choice of terminal clock occurs here.

For each raw numerator \(b_q\), the data at physical amplitudes
\(q2^{-27}\) have values \(2^{-164}b_q\). The base numerator at scale
\(B\) is \(3b_0\). The linear functional with weights
\((1,-8,0,8,-1)/12\) on the five indices gives moments \(0,1,0,0,0\)
on the monomials of degrees 0 through 4. Hence it differentiates the
quartic interpolant in the index at zero. Multiplying by
\(3\cdot 2^{27}\) converts it to the physical derivative at scale \(B\).

The second calculation first uses Horner's rule at \(-1\) for each raw
launch row series. For these values and, separately, for each terminal
coefficient, it forms the forward differences at \(-2\). The Newton
polynomial in the index \(u\), multiplied by 24, is
\[
 \sum_{k=0}^4 \frac{24}{k!}(\Delta^k b)_{-2}
        \prod_{r=0}^{k-1}(u+2-r).
\]
Nested evaluation at zero computes both value and derivative. The check
compares all 1,092 launch entries and 7,304 terminal entries, including
zero coefficients. The tangent is unscaled. The separate evolution proof
must bound its error against the differential equation.

## Launch bounds

For \(F=L-1,V,U-W_1\), write \(BF=\sum c_jT_j(2y-1)\). The derivative
numerator at index \(j\) is
\[
 d_j=(4-2\mathbf 1_{j=0})\sum_{k=j+1,j+3,\ldots} k c_k
\]
by \(T'_k(\cos\theta)=k\sin(k\theta)/\sin\theta\) and the scale of the
shifted variable. The build verifies every derivative again in monomials.
Since \(|T_j|\le 1\) on \([-1,1]\), dividing the recorded absolute sums
by \(B\) bounds the full launch interval. Rounded up, the results are

| Quantity | Value | Radial derivative |
|---|---:|---:|
| \(L-1\) | \(6.978\cdot10^{-40}\) | \(2.022\cdot10^{-37}\) |
| \(V\) | \(1.546\cdot10^{-34}\) | \(4.151\cdot10^{-31}\) |
| \(U-W_1\) | \(1.111\cdot10^{-28}\) | \(1.585\cdot10^{-25}\) |

The base discrepancy \(M-w\) requires the true RT field and its chart.
Nothing about candidate quality on interior slabs follows from file
identity or degree checks. The integer comparisons assume correct Python
integer, JSON, and gzip operations and use SHA-256 to identify inputs.
