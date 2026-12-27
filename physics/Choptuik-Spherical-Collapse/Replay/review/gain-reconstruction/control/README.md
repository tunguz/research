# Independent checks at four twists and for causal evolution

[Cyclic solves](cyclic.py) · [Row ledger](rows.json) · [Certificate](certificate.json) ·
[Comparison](compare.py) · [Result](comparison.json) · [Tests](test_cyclic.py)

This computation uses the [reconstructed block data](../../spectral-reconstruction/gram/README.md)
and [raw RT table](../../../output/verification/inputs/rt/RefAplusB.dat.xz).
It solves a new boundary equation at each output block for each of
four points \(u=z/0.9\). The row sums account for every input block.
Neither a polynomial determinant proposal nor the main gain calculation
enters these solves. The comparison reads the two new computations
only after their completion.

Each entry below is an upper bound rounded upwards at nine decimal
places. Columns are paired by observed degrees and input channel,
bulk \(I\) or endpoint derivative \(e\). The four twisted rows are
pointwise controls. The main contour argument is required for uniform
bounds on \(|z|=0.9\).

| \(u\) | 0–48, \(I\) | 0–48, \(e\) | 49–64, \(I\) | 49–64, \(e\) | 65–80, \(I\) | 65–80, \(e\) |
|---|---:|---:|---:|---:|---:|---:|
| \(1\) | 3891.287589339 | 20.615593160 | 12.585079947 | 18.975952297 | 7.521994921 | 22.140646122 |
| \(-1\) | 167.061383837 | 19.851630369 | 12.585079934 | 18.975863746 | 7.521994921 | 22.140646122 |
| \(i\) | 221.543150599 | 19.851377598 | 12.585079663 | 18.975908021 | 7.521994921 | 22.140646122 |
| \((3+4i)/5\) | 384.283833926 | 19.854820324 | 12.585079504 | 18.975934587 | 7.521994921 | 22.140646122 |
| Causal | 141.044060152 | 10.324957449 | 6.890781713 | 10.494712249 | 5.437742797 | 16.546225716 |

## Changes of cut and sums over every block pair

Write \(n=256\), \(L=2\pi\), \(h=L/n\). Use \(\lambda=9/200\)
for twisted evolution and \(143/200\) for causal evolution. The
unweighted 81-dimensional block transition is multiplied by
\(\exp(-\lambda h)\). Denote the result on interval \(i\) by \(F_i\),
with \(0\le i<n\). For an input channel fix the unweighted control
Gram \(C_i\) at that block's end. For one output band fix the
unweighted observation Gram \(O_i\) at the start. All these matrices
are enclosed by the reconstructed intervals. The true unweighted Grams
are simultaneous positive semidefinite choices in the boxes. A scalar
time factor of modulus at most one decreases their quadratic forms,
so the same unweighted Grams give upper bounds at both dampings.

Let \(T(b,a)=F_{b-1}\cdots F_a\) map between cuts \(a\le b\), with
\(T(a,a)=I\). For a fixed output cut \(i\) put
\[
 A=T(i,0),\qquad B=T(n,i),\qquad BA=T(n,0).
\]
If \(w_j\) is the endpoint injection from block \(j\), define
\[
 l=\sum_{j<i}T(i,j+1)w_j,\qquad
 r=\sum_{j\ge i}T(n,j+1)w_j.
\]
There is no direct within-block output in these two sums. The input
on block \(i\) enters \(r\), since the twisted boundary can return
it to cut \(i\). For
\[
 q=\exp(T_{\rm echo}-2\nu L+\lambda L),\qquad k=q/0.9,
\]
the boundary and propagation identities are
\[
 x_n=-u x_0/k,\qquad x_i=A x_0+l,\qquad x_n=B x_i+r .
\]
Eliminating \(x_0,x_n\) gives
\[
 x_i=K_i(u l-k A r),\qquad K_i=(u I+k AB)^{-1}.
\]
The verifier inverts this cyclic matrix afresh at all 256 output cuts,
giving 1,024 inversions. It requires successful ball inversion and
containment of the identity after multiplication. The determinant
computed separately at cut zero is \(p(u)=\det(uI+k T(n,0))\).
The other cuts have the same determinant by the identity
\(\det(I+XY)=\det(I+YX)\).

For any segment define
\[
 C(b,a)=\sum_{j=a}^{b-1} T(b,j+1)C_j T(b,j+1)^*.
\]
This is summed by splitting a segment at \(s\) and using
\(C(b,a)=C(b,s)+T(b,s)C(s,a)T(b,s)^*\).
For each cut the ordered whole segments to its left and right give
\(C_L=C(i,0)\) and \(C_R=C(n,i)\). This includes the empty segment
at cut zero. It avoids costly individual integrations at each pair.

The earlier and later inputs are orthogonal time subspaces. Their
cross products in the control times its adjoint vanish, and \(|u|=1\).
Consequently the enlarged covariance at cut \(i\) is
\[
 S_i=K_i(C_L+k^2AC_RA^*)K_i^* .
\]
This identity needs no approximation of an expanded signed mixed term.
For the causal case \(x_0=0\) and \(S_i=C_L\), using the causal damping.
If \(K_i=U+iV\) and \(M=C_L+k^2AC_RA^*\), the imaginary part of
\(K_iMK_i^*\) is skew-symmetric. Its trace after multiplication by the
real symmetric \(O_i\) vanishes, so the computation uses
\(UMU^t+VMV^t\). For each channel and band use
\[
 S=\sum_i\operatorname{tr}(O_i S_i).
\]
The trace is monotone in each of the original positive factors under
the displayed congruences. Thus this sum bounds the Hilbert–Schmidt
square of the output mediated through the block starts. It accounts
for all \(256^2\) block pairs, including the vanishing pairs in the
causal case. The remaining direct causal maps act on a direct sum
of within-block time spaces. If \(h_*\) is the maximum of their
certified squared bounds, then \(\sqrt S+\sqrt{h_*}\) bounds the total
gain by the triangle inequality.

## Raw scales and numerical controls

The scale \(\nu\) is the raw leading dyadic enlarged by \(2^{-277}\).
For the mean of field 2 on the positive radial endpoint, sum the
zero-Fourier row with radial factor one at zero and two elsewhere,
scale by \(2^{-650}\) and enlarge by \(2^{-277}\). If \(m\) denotes
the resulting mean, the clock identity and even Fourier parity give
\(T_{\rm echo}=2\pi(\nu-m)\). The parser verifies the decompressed
digest, dimensions, row length and real mean. Both computations
are conditional on Stage 1 and the optical conventions.

The code uses 176-bit python-flint ball arithmetic. Each block entry
arrives as two signed 26-byte integers in units \(2^{-192}\).
The parser checks ordering, symmetry overlap and the format of all
causal bounds. It records the binary digest. The row ledger stores
outward endpoints in units \(2^{-118}\), with index, six causal
contributions and four arrays of six twisted contributions per row.
Every sum in the certificate includes the conversion charge of all
256 rows. Each of the 30 resulting square intervals has width less
than \(1.17\cdot10^{-25}\).

The separate comparison uses only Python integers and rational
arithmetic. It checks the row sums and both endpoints of each of the
30 gain intervals by squaring with sign guards. It compares the six
causal squares to the main forward sums and verifies the same six
local maxima for both weights. For the contour comparison, generate
the real and imaginary parts of \(u^j\) exactly. Their real parts
are \(T_j(\Re u)\) for Chebyshev polynomials \(T_j\). Evaluate the
proposed power and Chebyshev coefficient intervals at each point
with signed rational weights. Require overlap with the direct values
of both components of the determinant, its squared modulus \(D\),
and the six products \(DS\). This gives \(4(2+1+6)=36\) scalar
overlap checks. This agreement checks the formulas at those points.
It supplies no interpolation statement about arcs between them.

## Reproduction

Use the repository root, the newly reconstructed blocks, and the main
reduction and polynomial files from the same data. Choose a new output
directory. Multiple workers require POSIX fork.

~~~sh
p=.venv/bin/python
d=review/gain-reconstruction/control
w=tmp/gain-reconstruction/control/replay
f=tmp/gain-reconstruction/fresh
"$p" -B "$d/cyclic.py" --blocks tmp/spectral-reconstruction/cold/gram/blocks.bin \
  --out "$w" --jobs 12
"$p" -B "$d/compare.py" --control "$w" --polys "$f/polys.json" \
  --reduction "$f/reduction.json" --out "$w/comparison.json"
"$p" -B "$d/test_cyclic.py" -v
for name in certificate.json rows.json comparison.json
do
    cmp "$w/$name" "$d/$name"
done
~~~

The eight tests include direct double sums on noncommuting synthetic
transitions for all four twists. Those tests explicitly subtract the
boundary correction on every pair before squaring and compare with the
cyclic row formula. Additional controls exercise malformed bytes,
a damaged square sum, exact evaluation at complex points, directed
export and rejection of disjoint intervals.
