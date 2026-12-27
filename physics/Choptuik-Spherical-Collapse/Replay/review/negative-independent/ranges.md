# Seven proposal fields on closed cells

[Generator](ranges.cpp) · [Rational controls](test_ranges.py) · [Section gains](section.md)

The only inputs are raw polynomial coefficients. The calculation encloses the seven trial fields, in order $L,M,W,K,N,G,D$, before any allowance for their defects. Its independent phase calculation uses a Bernstein basis on each requested tile. It preserves the signs of contributions until **after** combining the phase nodes for that tile. In particular, taking a hull of the nine raw field values would be insufficient.

## Reproduction

Run from the repository root. The raw-root argument contains the three directories named below. The final argument gives the worker count. Requires a little-endian system, Clang or equivalent with signed 128-bit arithmetic and zlib.

~~~sh
s=review/negative-independent
t=tmp/negative-independent
mkdir -p "$t"
c++ -std=c++20 -O3 -ffp-contract=off "$s/ranges.cpp" -lz -o "$t/ranges_gen"
"$t/ranges_gen" tmp "$t/ranges" all 12
.venv/bin/python -B -S "$s/test_ranges.py" tmp "$t/ranges"
~~~

The 130 files contain 68,829,184 space-time cells, counting the separately written central field. Each file has consecutive little-endian binary64 values indexed by slab, time subcell, radial cell, field and lower/upper endpoint in that order. There is no header. The default meshes and raw paths are

| Output | Slabs | Time × radius | Input |
|---|---:|---:|---|
| `pred`, `central` | 129 | 16 × 1024 | `stage4-shape/lin/i/kkk.gz`, $-2\le i\le2$ |
| `cut`, `base` | 129 | 16 × 1024 | `stage4-late/(-453000000h)/0/kkkk.gz`, $0\le h\le8$, base uses $h=0$ |
| `p0` through `p13` | 120 | 2 × 512 | Same nine labels, directory 1 |
| `gIbJ` | 320, 275, 230 | 4 × 512 | `stage4-negative/I/h/kkkk.gz`, $0\le h\le8$ |

One can replace `all` by `pred`, `base`, `cut`, `prefix` or `suffix` and optionally append the time count and radial count (zero for the default). A final group index is accepted only with `suffix`. The standalone tests expect all default files. The generator writes each set of outputs under temporary names until all its slab workers return successfully. A failed run must be discarded.

## Exact polynomial argument

For normalized phase $x$ the nodes are $h/8$. Write $x=(p+v)/d$, $0\le v\le1$. With $u=v/(1-v)$ the Bernstein coefficients of each cardinal polynomial are

$$
 B_{ih}=\frac{[u^i]\prod_{j\ne h}\{8p-jd+(8p+8-jd)u\}}
 {\binom8i\prod_{j\ne h}d(h-j)} .
$$

This follows by multiplying the polynomial by $(1+u)^8$. Values at either endpoint follow by continuity. The cut uses $(p,d)=(0,1)$ and each suffix bin uses $(J,8)$. The prefix intervals divide the group endpoints by 24, enlarging the first interval from $[15,20]/64$ to $[12,24]/64$ before division. Here $d\le384$. The numerator mass is at most $(16d)^8$ and the denominator at most $70\cdot8!\,d^8$. Every integer operation in this transform fits signed 128 bits.

Write $a_{hkj}$ for raw scaled coefficients of $z^kT_j(\xi)$ on $-1\le z,\xi\le1$, and $b_{ikj}=\sum_h B_{ih}a_{hkj}$. At each grid vertex we evaluate each node polynomial first and then apply the matrix. For curvature we instead transform the coefficients. On a cell of widths $2/s,2/n$ the error of bilinear interpolation for Bernstein row $i$ is bounded by

$$
 C_i=\sum_{kj}|b_{ikj}|
 \left[\frac{k(k-1)}{2s^2}+\frac{j^2(j^2-1)}{6n^2}\right].
$$

Indeed each chord operator has sup norm one and costs at most width squared times the second derivative norm divided by eight. The Chebyshev second derivative has nonnegative Chebyshev coefficients by the sine quotient formula for $T'_j$, so its maximum magnitude is its value at one, $j^2(j^2-1)/3$ by the differentiated Chebyshev equation. Thus we enlarge the four vertex values by their own row charge and take their hull over rows, using positivity and unit sum of the Bernstein basis.

For `central` and `base` take just one node with unit multiplier. To obtain `pred`, interpolate each coefficient at $X=-2,-1,0,1,2$ in powers of $X=2^{27}t$. The integer stencil in the generator multiplied by the Vandermonde matrix gives $24I$. For each field, add the absolute masses of powers 1 through 4 weighted by $(2^{27}\cdot3.63\cdot10^{-6})^j$ to the central radius. This uses the full amplitude interval, including amplitudes far outside the interpolation nodes.

## Arithmetic proof

Assume IEEE binary64, round to nearest, gradual underflow, ordinary operation order, disabled contraction and integer-to-floating conversion to an adjacent representable value or the exact value. The generator rejects unsafe fast math, checks the rounding mode on every worker and rejects invalid, overflow, division by zero and underflow flags. The elementary finite inputs are far from the exponent limits. The only real arithmetic operations needed are addition, subtraction, multiplication and division. Use the conservative $u=2^{-52}$ and $\gamma_m=mu/(1-mu)$ for $m$ rounding factors. This estimate follows by expanding the product of factors $1+\delta$, $|\delta|\le u$. Signed sums use the sum of absolute contributions.

* The ordinary lattice divides signed integers with at most 37 digits by $2^{104}$. The shape lattice divides at most 60 digits by $2^{164}$. For the latter, split in base $10^{30}$ and apply the integer stencil to the two limbs separately. Either limb is bounded by $120\cdot10^{30}$ before carrying. Normalize the signs to agree before any real conversion. This step is important because amplifying prior conversion errors by the extrapolating stencil would give a different error budget. There are at most four conversion and arithmetic roundings on any path to a scaled input. The power-of-two scaling is exact.
* At a dyadic vertex $\xi=(2i-n)/n$, form the forward Chebyshev recurrence on an integer lattice of spacing $2^{-60}$, truncating division toward zero. The initial two values are exact. Each local residual costs at most one lattice unit. The response to a residual propagated by $l$ steps is $U_l(\xi)$ with magnitude at most $l+1$ by the sine formula. Consequently at degree $j\le272$ the total error is at most $j(j-1)2^{-61}$, less than $2^{-44}$ even with final conversion. The recurrence integers and products are within 128 bits since $n\le4096$. Time vertices are exactly dyadic.
* Put $M_i=\sum_{hkj}|B_{ih}a_{hkj}|$. Its computed value $\widehat M_i$ has relative error at most $\gamma_{6600}$, since the largest coefficient grid has $24\cdot273$ entries. For a signed $b_{ikj}$ each contribution experiences at most 17 roundings, including three for $B_{ih}$, four for the input, one product and nine additions. The curvature weights are at most 1200 by a runtime check, their integer inputs exactly representable. Ordinary nonnegative accumulation, including the weight evaluation, therefore gives
$$
 C_i\le (1+2^{-38})\widehat C_i+1200\gamma_{17} M_i .
$$
* The vertex loop uses at most 48 Horner operations, a basis product, at most 273 radial additions and the phase transform. Counting the input and coefficient conversions gives fewer than 350 roundings on any path. Its absolute error is bounded by $[\gamma_{350}+(1+\gamma_{350})2^{-44}] M_i$.
* The generator charges $(1+2^{-37})\widehat C_i+2^{-37}\widehat M_i$. To see the slack, $1200\gamma_{17}+\gamma_{350}+(1+\gamma_{350})2^{-44}<4.7\cdot10^{-12}$ whereas $2^{-37}(1-\gamma_{6600})>7.2\cdot10^{-12}$. The surplus on the two terms covers the final charge and endpoint roundings, even allowing $16u(\widehat C_i+M_i)$ there. The positive predecessor price is computed by Horner and a nonnegative sum, with fewer than 6600 roundings on a path including repeated uses of the amplitude. Its factors $1+2^{-37}$ and $1+2^{-40}$ cover this loss and the final endpoint addition. If the endpoint is dominated by its central contribution, the same $16u$ allowance covers the rounding on that contribution.

## Independent controls

The standard-library Python test inverts exact evaluation matrices over the rationals, including evaluation of Bernstein polynomials at extrapolated coordinates. It reconstructs the endpoint hull **including** the exact curvature and stencil prices by integer recurrence. It checks all seven fields in three cells per selected chart, including the axis and outer edge. The run passed all 252 selected boxes and the dimensions of all 130 files. The checks exercise the arithmetic proof but do not replace it. Independent runs with twelve and eight workers yielded identical output bytes.
