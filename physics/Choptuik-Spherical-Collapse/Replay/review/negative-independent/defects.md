# Negative trial polynomials and the error budgets for transport

[Native products](node_costs.cpp) · [Schedule](make_nodes.py) · [Phase and jumps](defects.py) · [Exact controls](test_defects.py)

The calculation takes the raw integer proposals and the specified incoming
profiles. Its outputs are upper bounds for the continuous residual of the
trial fields and for their discontinuities at time faces. A separate interval
calculation controls the constrained solution. The proof uses the equations
of the transfer supplement and the mathematical residual definitions in
the review paper. No saved residuals, sweep reports, failed-strip indicators
or packet kernels are needed.

## Reproduction

From the checkout root, with Python 3.10 or newer, a C++20 compiler and
a 64-bit GMP build including the C++ interface, set `G` to the GMP prefix.
The default proposal tree is `tmp/`. Supply `--raw PATH` to both Python
commands if using another tree. For stock system include and library paths
the three GMP path options can be dropped. These scripts use the Python
standard library alone. No floating arithmetic enters the proof of the prices.

```sh
q=review/negative-independent
t=tmp/negative-independent
mkdir -p "$t"
clang++ -std=c++20 -O3 -isystem "$G/include" -L"$G/lib" -Wl,-rpath,"$G/lib" \
    "$q/node_costs.cpp" -lgmpxx -lgmp -o "$t/node_costs"
python3 -B -S "$q/test_defects.py" "$t/node_costs"
python3 -B -S "$q/make_nodes.py" "$t/node_costs" "$t/negative.ndjson" --jobs 16
python3 -B -S "$q/defects.py" "$t/defects.json" "$t/negative.ndjson" --jobs 16
```

The schedule in the driver fixes the nodal paths and speeds. Each worker
reads and decompresses a node once, sends that exact buffer to the
native process and labels the seven returned numerators with the digest
of the buffer. The phase step checks the schedule, rejects missing or
duplicate rows and recomputes the decompressed digest when loading the fields.

| Chart | Slabs | Nodes per slab | Step length | Raw binary exponent |
| --- | ---: | ---: | --- | ---: |
| Predecessor stencil | 129 | 5 | 1/250 | 164 |
| Negative cut | 129 | 9 | 1/250 | 104 |
| Shared negative prefix | 120 | 9 | 1/500 | 104 |
| Negative suffixes | 3 × 320 + 2 × 275 + 9 × 230 | 9 | 4/500 | 104 |

There are 3,958 distinct polynomial slabs, 35,106 raw fields of seven
components each and 245,742 individual nodal residual bounds.

## 1. Exact equations tested by the producer

Let $x=2y-1$ and $z$ be the time coordinate of a slab, both ranging
over $[-1,1]$. The proposals $L,M,W,K,N,G,D$ have coefficients in
$z^i T_j(x)$. Let $C=L(z,0)$ with the second argument in the $y$
coordinate. Write $F=(yK)_y$, $H=2yKLGN^2$, and
$B=2h\partial_z+\beta(y-1)\partial_y$ for a slab of length $\beta/h$.
All speeds in a negative chart are the same. The norm below is the
sum of absolute values of **all** polynomial coefficients.

$$
\begin{aligned}
 e_0&=\|F-L\|,\qquad e_1=\|LW-M\|,\\
 e_2&=\tfrac12\|K(2FN+yKN_y-W)\|,\\
 e_3&=\|G(z,0)-1\|+\|G_y-H\|,\\
 e_4&=\tfrac12\|K(2FD+yKD_y-H)\|,\\
 \beta e_5&=\|BL+\beta CLD\|,\\
 \beta e_6&=\|BM+\beta M-\beta CLN(H-3LD)\|.
\end{aligned}
$$

These are sufficient charges for the seven equations also at the center.
For $e_0$, integrate $(yK)_y-L$ from zero and divide by $y$.
For $e_2$ multiply the polynomial by $y$ before integrating. Its first
part is $(y^2K^2N)_y$, so division by $y^2$ after integration
gives $K^2N-A_1(KW)$. The operator norm on the polynomial is $1/2$,
since $\int_0^y u\,du=y^2/2$. For $e_4$ the same step for $D$ gives
$K^2D-2yA_2(K^2LGN^2)$. Here $A_j f=\int_0^1 u^j f(uy)\,du$.
The primitive of the $e_3$ derivative has length at most one.
The dynamic rows are expressed in units of the positive chart speed.
Their stored charges include the factor $\beta$, removed before the
phase error is added.

## 2. Integer products and their proof

For $x=\cos\varphi$, store the Fourier coefficients of nonnegative
frequencies in each row. At positive frequency $j$ a stored value represents
both signs, each equal to half the Chebyshev coefficient. The absolute
mass is the axis-frequency coefficient in absolute value plus twice
the mass at positive frequencies. Products convolve the symmetric rows
and convolution is submultiplicative in this norm, also after summing
over time powers. Scale every integer by $2^{-P}$ with
$P=211$ for stencil data, $154$ for the signed cut and $132$ on
the prefix and suffixes.

All derivatives apply to exact inputs. For each frequency $j>0$,
$\partial_y T_j=2j\,U_{j-1}$ contributes $4j$ times the stored
positive-frequency entry to each frequency $j-1,j-3,\ldots,1-j$.
The multiplier $y$ has three Fourier coefficients $(1,2,1)/4$.
Division by four is checked before using the shift. The value on
the axis is the alternating sum. The native code represents
a field by an array plus an integer absolute error in these units.
Addition sums error bounds, signs or scalar multipliers cost their
absolute value, and a product starts with error

$$
  \left\lceil 2^{-P}(a f+b e+e f)\right\rceil
$$

for integer masses $a,b$ and integer errors $e,f$. The extra error from
the following integer product is then added. No derivative propagates
through a rounded product.

Let $l(a)$ be the bit length of the nonnegative integer $a$.
A zero field is handled separately. The producer removes common powers
of two $s_1,s_2$ from the two operands. Write $s=s_1+s_2$ and
take the smallest positive limb count $k$ with
$64k\ge l(a)+l(b)-s+1$. For each row, shift the origin to its radius
and evaluate at $A=2^{64k}$, placing positive and negative digits in
separate cleared limb strings and subtracting. Each digit fits, by
the mass bound and the nonzero lower bound of one on each stripped
mass. Multiply two such signed integers and align their origins by
powers of $A$ as row products are added at a common time degree.
A row pair of nonzero masses $a_i,b_j$ for which
$l(a_i)+l(b_j)\le P$ is omitted with a charge of one, because its
entire mass in output units is below one.

For every retained sum, every exact signed coefficient has magnitude
at most $ab/2^s < A/2$, even if all contributions have the same sign.
After factoring out the sign of the packed integer, a base-$A$ digit
of its absolute value is the signed coefficient minus the incoming
borrow, reduced modulo $A$. Its high bit is one precisely when this
subtraction is negative. The smallest possible difference is $-A/2$
and the largest is $A/2-1$. Thus the incoming borrow for any position
equals the preceding digit's high bit, zero at position zero.
For a negative digit the absolute coefficient is the bit complement
plus one minus the incoming borrow. For a nonnegative digit the
coefficient is the digit plus the incoming borrow. The native routine
uses that rule to recover only the central and positive frequencies,
then restores the sign of the packed integer. The same argument covers
a zero immediately after a negative coefficient and a leading position
just beyond the stored limbs. Symmetry follows from the symmetric
inputs and retaining or omitting entire row pairs.

The final scale change is exact for $s\ge P$. Otherwise dropping
$P-s$ low bits of the recovered absolute value incurs less than one
unit per represented frequency. At radius $r$ a charge $2r+1$
covers both signs. All sums, products, ceilings and error bounds use
GMP integers. The first, second, fourth and two dynamic output
numerators are doubled to give all seven a common denominator
$2^{P+1}$. The implementation requires 64-bit limbs with no nails.
A capacity or exact-division failure stops the run.

## 3. From nodes to every phase

`defects.py` constructs cardinal matrices by polynomial multiplication
and tests them on a full basis of monomials. For the nine ordinary
nodes $\xi_i=(i-4)/4$, interpolate **each field** in $\xi$.
Sum absolute coefficients separately at each power. For the eighth
series $C$, evaluate $L$ on the axis before taking the absolute value.
After denominator clearing these are entirely integer operations.

For the seven integrated or dynamic equations, the parts of degree
greater than eight have unsigned power coefficients bounded by those
of the following polynomials in the eight mass series. Juxtaposition
here is convolution in the parameter.

$$
 0,\quad LW,\quad K^2N+KW/2,\quad KLN^2G,\quad
 K^2D+2K^2LGN^2/3,\quad CLD,\quad
 2CLN(KLN^2G)+3CLNLD .
$$

For the primitives this follows by $y\le1$ and
$\|A_i\|\le 1/(i+1)$. For the derivatives it uses that $\beta$
is constant, so all differentiated terms are of degree at most eight.
The maximum degree is 64. In particular the dynamic majorants in this
list are already in units of $e_5,e_6$.

For a residual $P$ with coefficient majorants $B_j$, its uniform bound is
at most

$$
 10.976\max_i\|P(\xi_i)\|+
 \sum_{j=9}^{64} B_j
 \sup_{-1\le\xi\le1}\left|\xi^j-\sum_i\ell_i(\xi)\xi_i^j\right|.
$$

To enclose the cardinal one-norm and each defect polynomial, divide
$[-1,1]$ into 128 and 64 equal cells respectively. On $[a,b]$ take
the degree-$n$ homogenization
$(1+u)^n p((a+bu)/(1+u))$. Divide coefficient $k$ by $\binom{n}{k}$
to obtain the Bernstein ordinates. The normalized basis is nonnegative
and sums to one, including the limiting endpoint. The joint one-norm
test takes the maximum over $k$ **after** summing absolute values of
cardinal ordinates at that $k$. The script proves a Lebesgue bound of
10.976 and bounds each defect by its own exact ordinate maximum,
all below .588.

At the first three cut slabs keep the full interpolation error and
the scalar forcing or jump of the zero node times 10.976 in the
ordinary column. The remaining interpolant vanishes at
$\theta=(1+\xi)/2=0$. Its quotient by $\theta$ is the degree-seven
interpolant of the eight nonzero values divided by $i/8$. The
same joint Bernstein test on all of $[-1,1]$ proves a Lebesgue
bound of 255 for this quotient. This yields the rate and jump in
the normalized column. The initial cut face has its own calculation.

## 4. Face matching and the launch

Across an ordinary face compute both traces at $z=\pm1$ before
subtracting coefficients. Within a chart the nodes agree exactly.
At the first suffix step in each group evaluate the full prefix
polynomial by exact cardinal interpolation at the nine new group
nodes. Their global positions are $(8a+(b-a)i)/(8\cdot64)$ for
consecutive endpoints $a,b$ in the integer table. The global prefix
coordinate is $x/12-1$. This matches the actual suffix phase,
including for the first group whose transport bound covers a larger
prefix interval. The initial prefix instead uses unit density and
the nine reflected wave templates from the cut. All these differences
have degree at most eight, so the Lebesgue bound alone suffices.

At the first cut use the incoming polynomial $P+tW_1+t^2 Q_2$
with $t=-.0003624\theta$. Convert each of the two supplied gradient
profiles $N$ into $2N+(1+x)\partial_xN$ in the radial Chebyshev
coordinate $x$. Subtract the exact reference at all nine launch
nodes to form $p(\theta,y)$ for each component. The identity
$p=p(0,y)+\theta q(\theta,y)$ determines the degree-seven quotient
by the same nonzero cardinal matrix applied to the divided differences.
For $p(0,y)$ and the constant centered phase power of $q$ use the
maximum of the two absolute endpoint values on each of 4096 radial
cells plus its chord error. Add the entire mass of every higher
power of $q$. For radial coefficients $c_j$ and $n=4096$ the
two available chord errors are

$$
  \sum_j |c_j|\frac{j^2(j^2-1)}{6n^2},\qquad
  \sum_j |c_j|\frac{j^2}{n^2(1-\max_{\rm cell}|x|^2)} .
$$

The second applies only in the interior. These follow from the
second-derivative chord bound with width $2/n$, the endpoint bound
$\|T_j''\|\le j^2(j^2-1)/3$, and
$(1-x^2)T_j''=xT_j'-j^2T_j$. The endpoint values are computed
by the exact three-term recurrence at dyadic arguments. Both density
prices are divided by the common positive floor given by one minus
the sum of their global maxima, by the mean value theorem for the
logarithm.

## 5. The precursor stencil

The five nodes are $t=i h_0$, $-2\le i\le2$, $h_0=2^{-27}$.
The same unsigned majorants now apply above degree four, terminating
at 32. Use the cardinal matrix in $X=t/h_0$ and divide the power
of order $i$ by $h_0^i$ before taking masses. For each residual,
bound order $i\le4$ by the absolute cardinal row applied to the
nodal bounds divided by $h_0^i$, plus

$$
 \sum_{j=5}^{32} |r_{ji}|h_0^{j-i} B_j .
$$

Here $r_{ji}$ is coefficient $i$ of $X^j$ modulo
$X^5-5X^3+4X$, the monic polynomial vanishing on these five
nodes. The code uses $r_j=5r_{j-2}-4r_{j-4}$ from $j=5$.
The correction bounds the alias of every unresolved high coefficient.
The two face jumps are computed instead by signed coefficient
subtraction after exact interpolation, with the same initial
quadratic wave as above, now using $t$ as the variable.

For each residual or jump retain the constant price $b_0$, first
price $b_1$ and the higher-order price
$b_*=\sum_{i=2}^{32} b_i R^{i-2}$ with $R=3.63\cdot10^{-6}$.
This supplies the inputs to the small-amplitude calculation. For
the predecessor sweep set $d=2\cdot10^{-25}$. The inequality
$t^2+d\ge8\cdot10^{-13}|t|$ yields the price
$(R^2+d)(b_0/d+b_1/(8\cdot10^{-13})+b_*)$ in the combined
forcing column. All residuals, jump charges and masses delivered
to the sweep are rounded upward on a $10^{-80}$ grid.

## 6. Controls

The standalone exact tests multiply sparse polynomials using
$2T_jT_k=T_{j+k}+T_{|j-k|}$ with rational coefficients. For 28
tests across the four schedules they bound both the shortfall and
the allowed excess of all seven charges. They include alternating
signs, zeros, terms deliberately much smaller than the rounding unit
after multiplication, and inputs occupying different bit ranges.
Additional rational checks cover the cardinal matrices, alias
majorants, wave profile conversion and radial chord bound.

The 17 December 2026 run produced the following digests in schedule order.

| Generated data | SHA-256 |
| --- | --- |
| Nodal bounds | `8c853640cbd9e99a02237f67d8cad3669a3d6d4c1346242e34ab28fc327c775d` |
| All phase prices, shape masses, launch and jumps | `b246c76189711e60246f51098d142b9c1493bac37ade8884928222bd43e12f18` |

For a separate diagnostic, Fable's audit computed individual polynomial
products by exact Chebyshev convolution and correlation. An exploratory
run of the phase calculation used those external nodal results. The
reported final calculation regenerated every node from the raw proposals
with the new producer and used only those fresh results. Comparing the
regenerated values afterwards, all 245,742 charges covered the exact
values for matching files, digests and step sizes. There were 35,106
equalities. The greatest absolute excess was below
$2.310\cdot10^{-33}$ and the greatest relative excess below
$9.352\cdot10^{-8}$. This comparison is optional. A reviewer with
the separate audit outputs can set `D` to its `independent/` directory
and run

```sh
python3 -B -S "$q/test_defects.py" "$t/node_costs" --compare "$t/negative.ndjson" \
   "$D/union-residuals.ndjson" "$D/shape-residuals.ndjson"
```
