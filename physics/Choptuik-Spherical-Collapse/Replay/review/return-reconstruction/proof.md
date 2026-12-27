# From RT dyadics to uniform first-return inequalities

[Result and replay](README.md) · [Certificate](certificate.json) ·
[Axis and section](axis/proof.md) · [Comparison inequalities](algebra/proof.md) ·
[Time and stopping](time/proof.md)

## 1. What must be enclosed

Assume the analytic RT background, the real and parity symmetries and
the weighted error \(\epsilon=2^{-277}\) of the [Stage 1 verification](../rt-reconstruction/README.md).
We use the physical and optical identities of the
[graph supplement](../../paper/stage3_graph/stage3-graph.tex).
In particular the physical radius \(y\) increases from zero at the
axis to one at the incoming generator. Use the same prescribed
generator for the two waves. Compare in physical time \(s\) at fixed
\(y\). The reference phase indexes the estimates even when the
perturbed wave has a different optical clock.

The [algebra proof](algebra/proof.md) gives local existence, continuation
and a lower triangular comparison for five nonnegative error norms.
Use that proof's \(U,V,W,D,D_2\), ordered as the primitive
\(L^2\) and sup norms, then the wave, slope and curvature sup errors.
The first four rows apply to \(C^1\) solutions. In this note we
establish every entry of the comparison, uniformly up to the guard
\(W\le1/500\). We need the background wave differentiated three times
but no smallness assumption on the difference of the derivatives
beyond the initial data.

The [generator](grid.py) reads the decompressed dyadics at denominator
\(2^{650}\) after checking the reference hash. For fields 2 and 4
the \(m,j\) entry is the complex pair multiplied by
\((1+[m>0])(1+[j>0])\). A resulting coefficient \(a+ib\)
contributes \(\Re((a+ib)e^{im\sigma/2})T_j(\xi)\).
The zero temporal row is real.
The fields have even and odd \(m\), respectively. Thus an optical
shift by \(2\pi\) preserves the metric and reverses the scalar.
The calculation covers closed rectangles on
\([0,2\pi]\times[0,1]\), including the endpoints on both sides of
the seam. All subsequent charges are invariant under simultaneous
scalar reversal.

## 2. Exact retained polynomials and truncation

Let \(L=\log 2,\ l=L/\nu\). Set \(x=2^{1-z}-1\),
\(t=1-x=2-2^{1-z}\), \(\xi=1-2^z\). The two fields evaluated on
the ray are
\[
 q_i(\sigma,z)=\omega_i(\sigma+l(z-1),\xi).
\]
These follow by substitution in the incoming-label formulas of
[the axis proof](axis/proof.md). The physical clock is
\(c=\nu-\omega_2(\sigma,+1)\). In particular the clock argument
differs from the cone argument \(\xi=-1\).

Retain \(m\le116\), \(j\le N=199\). Within a Fourier row normalized
derivative \(k\) is given by the Chebyshev coefficients of
\[
 \frac1{k!}\left(L(\xi-1)\partial_\xi+iml/2\right)^k .
\]
Here the operator acts on the unshifted spatial polynomial before
multiplication by the complex phase. For an input vector \(v\)
the coefficient of \((\xi-1)\partial_\xi v\) at degree \(j\) is
\[
 jv_j+(1+[j>0])\sum_{r>j}(-1)^{r-j}r v_r .
\]
This follows from \(T_r'=r U_{r-1}\), expanding the sine quotient,
and \(2\xi T_k=T_{k+1}+T_{|k-1|}\). The alternating tail can
be updated in one backward pass. The coefficient one-norm of
differentiation through degree \(j\) is at most \(j^2\), since the
derivative coefficients are nonnegative and sum to \(T_j'(1)=j^2\).
Multiplication by \(\xi\) costs at most one. The complete operator
preserves degree and costs at most \(K_j=2j^2+3m\), using \(L<1,l<5\).

Let \(Q=2^{168}\). Alternating series for
\(\pi=4(\arctan(1/2)+\arctan(1/3))\) and the positive series
\(L=2\operatorname{atanh}(1/3)\) bracket the constants. The former
uses the first omitted term and the latter a geometric tail.
Enlarge \(\nu\) by \(\epsilon\) before division. For each center
the code verifies distance at most one lattice unit from **both**
endpoints. Write \(L_c,H_c\) for the resulting integers for \(L,l\).

The centered derivative numerators \(v_k\) have common denominator
\(d_k=2^{650}(2Q)^k k!\). Compute exactly
\[
 v_{k+1}=2L_c(\xi-1)\partial_\xi v_k+imH_c v_k .
\]
Let \(a_k\) be their summed absolute real and imaginary coordinates
in this row. The error in the same numerator units starts at zero
and is bounded recursively by
\[
 e_{k+1}=2Q K_N e_k+(4N^2+m)a_k .
\]
Indeed the first term propagates the error under the true operator
and the second applies the multiplier differences to \(v_k\).
Sum \(e_k/d_k\) over retained rows. To this add, for every omitted
entry, its absolute coordinate sum in physical units times
\(K_j^k/k!\). Include all omitted radial degrees even in retained
temporal rows.

At order zero the true correction costs \(\epsilon\). At order
\(k>0\) use
\[
 \epsilon\,2^{k-1}\left(195^k+50^k(2k)!/k!\right).
\]
Indeed the weights \((65/64)^m(5/4)^j\) dominate
\(\exp(m/65+j/5)\) by \(\log(1+x)\ge x/(1+x)\).
Bound each power separately using \(u^p\le p!e^u\) and
\((a+b)^k\le2^{k-1}(a^k+b^k)\). These bounds also justify
termwise differentiation on the real rectangle. Call the sum of
all errors \(E_k\), and set \(M_{k,b}=\sum_m(a_k/d_k)(m/2)^b\).
The code forms orders zero through six so that all orders needed
for cell interpolation are available.

## 3. Corner evaluation and the closed-cell allowance

Time rotations start with angle \(\pi/n_t\). The radial shift uses
angle \(-l/(2n_z)\), iterating from the cone. A real step
\(e^{L/n_z}\) gives the radial powers of two. All three start with
an order-32 Taylor sum, computed rationally using the corresponding
center. For \(0<u<1/16\) the tail is at most \(2u^{33}/33!\),
checked below \(1/Q\). Center perturbation costs at most \(2/Q\)
by the mean value bound, and rounding costs at most \(1/Q\) in
Euclidean norm. Allow \(5/Q\) in each seed.

Here are explicit cumulative bounds for the basis generation.

* A complex multiplication rounded in both coordinates costs at most
  \(1/Q\). With seed error \(b\), the error after \(j\) powers is
  at most \(j(b+1/Q)(1+b)^j\), by subtraction from the exact unit
  rotation. This is below \(2^{18}/Q\) through 16,384 steps with
  \(b=5/Q\). Apply it again through 116 steps with \(b=2^{18}/Q\)
  to get less than \(2^{30}/Q\). In both bounds one can replace
  the exponential factor by 2 using the geometric majorant
  \(1/(1-jb)\).
* For the positive real mesh the exact powers are at most two.
  With seed error \(5/Q\), the error obeys
  \(d_{i+1}\le(e^{L/n_z}+5/Q)d_i+11/Q\). Each propagated
  factor is at most \(2(1+5/Q)^{n_z}<4\), so \(d_i<2^{20}/Q\).
* In the Chebyshev recurrence at true argument \(\xi\in[-1,0]\),
  the local error is at most \(4\cdot2^{20}/Q+1/Q\) while
  the computed basis has modulus at most two. The initial argument
  error is at most \(2^{20}/Q\). Each injected error is propagated by
  a polynomial \(U_j(\xi)\) of modulus at most \(j+1\), by the sine
  quotient and continuity at the endpoints. The sum of all factors
  is below \(200^2\). The resulting error is below \(2^{40}/Q\),
  which proves the assumed bound of two by induction.

Consequently rounding to \(P=2^{60}\) costs in total at most \(1/P\)
per coordinate, and the stored real radial power at the coarser
scale \(D_*=2^{34}\) is within \(1/D_*\).
The [native projection](rays.hpp) computes radial dots, a radial
complex rotation and the real part of the temporal sum in that
order. The coefficient scale is \(C=2^{44}\). There are at most
\(59\cdot400\) coordinates per field per order. The coefficient
rounding costs at most \(23600/C\). The unrounded mass is checked
below 9000. The radial basis perturbation costs at most \(9001/P\)
in summed complex moduli. Each rotation costs at most \(2/P\)
times the current mass, which remains below 9002. The component
floors of the radial dots and first rotation and the final projection
then give a total corner arithmetic error bounded by
\[
 (23600+500)/C+100000/P+2/D_*<10^{-8}.
\]
Floors can be charged at their point of injection and propagated
by exact unit rotations, with perturbations charged on the computed
operands. The shorter clock trace uses the same bound. It first
sums **all** radial entries at \(+1\) exactly for each temporal
row. Its mass is bounded by \(M_{0,0}+E_0\) (for the stored runs
the order-zero mass ceiling for field 2 is 2 and \(E_0<2^{-95}\)).

The error of linear interpolation of a twice differentiable scalar
on an interval of length \(h\) is at most \(h^2\sup |f''|/8\).
Apply this in succession, since each interpolation is a contraction
in sup norm. Enclose the exact retained derivative throughout a
cell using the hull of the four machine corners, enlarged for the
total errors by
\[
 10^{-8}+E_k+
 \frac{\pi^2}{2n_t^2}(M_{k,2}+58^2 E_k)
 +\frac{(k+1)(k+2)}{8n_z^2}(M_{k+2,0}+E_{k+2}).
\]
The frequency factor 58 applies solely to errors **within retained
rows**. The extra nonnegative parts of \(E_k\) in the interpolation
term are harmless. Omitted modes and the true correction have already
been paid pointwise, without a frequency cutoff. For the clock
trace use only the time term with its own exact second moment, the
temporal tail, the correction and the corner fee. All charges are
rounded up to the lattice \(1/D_*\).

## 4. Directed arithmetic and the physical fields

[interval.hpp](interval.hpp) represents closed intervals by two signed
64-bit integers at scale \(D_*\). Every bound is checked to lie
strictly between \(-2^{62}\) and \(2^{62}\). Integer division rounds
toward zero, so subtract one exactly for a negative remainder to
obtain floor. Use its negative at the negated numerator for ceiling.
Multiplication takes the minimum and maximum of all four 128-bit
products. Scalar multiplication reverses the order for a negative
factor. Interval division requires a strictly positive divisor
interval, using monotonicity for each sign of each numerator endpoint.
Square the absolute interval for repeated factors. Intersection is
used only with a second enclosure or an analytic restriction.

An unsigned upper square root here means the single number
\(\lceil\sqrt{D_* h}\rceil/D_*\) for integer upper endpoint \(h\).
The integer Newton iteration starts above the root and checks the
two adjacent squares before rounding up. This number only enters
upper estimates with nonnegative factors or absolute values. For
\(|x|\le8\), evaluate the exponential at \(x/16\) with 13 Taylor
orders and add one symmetric unit, since \(2/(2^{14}14!)<1/D_*\).
Four outward squarings recover the exponential. For \(j\ge1\)
evaluate \(2\operatorname{atanh}(1/(2j+1))\) through degree 21.
The omitted positive sum is below \(3/(23\cdot3^{23})<1/D_*\).

The emitted coefficient stream uses little-endian signed 64-bit
words. `Spectrum` validates dimensions, indices and basis ranges,
checks each read and rejects trailing data. For a freshly generated
stream a radial dot is bounded by
\(P(9000C+23600)<2^{118}\). The two-term rotation and the time
projection are each below \(2^{119}\), summing first over the
absolute component masses and allowing the few hundred units from
flooring. Even treating each of the 59 complex clock entries as
having both components bounded by \(P\) gives \(118P^2<2^{127}\).
All later ordinary interval products are below \(2^{124}\) before
division, with room for a sum of two. Endpoint additions fit the
signed word by the strict cap. The native build also enables signed
overflow traps. This is a proof about the fresh stream. Hashes of
standalone binary proposals would provide no such bounds.

Set
\[
 E=\exp(-l\int_z^1 q_2),\qquad y=tE,\qquad
 y_z=E(L(2-t)+ltq_2),\qquad n_0=-lq_4/(\sqrt2\,y_z).
\]
These expressions use \(dx/dz=-L(1+x)\) in the chart of §2.
A complete-cell increment of the signed integral is enclosed by
the field range times \(l/n_z\). For a partial cell use the hull
of this interval and zero. This works for either sign and for
a changing integrand, by bounding its average over the chosen
subinterval. The right-to-left pass yields the axis lapse
\(G_0(0)=\nu E(0)/c\). The clock and every radial Jacobian must
have positive lower endpoint. The formula fixes the endpoints
\(y(0)=0,\ y(1)=1\), hence the intersection with \([0,1]\) is valid.

In [Geometry](rays.hpp), vector entry \(j\) is derivative \(j\)
divided by \(j!\), taken at the same arbitrary point in the cell.
Convolution is the product rule in these coordinates. From
\(E_z=l q_2 E\) and \(t_z=L(2-t)\), compute both jets and then
the jet of \(y_z\) through order four. Formal series division
solves \(bu=a\) by
\(u_j=(a_j-\sum_{k<j}u_k b_{j-k})/b_0\).
Starting with \(n_0\), differentiate the current series and divide
by \(y_z\) to produce its next physical derivative, losing one jet
entry each time. This gives four derivatives and thus
\[
 w_0^{(j)}=(2+j)n_0^{(j)}+y n_0^{(j+1)},\qquad 0\le j\le3
\]
by differentiating \(w_0=2n_0+y n_0'\). No finite-difference
approximation enters the comparison.

## 5. Radial integration and the coefficient rows

Use [bounds.hpp](bounds.hpp) with the names and identities of
[the physical-coordinate proof](algebra/proof.md). Fix a phase
and one point on the chord for this reasoning. Every enclosure
below holds for all such choices simultaneously.

### Moving cell lengths

A radial cell has physical length \(h\in[y_z]/n_z\). Accumulate
these lengths from the axis to enclose the coordinate, intersecting
with the direct enclosure \(tE\). The total must cover one.
If \(p\) bounds the previous accumulated length, the new fraction
\(h/(p+h)\) increases with \(h\) and decreases with \(p\).
For a normalized power mean
\[
 B_i(y)=(i+1)A_i f(y)
   =(i+1)y^{-i-1}\int_0^y z^i f(z)\,dz ,
\]
the fraction of the new mass is \(1-(p/(p+h))^{i+1}\).
For \(a=h/(p+h)\), calculate this as \(r_0=a\),
\(r_{i+1}=a+(1-a)r_i\), intersecting with \([0,1]\).
Mix the previous mean and the new integrand range at both endpoints
of this fraction interval. Because the coefficients are nonnegative
and the mixture is affine in the fraction, this encloses the entire
updated mean. At every intermediate point the new fraction lies
between zero and its endpoint value. The hull of old and updated
bounds thus covers the partial cell too. The first cell has full
new weight for all positive sublengths, with the limiting statement
at zero. This is the interpretation of `Mean.push` for signed
integrands as well.

### Chord and lapse

Let \(r=1/500\). Enlarge \(n_0\) by \(r/2\) and \(w_0\) by \(r\).
Bound \(N\) by the slab maximum of \(|n_0|+r/2\). The factor
between any chord lapse \(G\) and \(G_0\) is bounded by
\(\exp(\pm\delta)\) with \(\delta=\int_0^1 r y(2|n_0|+r/2)\,dy\),
by the normalization argument of the algebra proof. Therefore
one may multiply the enlarged axis lapse by
\(\exp(\int_0^y 2z n_0^2\,dz)\) using only the **reference**
integral. This avoids accruing the same chord error twice.
Enclose \(S=2A_2(Gn^2)\), \(b'=yS\), and intersect the average
\(b=A_0G\) with \(G-yb'\) and the monotonicity bounds from
the lower axis lapse to 1.

For the signed kernel use \(F=yb,\ L_b=nF,\ M=n(1-F)\)
and \(d=-4(nG+(w_0-n)b)\). In the algebra proof \(L_b\)
is written \(L\). The forward means in the code enclose
\[
 \frac{\int_0^y L_b^2}{y^2}=y A_2((nb)^2),\quad
 \bar d=A_0d,\quad A_0(d^2)-\bar d^2,\quad
 y A_1(nb(d-\bar d)).
\]
The variance is nonnegative. The other means in this pass are
\(d_S\) and the three frozen-derivative quantities
\(T_0,s_W,s_D\) of the curvature proof. Normalized power means
account for factors of \(1/3\) and \(1/4\) in these expressions.

### Reverse pass and endpoints

Accumulate \(R_m(y)=\int_y^1 M^2\) from the right, enclosing a partial
cell by the hull of successive values. Away from the first cell,
\[
 Q(y)=\int_y^1 M(u)\,\frac{du}{u}
      =\int_{z(y)}^1 \left[M(y(z))\,y_z\,\frac z{y(z)}\right]\frac{dz}{z}.
\]
The bracketed function has a signed interval bound. Multiply by
\(\log((j+1)/j)\) on cell \(j\ge1\) and take the hull of the
increment with zero for a partial cell. Skip \(Q\) entirely on
the first cell. Its row bound uses Cauchy–Schwarz and its symmetric
square contribution uses the full row estimate. On the remaining
cells the diagonal-free triangle identity in the algebra proof gives
the integrated squared Hilbert–Schmidt bound \(H\). Preserve the
sign of the covariance contribution. The subtraction of the mean
kernel uses \((1-b_{\rm ax}^+)^2\), where the upper endpoint of
the first cell's \(b\) is a valid \(b_{\rm ax}^+\le1\).
For the axis derivative test use \(4b_{\rm ax}^+\sqrt{R_m(0)}\).

For the cone use the mean of \(b'\) on \([y,1]\), appending new
physical length from right to left. The hull argument for partial
mass also works in this direction. Intersect the upper bound with
the direct ratio \((1-b)/(1-y)\) whenever the denominator is
strictly positive. Subtract the resulting maximum from one.
This proves the uniform inward-speed bound right up to the limit
at the stationary generator.

### Assigning the wave term

For \(C_0=2w_0-3n\), let \(B_y\) be the largest enclosed
\(|nb|\) on the prefix through this cell. The pairwise integral
in the algebra proof yields \(|A|\le y^2 V B_y/2\).
Charging the entire \(C_0/y\) term to the sup norm costs
\(2|C_0|B_y\) in addition to the mandatory \(2|6n^2G-3S|\).
The common row coefficient \(w_V\) is the maximum mandatory cost,
including the extra cost on the first cell. There we remove the
singular term before any division. On each later cell, use the
largest dyadic fraction of the extra cost that fits the available
allowance, verified by integer cross multiplication. Zero cost permits
fraction one. For the remainder take the smaller of the two bounds
on \(w_U\) from this split and the zero split. Both hold with the
same \(w_V\). No pointwise regularity of the chosen split is needed.

All slope and curvature entries now follow by direct evaluation of
the factored formulas in §4 of the algebra proof. The two components
of the lapse norm are bounded separately in modulus before taking
the Euclidean norm, avoiding large intermediate squares. For each
phase slab take the upper endpoints and maxima over all its cells.
The [writer](slabs.cpp) stores
\[
 (c,k_b,\lambda,v,w_U,w_V,d_U,d_W,A_b,|w'_0(0)|,t_U,t_W,t_D,\chi)
\]
in that order at scale \(D_*\), plus a separate positive clock
lower endpoint. The fields cover both endpoints of every closed
rectangle. Parallel workers handle disjoint phase-index ranges.
A failed worker invalidates the entire computation.

## 6. Completion

[The independent time proof](time/proof.md) converts these entries
into signed comparison matrices and covers the exact chronological
order from the true rising phase through one half-period and the
two extensions. Each partial extension has an upper **and** a lower
available duration. Only guaranteed time can be used for damping.
The primary propagation integrates over ordered time simplices.
A second calculation shifts each matrix to nonnegative entries
and uses a separate Taylor tail argument. They share the radial
and reference inputs. Both address intermediate peaks.

The upper wave error is strictly below the guard, so the first-exit
and continuation argument in §5 of the algebra proof applies. The
[reference sign bounds](axis/proof.md) and the error bounds give
a unique positive-time central zero, its orientation and timing.
The argument covers every solution in the indicated ball and the
full continuous time interval. Neither agreement of two resolutions
nor sampled agreement of diagnostics is used to pass to the continuum.
