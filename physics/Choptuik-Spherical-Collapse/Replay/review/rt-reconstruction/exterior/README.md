# Independent reconstruction of the Stage 1 exterior columns

**PASS_EXTERIOR** on both systems. [Fresh certificate](certificate.json) ·
[Fresh rectangles](boxes.txt) · [Comparison with every earlier claim](comparison.json) ·
[Direct column checks](controls.json)

The [builder](build.py) and [integer solver](enclose.cpp) use the coarse
RT table as their sole numerical input. The operators come from
[the selected and constraint equations](../../../paper/four_stage_review/echo.tex)
with the cuts, component weights and high-column specification in the
[exterior proof](../../rt-independent/exterior/README.md). No old
stencils, subdivision, proposal, program or bound enters the new
calculation. The new solver uses integer division for the trial,
Gaussian error propagation for each coefficient, a separate treatment of
the homogeneous suffix and a new subdivision. It uses no floating-point
arithmetic, GMP, NumPy or FLINT.

## Results

The two component weight vectors are \((20,60,6,25)\) and \((1,1)\).
The excluded low rectangles have sizes \(58\times174\) and
\(26\times78\). The reported column counts include both real coordinates
where applicable. The certificate records exact rational strings.
The bounds below round the exact results up to ten decimal places.

| Sector | Real high columns in test region | Fresh rectangles | Earlier rectangles checked | Uniform bound including both tails |
|---|---:|---:|---:|---:|
| \(a\) | 953,841 | 1,640 | 1,530 | 0.8920632609 |
| \(b\) | 953,841 | 1,710 | 1,563 | 0.9117981569 |
| \(c\) | 953,841 | 630 | 643 | 0.6697810605 |
| \(d\) | 953,841 | 98 | 89 | 0.6622210136 |
| \(e\) | 953,841 | 423 | 415 | 0.8171223357 |
| \(f\) | 954,954 | 426 | 456 | 0.6698506860 |
| \(g\) | 954,954 | 1,527 | 1,390 | **0.9240475822** |
| \(z\) | 957,825 | 689 | 700 | 0.6775436630 |
| \(h_{\rm even}\) | 957,825 | 845 | 861 | 0.7478077175 |
| \(h_{\rm odd}\) | 957,825 | 912 | 922 | **0.7948317169** |

The primary and sharp sets contain 6,679,113 and 2,873,475 real
columns respectively within \(0\le m<800,\ 0\le n<2400\).
The largest fresh bounds are attained on the singletons \((7,175)\)
of \(g\) and \((2,79)\) of \(h_{\rm odd}\). The high-column estimate
is for \(H(I-UV)H^{-1}\) where the candidate \(V\) is the identity on
these inputs. Every output mode contributes, including the low output
coordinates. The parameter replacing a gauge coordinate belongs to the
low system alone.

The [comparison](compare.py) uses the [old public claims](../../rt-independent/exterior/leaves.json)
as test targets only. It passes just their coordinates to the new
solver, without subdivision, and tests each old integer bound separately.
All 6,086 primary and 2,483 sharp claims enclose the new answers.
Even adding the new omitted-shift allowance to the fresh bound on each
old box leaves slack at least \(843460\,2^{-42}>1.91\cdot10^{-7}\).
The least slack occurs for the even sharp \(h\) sector at \((36,78)\),
whose omitted term is zero. The [comparison stream](rechecked.txt)
follows the same format as the fresh stream.

## Reconstruction from the operator

Let \(T=65/64\), \(R=5/4\), \(c_j=2-\mathbf1_{j=0}\), and
\(\nu=N/2^{32}\), \(N=722873400\). A coordinate has basic weight
\(c_m c_n T^m R^n\), multiplied in the range by its component factor.
Use the real 1-norm of a complex coefficient, denoted by \(|\cdot|_1\).
The derivative of a quadratic monomial is obtained by selecting each
of its two factors in turn. In the constraint product select only the
sharp factor. The driver reads the four coarse arrays in units
\(2^{-70}\), checks dimensions, parity and zero time reality, and
assembles these derivatives in units \(2^{-72}\). The sharp labels
in the files are \(z,h,o\) for \(z,h_{\rm even},h_{\rm odd}\).
The integer \(\gamma\) for division is the corresponding input
coefficient in \((0,a+2c,-a,2g)\) or \((0,z)\).
The full division adds \(2\nu\gamma(-1)^j\) at the same time and
radial displacement \(-1-2j\). Retain shifts through \(-121\)
for the finite work.

Take one positive time input \(m\) and all signed outputs \(s=m+A\),
\(-40\le A\le40\). The other time partner at \(-m\), when present,
has the same total cost by conjugation, absorbed by \(c_m=2\).
Their overlap is bounded by the triangle inequality. Multiplication
by \(i\) for an imaginary input preserves the real 1-norm. The
zero-time input has no partner and its output sum already includes
both signs. This justifies the single-input calculation even at
\(s=0\). An output time factor \(T^{|m+A|-m}\) is largest at the
left endpoint of the box, by the piecewise slopes \(-2,0\).

For one input sector and one output row write \(C_{A,j}\) for the
multiplier including retained division. Extend the background part by
conjugation in time and evenness in radius. Set \(Q=2^{48}\).
The forcing in scaled coordinates at \(k=n+j\ge0\) is
\[
 F_j=Q R^j(C_{A,j}+\mathbf1_{n>0}C_{A,2n+j}).
\]
The reflected summand uses \(2n+j=k+n>0\) and so cannot contain a
division shift. It vanishes for \(n>100\). Retain the nearest integer
parts of \(Q R^j C_{A,j}\) for \(-121\le j\le100\). Store also the
nearest integer to \(2^{55}R^{-2n}\) for \(0\le n\le100\).
The reflected approximation multiplies the stored coefficient at
\(2n+j\) by this factor in units \(2^{-55}\), then rounds once more.
Each component of every stored coefficient has magnitude below \(2^{51}\).
Thus the per-component error is at most
\[
 1/2+1/2+2^{51-56}+1/2<2
\]
including the direct term. In particular
\(|F_j-\widehat F_j|_1\le4\). All initial coefficient and power
roundings use exact fractions.

## A residual bound on each closed rectangle

Write \(h=2\) in the first row, \(h=1\) in the others,
\(d=5^h\), \(e=4^h\), and \(M=2^{32}\). Only odd output degrees occur
in the first row. Subtracting the next transport equation on the
line cancels its derivative suffix. The scaled unknown \(u_j\), in
the same units as \(F_j\), satisfies
\[
 d(a+ib)u_j+e(c-ib)u_{j+h}=M(dF_j-eF_{j+h}),
 \qquad a=N(k+1),\quad c=N(k+h-1),\quad b=Ms/2.
\]
In particular \(0\le c\le a\). This bound is valid all the way down to
the axis. Set \(u=0\) above \(j=100\).

A box has endpoints \([l,r]\times[p,q]\) of the sector's parities,
with \(p=q\) or \(p\ge123\). Hence the retained forcing in displacement
coordinates is common to the entire box. Both arithmetic midpoints are
integers even if they have the opposite parity. Use the midpoint values
of \(a,b,c\) and generate any Gaussian integer trial \(v_j\). The
executable uses a shifted integer approximate quotient and sets \(v_j=0\)
for \(j<-121\). Substitution uses the full integers without the shift.
Put
\[
 L=M(d\widehat F_j-e\widehat F_{j+h})
       -d(a+ib)v_j-e(c-ib)v_{j+h}.
\]
The radial and time half-widths in coefficient units are
\(\alpha=N(q-p)/2,\ \beta=M(r-l)/4\). For a complex \(z=x+iy\) use
\[
 B(z)=\max(|x|,|y|)+(5/12)\min(|x|,|y|).
\]
This dominates \(|z|\) by the chord of the convex function
\(\sqrt{1+t^2}\) on \([0,1]\), since \(\sqrt2<17/12\).
The residual of \(v\) against the true right hand side throughout the
box has modulus at most
\[
 E=B(L)+\alpha B(dv_j+ev_{j+h})+\beta B(dv_j-ev_{j+h})
      +4M(d+e).
\]
Indeed \(a,c\) change by exactly the same amount and the imaginary
coefficients have opposite signs.

Set \(x=N(p+j+1)\), \(y=(M/2)\max(0,l+A,-r-A)\).
Use the greatest lower integer bound \(D\) among \(x,y\) and the
floors of the dot products of \((x,y)\) with
\((12,5)/13,(5,12)/13,(4,3)/5,(3,4)/5\).
All the vectors have Euclidean norm one. Thus
\(0<D\le |a+ib|\) at all parameters. Starting with zero error above
the last coefficient, take
\[
 \rho_j=\left\lceil E/(dD)\right\rceil+
         \left\lceil e\rho_{j+h}/d\right\rceil .
\]
Subtract the two equations and use \(|c-ib|\le|a+ib|\) to obtain
\(|u_j-v_j|\le\rho_j\) inductively. Multiplying all terms for \(E\)
by 12 avoids any floating calculation. Each contribution costs at most
\(|v_j|_1+\lceil17\rho_j/12\rceil\) before multiplicities.

Continue through \(j=\max(-p,-121-h)\) on the active parity.
This includes the first zero trial beyond the cutoff whenever it is
an output coordinate. If lower coefficients still exist, the last
included equation has zero current trial and forcing. All lower
equations are homogeneous, so their combined modulus is at most
\(e\rho_{\rm last}/(d-e)\). Convert this once by \(17/12\) and
round up. If the lowest admissible \(k\) has already been included
for all inputs, no such term is needed. This rule also handles
\(p=q=122\).

The line accumulator uses twice the radial ratio \(c_k/c_n\).
For \(n=0\) this is 2 at the axis and 4 elsewhere. For \(n>0\) it
is at most 2, reduced to 1 at a known axis for a singleton. A
homogeneous tail occurs only when \(n>0\). Weight by the row factor
and the upper-rounded time ratio in units \(2^{-34}\), sum over the
lines, and divide by \(2Q\,2^{34}\) and the input component factor.
The stored answer rounds up to units \(2^{-42}\).

## Infinite complement and omitted shifts

For a row let \(C\) be the signed weighted coefficient mass of its
convolution multiplier alone, and \(G=2\nu|\gamma|/(1-R^{-2})\).
By submultiplicativity, the forcing norm ratio for retained terms is
at most \(C+G/R\), and for omitted terms at most \(G R^{-123}\).
The difference reduces to two shifted entries of combined norm
at most \(1+\sigma\), where \(\sigma=(4/5)^h\). If the physical
diagonal on their support has modulus at least \(g\), the transport
inverse costs at most
\[
 \frac{17(1+\sigma)}{12g(1-\sigma)}
\]
on that forcing. This follows by following each forced coefficient
down the recurrence with modulus ratio at most \(\sigma\), counting
the decreasing radial multiplicity and converting to real 1-norm
once. Only the initial forced entries require the lower bound \(g\).

For \(m\ge800\), \(|s|\ge760\). For \(n\ge2400\), after differencing
\(k\ge2400-121-h\) on retained terms. Hence take
\(g=\min(380,\nu(2400-121-h+1))\) there. For omitted shifts take
\(g=\nu\) everywhere. Sum over rows with output/input component ratios.
The exact fractional sums are rounded up at \(2^{-50}\) for the far
bound and \(2^{-65}\) for the omitted bound. Each final answer is
\(\max(\text{inside},\text{far})+\text{omitted}\). Finite support is
dense in these weighted spaces, so the bounds extend to all high inputs.

## Cover, controls and integer ranges

The fresh subdivision first isolates \(n\le122\), then starts the
remainder in 40-frequency strips, clipped to the high region. It
bisects along the longer side in the relative scales \(3m,n\), stopping
at a bound below 0.67 or at a singleton. The verifier checks the actual
maximum, independently of the stopping rule. The two text streams each
use six space-separated integers per line, in order

~~~text
sector_index l r p q upper_in_units_of_2^-42
~~~

The sector index starts at zero in the order abcdefgzho. The checker
marks every radial parity bit on every time parity row, rejects overlap
and compares the resulting word with the exact complement of the low
cut. The separate count charges one real coordinate at zero time and
two at every other frequency.

[controls.py](controls.py) reparses the table with an independent
coefficient scan and compares each symbolic derivative with hand
differentiation. It also checks 194 selected signed columns by explicit
folding of both time and radial partners, **all** division terms and
unscaled backward elimination of the original triangular system with
its full \(2\nu k\) suffix sums. The proposal uses \(2^{-176}\) units.
The exact integer residual in the original system costs at most its
weighted norm times \(76\), since \((17/12)9/\nu<76\). All normalized
residual allowances were below \(2^{-70}\). Each of 154 finite
columns fits both the fresh containing rectangle and a new singleton
bound after adding the omitted shifts. Another 40 fit the far estimate.
The [control stream](controls.json) gives the signed test inputs as
\((m,n,\text{imaginary flag})\) followed by lower and upper integer
endpoints in units \(2^{-60}\). Six controls reject missing, duplicated,
wrong-parity, mixed-axis, excessive and undercharged claims.

In the native calculation \(|a|,|b|,|c|<2^{41}\).
The stored Gaussian trials have magnitude per part below \(2^{55}\)
by a checked bound, and the folded forcing below \(2^{52}\).
Thus the intermediate complex numerator before subtracting the current
trial has parts below \(2^{102}\). Its right shift by 23 followed by
the conjugate multiply has parts below \(2^{121}\). The unshifted
residual parts are below \(2^{103}\). The real products
\(dv\pm ev_{\rm next}\) fit below \(2^{61}\) per part. Both half-widths
are below \(2^{40}\), so the numerator for the radius fits below
\(2^{110}\) including the factor 12. The ceiling divisors are positive,
and the code tests \(\rho<2^{59}\) before narrowing. The line has
at most 224 entries. Its cost including the suffix fits below
\(2^{71}\), also checked. The time multiplier is below \(2^{35}\),
the component factor below \(2^6\) and there are at most 324 lines.
All final sums and ceiling additions fit signed 128-bit arithmetic.
The code assumes C++20 with signed 128-bit support, correct compiler
and integer arithmetic, thread isolation and intact files. These checks
assume the given equations, basic weights and coarse table. They do not
by themselves verify the separate low inverse or the contraction theorem.

## Reproduction

Run from the repository root with Python 3.12 and a C++20 compiler.
The first command needs no earlier certificate. The second and third
read the earlier published leaf claims. Both native calculations were
also run with undefined-behavior sanitization. Optimized and sanitized
streams and receipts agreed byte for byte.

~~~sh
e=review/rt-reconstruction/exterior
w=tmp/rt-reconstruction/exterior/replay
.venv/bin/python -B -S "$e/build.py" --workers 6 --output "$w"
.venv/bin/python -B -S "$e/compare.py" --workers 6 --output "$w"
.venv/bin/python -B -S "$e/controls.py" --workers 6 --from-dir "$w" --output "$w"
for f in boxes.txt certificate.json rechecked.txt comparison.json controls.json
do
    cmp "$e/$f" "$w/$f" || exit 1
done
.venv/bin/python -B -S "$e/build.py" --workers 6 --sanitize --output "$w/sanitized"
.venv/bin/python -B -S "$e/compare.py" --workers 6 --sanitize --output "$w/sanitized"
for f in boxes.txt certificate.json rechecked.txt comparison.json
do
    cmp "$w/$f" "$w/sanitized/$f" || exit 1
done
~~~
