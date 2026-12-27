# Stage 4 arithmetic audit

**Conditional pass for the exercised arithmetic.** I found no recurrence of the legacy negative-scalar bug and no enclosure-breaking branch on the new inputs. The transport and trapping calculations share the same interval primitives. This is a shared assumption even though neither uses the old operator. Paths below are relative to review/escape-independent.

## Signed and directed operations

* trapping/interval.hpp, lines 15–32 and 34–75, uses upward rounding. For a lower endpoint it forms the upper endpoint of the negated expression and then negates exactly. The nine sign combinations in multiplication select the extrema among all four corner products. In particular \(-2[l,h]=[-2h,-2l]\) for any signs of \(l,h\). Both \(-2H\) and \(-2h\) in trapping/crossing.cpp, lines 334 and 349, promote the scalar to an interval. There is no scalar-specific overload. The mixed-sign branch of squaring sets its lower endpoint to zero.
* The exponential in trapping/interval.hpp, lines 76–99, uses \(y=x/128\in[0,1/16]\). Horner's coefficients are \(8!/j!\). The unscaled tail is bounded by \((16/15)16^{-9}/9!<2^{-53}\). Seven squares and positive reciprocation cover both signs. Logarithm proposals require strict exponential tests at both endpoints. No libm error bound is needed.
* In flow/sweep.cpp, lines 26–72, 125–169 and 188–248, scalar comparison costs are nonnegative. Denominators of the form \(1-v\) and \(m-\delta\) are rounded down via negation. The closed strip test rounds both \(1000 k_h\) and \(-1000 k_l\) up, so it cannot miss a knot. For a positive threshold the negated lower estimate on \(|q|\) is rounded up. Adaptive guard choices are proposals tested by strict inclusion. The largest integer moment power is \(1024^3\). The annulus denominator \(100\,\mathrm{bins}^2\le1,677,721,600\) also fits signed 32 bits (crossing.cpp, lines 318–325 and 388–396).
* The Chebyshev basis in flow/range.cpp, lines 8–24, is evaluated on exact dyadic vertices. The remaining field range computation uses nearest rounding with a proved absolute pad, including the uncertainty of retaining just the lower basis endpoint (lines 26–161). For the nine-node and single-node cases I checked the two bounds in flow/range.md, lines 61–124. With \(u=2^{-53},\ \gamma_j=ju/(1-ju)\), the losses per unit of coefficient mass \(2^{-34}+\gamma_{600}+1000\gamma_{113}\) and \(2^{-34}+\gamma_{700}+1200\gamma_{180}\) are both below \(2^{-33}\). The respective pads are \(2^{-32}\) and \(2^{-31}\). Accumulation costs through \(\gamma_{7000}<2^{-38}\) fit the curvature inflation \(2^{-34}\). The 128-bit interpolation numerators fit since \((8\cdot4096+4)^8<2^{121}\). The single-node argument uses the actual 1024 radial cells in flow/local.py, lines 13–27 and 43–48. Its curvature estimate is specific to this choice.
* Rational inputs are compared back after conversion in flow/launch.py, lines 9–15, flow/solve.py, lines 44–83, and trapping/proof.py, lines 33–68. The flow uses exact decimal expansions for retained cut bounds. Trapping prints 17 significant digits after restoring nearest rounding. Python reconstructs binary64 before converting to exact rationals (crossing.cpp, lines 377–405 and proof.py, lines 71–98). Treating a short printed decimal directly as a rational would change this interface.

## Removing reliance on the auxiliary log lines

The intersection with \([0,10^{100}]\) in flow/sweep.cpp, line 57, requires justification. The regular moment yields \(d\le(2/3)R\sup G\sup |N|^2\). The main runs have \(R<3,\ \sup G,\sup|N|<100\) as in flow/sweep.md, lines 559–589. Two auxiliary passes print their maxima without exporting them in the receipt. Here is an independent bound using only the shape coefficients and a retained raw density floor.

1. The 129 central coefficient masses from the pinned coeff.json give \(l<2,\ |w_p|<17,\ k<2,\ |n|<20,\ |g|<9\). All nine central defect and jump charges are below \(10^{-32}\). See flow/shape.py, lines 89–112. The lower bound .218 for the central polynomial \(l\) follows already from small.json, domain index 1. Every operation from the common central range to the recorded minimum only widens the density interval, regardless of the correctness of the auxiliary correction sizes (flow/local.py, lines 92–113 and flow/sweep.cpp, lines 39–43 and 225–229). This use of the minimum avoids circular dependence on the corrected flow.
2. In the zero pass the log guard has \(B(r_*)=r_* /(1-r_*)<2\cdot10^{-9}\). The first four inequalities of flow/sweep.md, lines 124–152, now give \(\delta L<4\cdot10^{-9},\ \delta K<5\cdot10^{-9}\). Since \(k\) differs from the mean of \(l\) by less than \(10^{-32}\), we may use \(L,K>.2,\ K<3\). Then \(\delta W<4\cdot10^{-7},\ \delta N<3\cdot10^{-5}\), using \(\|A_1\|=1/2\). Thus \(|N|<21\) and
   \[
   \lambda<(3\cdot4+2\cdot5)10^{-9}\cdot21^2 + 4\cdot41\cdot3\cdot10^{-5}<.005 .
   \]
   The lapse inequality gives \(G<10\), so \(d<8820\) for the full connecting segment. None of these estimates uses a bound on \(d\).
3. In the first variation the coefficient \(d\) is evaluated at that same true base. The differentiated error charge \(\delta d\) is computed before clipping and retained uncut (flow/sweep.cpp, lines 53–66 and flow/shape.md, final section). The bound therefore also justifies the first pass.

## Targeted controls

Apple clang 21.0.0, arm64, C++20 with dynamic rounding and contraction disabled. I checked 6,084 pairs of intervals against exact rationals, including both signed zeros, the smallest subnormal, the smallest normal and one-ulp perturbations. The six primitive results tested for sharpness were exactly outward rounded. Division enclosed all four quotients. All 13,916 stored trapping endpoint and diagnostic values survived the C++ decimal round trip. These tests do not establish compiler correctness or verify all native executions. The ABI, binary64 rounding, gradual underflow, exception flags and the mathematical comparison proofs remain assumptions.

From review/escape-independent run `python3 -B -S ../chain-audit/rounding.py ../../tmp/chain-audit/stage4` with Python 3.11 or newer. Use the directory containing the fresh coeff.json as the last argument. Omitting the directory runs only the checks against the saved records.

[Runnable check](rounding.py)

