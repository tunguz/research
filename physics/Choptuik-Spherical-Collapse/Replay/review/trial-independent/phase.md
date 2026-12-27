# Deriving the launch phase from the RT table

[Program](phase.py) · [Outward decimal endpoints](phase.json) · [Tests](test_phase.py)

The input is the uncompressed byte sequence of
[RefAplusB.dat.xz](../../output/verification/inputs/rt/RefAplusB.dat.xz).
Its SHA-256 is checked against the [source table identity](../../output/verification/inputs/rt/README.md).
The code parses all four fields independently of project software. It uses
the scale and fields 2 and 4 for the phase. No numerical results from the
source or trial calculations enter this computation.

**Mathematical hypotheses.** Assume the Stage 1 real analytic RT solution,
the gauge and reflection parities of the RT expansion, the joint correction
bound with radius \(\epsilon=2^{-277}\) and weights \((65/64)^m(5/4)^j\),
and the [geometric map to a Bondi cone](../../output/verification/reduced/rt_geometry.md).
The computation derives the phase and clock for any such solution. It does
not construct the solution or reprove the Stage 1 theorem.

## Exact trace and clock

Each integer pair \((a,b)\) represents \((a+ib)2^{-650}\). The real
term in the field is
\[
 (2-\delta_{m0})(2-\delta_{j0})T_j(\xi)
 (a\cos(mt/2)-b\sin(mt/2))2^{-650}.
\]
The parser checks the field dimensions, parity restrictions, real zero
frequency and Fourier gauge. On the axis the Chebyshev factor cycles through
\(1,0,-1,0\). On the unreflected cone at \(\xi=+1\) it equals one.
Summing over the radial index exactly gives reference traces
\(A(t)=\omega_4(t,0)\) and \(B(t)=\omega_2(t,1)\). The trace of the
corrected solution differs by at most \(\epsilon\) in each value and
by at most \(64\epsilon\) in its time derivative, since
\(m/2\le 64(65/64)^m\). No finite reference modes are truncated.

Write \(\nu_0\) for the reference scale, \(b_0\) for the constant term of
\(B\), and \(M_k(F)=\sum_m(|a_m|+|b_m|)(m/2)^k\) using already scaled
and summed trace coefficients. The cone clock satisfies
\(ds/dt=\nu-B_{\rm true}(t)\). Its lower bound
\[
 \nu_0-b_0-2\epsilon - (M_0(B)-|b_0|)>0.24078
\]
checks monotonicity. The even frequencies in \(B\) give
\[
 \nu\in\nu_0+[-\epsilon,\epsilon],\qquad
 T\in 2\pi(\nu_0-b_0+[-2\epsilon,2\epsilon]).
\]
The two charges allow independent corrections of the scale and field.

## Fixed-point evaluation with an explicit error budget

The core verifier uses Python integers and fractions. Put \(Q=2^{384}\).
For \(u\in[0,8]\) on the \(1/Q\) grid the code evaluates the degree-128
Taylor polynomial of \(\exp(iu/2)\) in units of \(1/Q\). It rounds each
term magnitude down after multiplying the preceding magnitude by
\(u/(2k)\). Its error in grid units at order \(k\) is bounded by
\(\sum_{j=0}^{k-1}4^j/j!<e^4<81\), by iterating the one-step recurrence.
The complex Taylor remainder along the real line is at most
\(4^{129}/129!<1/Q\), since the exponential has unit modulus there.
The total complex error is below \(2^{14}/Q\).

Repeated complex multiplication by this approximate unit costs less than
two more units per step from flooring both coordinates. If the current
approximate power has modulus at most two, the absolute error in grid units
increases by at most \(2\cdot2^{14}+2\), by adding and subtracting the
approximate power times the exact unit. Up through step 450 this gives
an error below \(2^{24}\) units. This also keeps each approximate modulus
below two and closes the induction. The value and derivative are then
integer dot products divided exactly. The combined pointwise errors,
including the unknown analytic correction, are bounded by
\[
 E_0=2^{24}M_0(A)/Q+\epsilon,\qquad
 E_1=2^{24}M_1(A)/Q+64\epsilon.
\]

## One rising crossing

On \([1/4,3/8]\) the midpoint derivative enlarged by
\(E_1+M_2(A)/16\) is below \(-0.9787\). The two endpoint values have
opposite certified signs. On the remaining interval from \(3/8\) through
\(1/4+2\pi\), the code uses closed cells of length \(1/16\), rounding
the outermost cell outward. The largest midpoint value plus
\(E_0+M_1(A)/32\) is below \(-0.0178\). In these two estimates the
finite reference is extended by the derivative or second derivative
mass. The correction allowance already covers every point in the cell.
By odd Fourier parity the next optical half-period negates the field,
so there is exactly one crossing per half-period modulo this shift.

Bisection keeps sign-resolved brackets. If the midpoint sign is
indeterminate, the mean value theorem gives a radius of
\((|A_{\rm approx}|+E_0)/d\) with \(-d<0\) the certified upper bound
on the true derivative. Outward integer rounding and intersection with
the current bracket preserve every possible root \(u_*\).

The axis of the initial cone has time \(\phi-\log(2)/\nu\), giving
\(\phi=u_*+\log(2)/\nu\). The term \(n(s,0)\) is the negative of
the true axis trace times a positive factor by the RT chart formula.
Its derivative at this crossing is positive since the trace is
decreasing and the physical clock increases. The elementary constants
are bounded with rational series. Machin's identity
\(\pi=16\arctan(1/5)-4\arctan(1/239)\) uses the first 91 alternating
terms for each arctangent and bounds the error by the next term.
For \(\log 2=2\operatorname{atanh}(1/3)\) the first 140 terms have
positive tail at most \(9/(4\cdot281\cdot3^{281})\).

The resulting phase interval has width less than \(2^{-270}\). The JSON
endpoints round outward to 90 decimal places. The chart adapter converts
the exact fractional bounds to Arb balls by division and interval union.
It does not use the rounded JSON. The tests compare selected trigonometric
values to direct high-precision ball evaluations, check that the adapter
contains each rational endpoint and reject a reversed scalar orientation.

## Reproduction from the repository root

~~~sh
.venv/bin/python -B -S review/trial-independent/phase.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/trial-independent/test_phase.py
~~~

Only the adapter and the tests need python-flint. The first command runs
the exact phase computation without site packages.
