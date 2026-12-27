# Independent arithmetic controls for the negative sweep

[Tests](test_kernel.py) · [Native adapter](probe.cpp) · [Intervals and radial constraints](bounds.hpp) · [Jacobian and transport](kernel.hpp)

Run from the repository root with Python 3.10 or newer and a C++20 Clang compiler.

~~~sh
python3 -B -S review/negative-independent/test_kernel.py -v
~~~

The adapter is compiled in a temporary directory with the same floating-point options as the sweep. It calls the new native primitives on synthetic inputs and exchanges exact binary64 bit patterns over pipes. The driver rejects any test input that would change when converted to binary64. Python's standard-library rational arithmetic computes the expectations. No certificate, proposal or original solver is used. The suite passed all nine tests.

## What the controls check

- **Interval signs and domain errors.** The arithmetic test crosses eleven signed intervals with themselves and four signed scalar multipliers (484 cases). These include zero, subnormal values and a negative factor of two. It compares sums, differences, products, squaring, reciprocals, division, magnitudes and hulls with rational endpoint operations. Invalid durations and zero denominators must stop the program.
- **Attenuation.** At 65 dyadic points and two nontrivial intervals the reference for $e^{-x}$ uses alternating Taylor sums through orders 20 and 21 at the endpoints. These bound the actual exponential by the alternating series test. The driver also checks the upper bound for $x/(1-x)$.
- **Integral moments.** On 1024 successive signed cells the driver integrates the extremal step functions against $u^{p-1}$ for $p=1,2,3$ using exact primitives. The native range must contain both endpoint enclosures, including the limiting value at the axis.
- **Closed origins.** For every cell of three meshes and three pairs of attenuation bounds (4632 cases), the output must cover every incident closed origin bin. Exact knot examples require equality of the index sets.
- **Constraint reconstruction.** The test uses the nonzero constant proposal $L=1$, $M=2\alpha$, $N=\alpha$, $G=1$, $d=0$, with $\alpha=\pm1/8$. Allow $\alpha^2$ for each of the two metric defects and $2|\alpha|$ for the momentum equation. In the guard of radius $\delta$ choose constant $L=1\pm\delta/2$, $M=2\alpha\mp\delta$. This gives $|\log L|\le\delta$ for the tested $\delta=0,1/1024$. The exact constraints simplify to $K=L$, $U=Y=M/L^2$, $N=U/2$, $R=yL$, $G=e^z$ for $z=R^2N^2$, and
  $$
   b=\int_0^1 e^{zu^2}\,du,\qquad
   J=2N^2\int_0^1 u^2 e^{zu^2}\,du,\qquad d=RJ .
  $$
  The degree-eleven series with upper tail $2 z^{12}/12!$ bounds these quantities since $0\le z<1/8$. The test checks all ten fields at both faces and the center of each cell and both nominal forcing bounds at zero guard.
- **Signed Jacobian.** Five synthetic eight-cell sets generate 180 triangular blocks and 720 nonnegative entries. They mix signs and use both constant and interval-valued densities. The exact interval calculation recomputes both integrals for each pair $(i,j)$ directly by summing over all $k=j,\ldots,i$. The source and target cells use lengths $[0,\Delta]$, once if coincident. Intermediate cells contribute full lengths. This calculation has no mutable integral histories. It computes each signed variation independently, including the $[0,1/2]$ mass factor at the first target cell, and takes absolute bounds only on the final rows. The native bounds must dominate the rational ones and have excess at most $10^{-12}(1+\text{reference})$ to guard against a vacuous pass. A separate first-cell test isolates the point contribution from the central density and checks that the two scalar point terms are both charged when their cells coincide. These boxes exercise the operator algebra and need not correspond to a physical solution.
- **Transport.** With a positive test matrix and overlapping closed origin sets, the driver takes the returned trial as a proposed simultaneous supersolution. It checks the matrix products, both maxima over labels, all accepted cell bounds against the same trial, terminal bounds, peak and endpoint update in exact arithmetic. The update checks the damping against the separate degree-20/21 bounds. The case must require more than one trial.

The tests are partial checks of the executable. General inclusion depends on the analytical bounds, the directed-rounding and compiler assumptions, and successful comparison on every production cell.
