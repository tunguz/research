# Finite curvature tests on nonconstant shots

**Exploratory calculation.** Among 1,788 numerical shots, 469 meet
the initial jet inequalities in [the projected direction
test](bend_normal.md). All 469 have estimated normal angle cosine
\(\mu>0.9408\). None has the additional required angle \(0<\mu<.74\).
A separate radial computation compares curvature on 40 of these
shots at two late cuts, and tests an earlier upper bound at cuts
from \(x=10\) to \(10^5\).

The bound in §1 applies with rigorous inputs. All numerical values
in this note use floating-point trajectories. The check neither
proves that these particular initial data are stable nor excludes
any complete region. The sampled shots are inside the **jet bounds**
of the witness test and outside its putative angular cone according
to both numerical methods. A separate
[interval proof](finite_transport.md#5-additional-rectangles-in-34-tiles)
certifies small rectangles in all 34 represented tiles. Its centers
can differ from the numerical seeds here.

## 1. Bounding every tangent at one cut

Use \(y=(2\log g,P,D)\) and the [canonical chart and derivative
bounds](finite_tail.md#1-test-at-a-finite-cut). At a cut satisfying
the entry hypotheses, let \(p\) and \(V=(R,E,Z,\lambda)\) denote
the canonical cut functions with frozen chart parameters. Put
\(\mathcal F=p-\mathcal P(V)\), where \(\mathcal P\) is the
stable graph. Write \(\mathsf G,\mathsf H\) for the bounds on its
first and second derivatives. For an arbitrary variation in the
four components of \(V\), these are nondecreasing in the absolute
\(R,\lambda\) components and the norm of the \((E,Z)\) components.
That norm at the base point is
\[
 S(e,z)=\sqrt{(6-8m)e^2+z^2+dR e z},\qquad d=\sqrt{3m-1}.
\]
Given only absolute bounds \(a,b\) on the two components, one
may use \(\sqrt{(6-8m)a^2+b^2+|dR|ab}\). This convention extends
\(\mathsf G,\mathsf H\) to nonnegative component bounds.

Let \(l=\nabla p,\ n_0=l/|l|,\ \Pi=I-n_0 n_0^t\). The following
test requires \(l\ne0\). For a scalar cut function \(f\) write
\(b_f=|\Pi\nabla f|\) and \(b_V=(b_R,b_E,b_Z,b_\lambda)\). Put
\[
 \alpha=\min\left(1,
  \frac{\mathsf G(b_V)}{|l|-\mathsf G(V_{n_0})}\right)
\]
when the denominator is positive. Otherwise take \(\alpha=1\).
For **every** unit tangent \(\xi\) one has
\[
                 |n_0\cdot\xi|\le\alpha .
\]
Indeed \(l\cdot\xi=d\mathcal P(V_\xi)\), and
\(V_\xi=V_{\Pi\xi}+(n_0\cdot\xi)V_{n_0}\). Apply the linear
bound to the two summands separately and absorb the second one.

For a scalar \(f\), with \(M_f\) its Hessian in \(y\), define
\[
 \begin{aligned}
 L_f&=\min(|\nabla f|,b_f+\alpha|n_0\cdot\nabla f|),\\
 B_f&=\min\left(\|M_f\|,
     \|\Pi M_f\Pi\|+2\alpha|\Pi M_fn_0|
                    +\alpha^2|n_0^t M_fn_0|\right).
 \end{aligned}
\]
The matrix norms are Euclidean operator norms. Decomposing \(\xi\)
as above gives \(|f_\xi|\le L_f,\ |f_{\xi\xi}|\le B_f\). With
\(L_V,B_V\) formed componentwise and a positive lower bound
\(D_*\le|\nabla\mathcal F|\) from the canonical test, we obtain
\[
 \boxed{\displaystyle
 \sup_{|\xi|=1,\ \xi\ \mathrm{tangent}}
     |\mathrm{II}(\xi,\xi)|
 \le \frac{B_p+\mathsf G(B_V)+\mathsf H(L_V)}{D_*}.}
\]
This follows by the second derivative chain rule. No approximate
tangent or unknown graph derivative is needed to use this version.
In a validated calculation all norms and projections must be
enclosed, including uncertainty in \(n_0\).

## 2. Sampling and numerical tests

The [driver](finite_probe.py) starts from the [earlier
shooting code](halfline_search.md) on twelve upper-root values
from .3355 to .49 and \(c\) spaced by .01 from \(-.50\) through
\(.99\), omitting zero. It uses the second resolution of that solver
at its final sample time and transforms the normal covector into
\(y\) coordinates. The grid is finite and the screening ignores
the unknown exact errors of the seed solver.

We retain the minimum estimated \(\mu\) from each of the 34
[polynomial tiles](core_graph.md#1-locating-the-candidate-set)
represented in the screened grid, and both extrema of each of
\(m,c,g,P,D,S,D-f_{ij},\mu\), removing duplicates. This gives
40 distinct examples. The [table](finite_probe.csv) includes
the seed labels, adjusted initial data and the diagnostic outputs.

The [radial solver](finite_probe.cpp) keeps \(g,P\) fixed and
adjusts \(D\) by Newton iteration for the approximate terminal
condition \(\dot U_{\rm act}=0\) at four times the test radius,
after an intermediate solve at \(x=10^8\). This is a surrogate
boundary condition. The implementation uses the double-double
arithmetic of the original census, a regular Taylor expansion to
\(x=1/16\), and the [radial system](bend_radial.md#1-changing-coordinates-in-the-adjoint-formula)
thereafter. Rescaling locally by the frozen \(\sqrt Q\) keeps the
Taylor coefficients in range. Forward differentiation transports
the first variations and the quadratic forcing for the chosen
directions on straight lines in \(y\). The second derivative of
\(g\) contributes \(g\xi_0^2/4\).

For the late test, apply the action map at fixed radial cut and
reset time to \(T=x/(2(1-m))\). The normal estimate is the
normalized gradient of \(\dot U_{\rm act}\). Project the negative
shooting direction onto its null plane and normalize to get the
nominal \(\xi\). Estimate \(k\) by
\(-(\dot U_{\rm act})_{\xi\xi}/|\nabla\dot U_{\rm act}|\), then
evaluate the [signed enclosure formula](bend_tail.md#6-a-signed-bound-without-a-denominator-estimate)
at the point data including the second flux correction \(2NH'\).
These numbers omit the errors in the trajectory, root, tangent and
transport. The interval formula alone does not account for them.

| Test radius \(x\) | Taylor degree | Estimated \(k\) range | Largest upper endpoint |
|---|---:|---:|---:|
| \(4\cdot10^{12}\) | 38 | .18019 to 2.14560 | 2.14881 |
| \(10^{13}\) | 50 | .18019 to 2.14560 | 2.14763 |

For the early test take the finer adjusted initial data and inspect
\(x=10^j\), \(j=0,\ldots,6\). The chart is frozen at the upper
root for the adjusted \(K\). Round the measured \(S(E,Z)\) up to
one of .001, .005, .01, .025, .05 or .10 when selecting the
canonical budget. For the Hessians use the three coordinate
directions and their three pairwise sums, then recover the mixed
entries by polarization. An extra pass uses the nominal projected
direction directly for comparison.

| First sampled \(x\) | Canonical entry | Lower estimate of \(\mu\) exceeds .84 |
|---:|---:|---:|
| 10 | 10 | 7 |
| 100 | 19 | 14 |
| 1,000 | 5 | 10 |
| 10,000 | 5 | 4 |
| 100,000 | 1 | 5 |

At first entry on each shot, the largest of the 40 estimates
from §1 was **34.766** rounded up. On the nominal direction alone
the largest was **15.846** rounded up. These generous margins
are a reason to try interval propagation at the earlier cuts.

We also evaluated the first derivative alone. For \(X=(0,1,2(1-g))\)
and standard basis \(e_i\), we used
\[
 \frac{p_X-\mathsf G(V_X)}
 {|X|\sqrt{\sum_i(|p_i|+\mathsf G(V_i))^2}}
\]
as a lower estimate for \(\mu\) whenever the numerator was positive.
At first entry the largest ratio \(\mathsf G(V_X)/p_X\) was below
.362. Thus this first-order test, if validated for all trajectories,
would suffice even where the angle estimate is inconclusive.

## 3. Replay

Run from the problem directory with Python, NumPy, SciPy and
a C++17 compiler available as `clang++`.

~~~sh
python3 -B research/detached/general/finite_probe.py
python3 -B research/detached/general/finite_probe.py --resample --jobs 2
~~~

The first command uses the 40 saved starting guesses and reruns
the radial computation. The second regenerates the initial grid.
Use `--save FILE` for a fresh table. Counts may depend on numerical
resolution or platform. Neither command performs interval integration.
The two late resolutions share code and seed guesses. Their close
agreement is an internal consistency check, with no claim of
independent or rigorous error control.
