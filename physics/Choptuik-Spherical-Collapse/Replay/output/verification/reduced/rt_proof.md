# Independent verification of the RT background

**16 December 2026. Computer-assisted proof, unrefereed.**
[Checker](rt_proof.py) · [Result](rt_proof.json) ·
[Input provenance](../inputs/rt/README.md) · [Interface tests](../../../tests/test_reduced_rt_proof.py)

## Result

Take the two dyadic reference pairs of [Reiterer and Trubowitz,
*Choptuik's critical spacetime exists*](https://arxiv.org/abs/1203.3766v1).
Write \((\mu_{AB},\omega_{AB})\) for the refined pair. In the RT gauge
and parity class there is a solution of the full periodic equations with
\[
 s=|\mu-\mu_{AB}|+
 \sum_{i=1}^4\sum_{m,n\ge0}c_mc_n
 (65/64)^m(5/4)^n
 \big(|\Re e_{i,mn}|+|\Im e_{i,mn}|\big)
 <2^{-279}<2^{-277},
 \qquad e=\omega-\omega_{AB},\quad c_j=2-1_{j=0}.
\]
It is unique in the closed **joint** ball \(s\le 2^{-277}\) for these
selected equations and gauge. This says nothing about more distant
solutions. In particular each separate field error and the scalar error
satisfy the stated RT allowance.

The [geometric proof](rt_geometry.md) yields the spacetime in the
**Main result** of §1 of the paper, with a regular reflected center and
an analytic extension across the critical cone. In the paper's null
coordinates its open wedge is
\(u_+<0,\ u_+<u_-<-u_+/81\). The metric and scalar satisfy
\(\operatorname{Ric}_g=2\,d\phi\otimes d\phi\) and \(\Box_g\phi=0\).
Simultaneous scaling by \(e^{-2\pi\mu}\) sends \(g\) to \(e^{-2K}g\)
and \(\phi\) to \(-\phi\). Scalar curvature is nonzero somewhere and
unbounded along an echo sequence. The [geometry record](rt_geometry.json)
encloses \(\mu\) near \(0.16830707896345\), \(K\) near
\(1.72272620111391\), and the scalar echo period \(2K\) near
\(3.44545240222782\). The reference contribution to \(K\) has joint
correction at most \(2\pi\,2^{-277}<10^{-82}\).

## What was independently verified

The published ancillary inverse files contain scalar summaries for
654,375 and 280,125 columns. They omit the vectors needed to check the
products. The [historical audit](rt_contraction.md#5-alternative-using-the-original-rt-blocks)
reproduces their scalar consequences separately. The following argument
never calls that audit or accepts the original inverse estimates.

1. [Exact polynomial residual](rt_residual.md). Parse the two references
   as integers with power-of-two denominators. Compute the selected
   quadratic residual on its entire support using 43 prime moduli.
   The transform sizes avoid aliasing. An independent coefficient bound
   gives a unique signed lift. Add the linear terms exactly and sum
   absolute weighted coefficients. The upper bounds are
   \(15312135\,2^{-320}\) for the residual, \(94\,2^{-32}\) for the
   field difference between references and \(43\,2^{-40}\) for the
   absolute scalar difference.
2. [Finite inverse](rt_inverse.md). Linearize at the coarse reference
   and use the **whole** preconditioned linearization \(U\). Propose
   a square inverse on a smaller input block. Check the right inverse
   defect on all output rows, including rows outside the block. A
   guarded integer recurrence encloses the matrix. The scalar column
   uses complex balls. All products against the rounded candidate are
   summed as signed integers.
3. [Exterior estimate](rt_exterior.md). On every remaining input the
   candidate acts as identity. Enclose translated columns on boxes of
   frequencies, including the axes, and use analytic estimates for both
   the infinite complement and the omitted division tail. The low and
   high bounds use exactly the same component weights. Because the
   underlying norm is a real coefficient 1-norm, they combine by maximum.
4. [Full inverse and contraction](rt_contraction.md#2-full-right-inverse-criterion).
   The strict right inverse defect implies invertibility using the
   finite square block of the candidate. Apply the resulting operator
   bounds at the refined reference, accounting for both differences
   from the coarse pair. This proves existence before using the
   constraint identities.
5. [Constraints and geometry](rt_geometry.md). A symbolic Bianchi
   identity makes the two remaining residuals solve the homogeneous
   sharp equations. The sharp inverse estimate persists after a strict
   loss of analytic width, making the residuals legitimate elements
   of its domain. Their vanishing implies the full system. A radial
   ODE then gives frame positivity. Closed one-forms, the checked Ricci
   and wave identities, parity, and the nonzero primitive mode give
   the geometric conclusion.

## Numerical inequalities

All values below are rounded outward. The [exact rational
calculation](rt_proof.py) uses the integers and upper bounds of the
component records. Low counts are real coordinates. High counts refer
to the part inside \(m<1600,n<4800\). The high bounds also include
infinitely many inputs outside it.

| Quantity | Primary | Sharp |
|---|---:|---:|
| Low columns | 34,887 | 2,925 |
| All low-block output rows | 93,297 | 17,355 |
| Remaining columns in the finite rectangle | 26,833,113 | 11,509,875 |
| Low defect | .457810 | .513382 |
| High defect | .929698 | .874624 |
| Full inverse norm in the original weights | 4772.167 | 104.111 |

At \(R=2^{-277}\), the fixed point map takes the closed ball into the
ball of radius \(.168178R\), with Lipschitz constant below \(.026953\).
In the notation of [the primary fixed point](rt_contraction.md#3-primary-fixed-point)
its fixed point satisfies
\[
 s\le S_1+S_{23}s+\tfrac12 S_{45}s^2,\qquad
 \frac{s}{R}\le\frac{S_1/R}{1-S_{23}-S_{45}R/2}
 <0.145137<\tfrac14 .
\]
The sharp defect including the change to the true solution is below
\(.874639\) at the endpoint. Reducing both exponential bases by the
factor \(24866555/24866556\) gives a bound below \(.937319\) by
[interpolation](rt_contraction.md#4-sharp-system-with-a-strict-loss-of-width).
This loss is only for the constraint residual. The fixed point and
its displayed correction retain the endpoint weights.

## Replay

Run at the repository root. The recorded environment had Python 3.12.16,
NumPy 2.5.5, SciPy 1.18.1, python-flint 0.9.0, SymPy 1.14.0 and clang++
on arm64 macOS. The full inverse needs tens of GB of RAM. Allow 64 GB
available and several GB of temporary disk. The proof uses only the
two [reference files](../inputs/rt/README.md) as numerical inputs.
If a local unpacked refined file exists it must have the identical
SHA-256. The checked-in XZ copy suffices on its own.

~~~sh
.venv/bin/python -B output/verification/reduced/rt_proof.py
.venv/bin/python -B output/verification/reduced/rt_proof.py --inputs --workers 8
.venv/bin/python -B output/verification/reduced/rt_proof.py --rebuild --workers 28 --handoff
RT_RESIDUAL_LIVE=8 .venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_rt*.py
~~~

* The default authenticates the result, checks its constituent digests
  and common conventions and recomputes the scalar inequalities. It
  trusts the pinned numerical summaries.
* The second command recomputes the residual, exterior and geometry.
  It uses the saved finite inverse summary and requires the assembled
  result to agree with the saved proof.
* **Use the third command for independent numerical verification.**
  The rebuild requires no earlier success record or inverse proposals.
  A different numerical factorization may propose different vectors.
  The live calculation must satisfy all the inequalities on its own.
  The optional final handoff authenticates the previous
  [source comparison](source_proof.md) and checks containment of the
  regenerated scalar, duration, optical factor and derived return
  factor in its phase inputs. Omit that flag to run Stage 1 alone.
* The tests include independent small polynomial calculations,
  full-row projections, unscaled complex-ball columns, a Python
  integer product check, symbolic identities and deliberately broken
  interfaces. They do not replace the large inverse rebuild.

## Scope and trust

This proof uses the paper's equations and dyadic reference data.
The original RT executable, supercomputer runs and scalar inverse
logs are unnecessary for the proof. The new numerical code assumes
the integer, floating point storage, compiler, memory layout, Arb
enclosure and symbolic polynomial semantics detailed in the component
notes. An inaccurate floating point inverse can cause the test to
fail. Its accuracy is never assumed. This is a mathematical argument
with executable checks, without formal verification of the programs
or libraries.

The proof supplies the background and weighted radius used by the
[reduced proof](README.md). It does not establish that this solution
is the unique critical solution of gravitational collapse, or settle
the perturbation, graph, global threshold or mass-law questions.
