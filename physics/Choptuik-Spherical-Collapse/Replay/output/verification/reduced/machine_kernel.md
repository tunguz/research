# Machine arithmetic probes

The [driver](machine_kernel.py) compiles the [probe](machine_kernel.cpp)
with the actual signed, dual signed and null C++ sources. The saved
[machine report](machine_kernel.json) records the Clang version,
architecture, Python and NumPy versions, program digests, flags and
counts. These are finite checks on one machine. The arithmetic model still
requires strict IEEE binary64 rounding, gradual underflow, masked traps,
the selected compiler flags, and valid finite input domains.

## Native checks

Each of the three translation units runs at optimization levels 0, 2
and 3 with rounding access enabled, fast math disabled and contraction
off. The probes change the floating-point environment inside a saved
environment and restore it before returning to Python.

* Each build checks 5280 individual scalar results. The inputs include
  ties on each side of a representable power of two, subnormals,
  division, subtraction and a product plus a separate addition whose
  result would change under fused evaluation. The oracle rounds exact
  rational results to nearest with ties to even, then steps to an
  adjacent value if needed for upward, downward or toward-zero rounding.
  It charges the intermediate rounding in the two-operation expression.
  Numeric equality here identifies the two signed zeros.
* Each mode explicitly raises invalid, divide-by-zero, overflow with
  inexact, underflow with inexact, and isolated inexact flags. An exact
  sum of the two smallest positive subnormals and inexact half-minimum
  products of both signs test gradual underflow.
* For 4356 ordered interval pairs each build evaluates addition,
  subtraction, multiplication, the scalar \(-2\), partial integrals and
  positive reciprocals. Every endpoint must enclose the exact rational
  answer. For the dual product add the product of the two half-widths.
  For a dual reciprocal on \([l,h]\) subtract
  \((h-l)^2/(4l^3)\) from the ordinary lower bound. The reciprocal probe
  substitutes 1 whenever \(l<2^{-100}\), avoiding unbounded derivative
  results near zero. The null build additionally tests lapse values
  against Arb at 1280 bits. This precision distinguishes the exponential
  of the smallest subnormal from 1. The exact value at zero may equal
  either endpoint.
* The actual entry points are called with each incoming rounding mode
  and a previously set divide-by-zero flag. Compare valid output arrays
  across all modes and optimization levels. Probe invalid dimensions
  as well. The null call also checks an inadmissible lapse, a zero time
  step and an overflowing slope, verifying the reported error codes and
  the restored environment after every path.

**The environment contracts differ.** The signed derivative restores
the caller's rounding mode. On this machine all successful signed and
dual calls also set additional sticky flags. Any caller needing intact
flags must save the environment separately. The null kernel restores
both mode and flags on the tested paths. This distinction is compatible
with the signed arithmetic proof, which requires finite outputs and
legal inputs independently of sticky flags. A successful signed return
code alone does not guarantee these conditions.

## Python checks

The production [Box operations](../../../plan/centre_cone/bondi_stage4_null_box.py)
run in the normal nearest environment. The driver uses binary64 arrays
of lengths 4356, 127, 7 and 1 and rechecks all 31437 enclosures against
the same exact endpoints, including squares through zero and both
endpoints of the exponential. Nonpositive reciprocal domains and
arguments just outside \([-8,8]\) must be rejected. This exercises
elementary operations. Matrix summation, long prefixes and interpolation
still require their own error bounds.

The [tests](../../../tests/test_reduced_machine_kernel.py) include
deliberately reversed multiplication, an omitted dual remainder, an
unrounded NumPy upper endpoint and failure to separate a subnormal
exponential. The [independent null calculation](null_kernel.md) also
checks the full terminal problem in two arithmetic modes.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -B output/verification/reduced/machine_kernel.py --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_machine_kernel.py
~~~
