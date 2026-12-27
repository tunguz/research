# Stage 4 serialization audit

The [run](results.json) passed on little-endian arm64, Apple clang 21 and
CPython 3.12.16. With python-flint and Clang installed, run from the root.

```sh
.venv/bin/python -B review/interval-independent/serialization/audit.py
```

**Preserve binary64 when reading the short decimals.** For 23,468 of
28,256 floating-point tokens in [leaves.json](../../escape-independent/trapping/leaves.json)
and [paths.json](../../escape-independent/flow/paths.json), treating the
printed digits as exact rationals changes the value. Of these, 11,869
round below and 11,599 above the stored binary64 value. These counts include
diagnostics. They show why either direction can move a bound inward.
The active readers recover binary64 before exact arithmetic, or in
[terminal.bind](../../trapping-independent/terminal.py) bracket the decimal
between adjacent binary64 numbers. The checks found no discrepancy.

The [audit](audit.py) derives adjacent dyadics and ties-to-even nearest
values by integer division. It separately decodes binary64 sign, exponent
and fraction bits. It checks every short token against both interpretations
used by the readers. The 37,005 quoted numeric fields of the five retained
flow reports are exact decimal encodings of dyadics, excluding subdivision
counts and analytic radius and offset parameters. The 47,664 hexadecimal
endpoints of the two newer trapping streams agree with direct base-16
integer parsing and the production parser.

The runner exercises the actual signed bracketing, positive upward
conversion, packing, exact decimal expansion and directed negative-side
summary routines on 233 rational inputs, including launch budgets,
subnormal transitions, half ties and maximal finite values. Time boxes
are tested at five subdivisions. A [C++ probe](print.cpp) repeats the
17-significant-digit nearest and hexadecimal stream formats on 113,857
binary64 inputs, checking bitwise reconstruction including signed zeros.
These are tests of retained data and current formatting behavior. Original
pre-print values and unavailable intermediate negative-side binary streams
are outside the check. The test assumes CPython integer arithmetic, the
native stream library, compiler and host ABI.
