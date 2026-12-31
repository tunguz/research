# Verification record for the December 2026 draft

The checks ran on 64-bit macOS (arm64), Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0, NumPy 2.5.5, Apple Clang 21.0.0 and Singular 4.4.1.

- The certificate run passed all seven weight-32 products, all 35 matrix comparisons, the altered-cofactor control, the five secondary containments, all five Singular charts and the downstream computations. The zero-locus test includes the 27th powers of all eleven displayed generators.
- A separate regeneration through order 34 agreed coefficient by coefficient with all 3,239,727 integer entries in the walk archive. This comparison took about five minutes and used about 31.6 GB of peak resident memory.
- The adaptive open-box enumeration and square-lattice control passed through order 28. All 14 even coefficients from orders 2 through 28 matched [Arisue and Fujiwara, Table I](https://arxiv.org/pdf/hep-lat/0209002#page=3) exactly, including `f_28 = 525549581866326/7`. The enumeration ran separately from the other checks.
- The quotient-graph calculation gave 111402 for the degree-ten logarithmic derivative coefficient, confirming the zero residue needed at order 30.
- Both exceptional-point calculations gave the same seven rows through order 72. Both shared-eigenvalue charts passed. The moment checks passed at powers 3, 9, 27 and 81. The proof for arbitrarily large powers is in Section 12.
- The rational solve selected 1,567 rows and columns. After clearing a 4,476-bit common denominator, all 1,820 integer coordinates agreed. A further direct check used the exported 1,495 nonzero cofactor terms.
- After adding the independent integer-product checker and the pressure-table digest, the fast suite passed from a fresh archive extraction. No input to the five Singular charts or 35 matrix checks changed.

The checks test the finite computations. They cannot certify the infinite-order deductions or replace mathematical peer review.


## Adaptive transfer checks

- The packed implementation agreed with the independent dense integer reference in 68 small-box comparisons through order 20, including one and two workers on a 4 × 4 × 4 box. The same comparisons passed under AddressSanitizer and UndefinedBehaviorSanitizer.
- The complete pressure enumeration through order 26 matched the supplied coefficients and the square-lattice control. On the largest box at this order (5 × 5 × 6), both C++ implementations returned identical counts. With three workers the previous peak resident set was 1,881,538,560 bytes and the packed peak was 980,025,344 bytes.
- On 31 December 2026, `python -B boxes/check.py --order 28 --jobs 12` took 59.34 seconds including compilation. The [largest arrays](boxes/README.md) required 29,866,679,172 bytes. macOS `/usr/bin/time -l` reported a maximum resident set of 29,869,490,176 bytes (27.818 GiB). The largest sum of resident sets sampled across the process tree at roughly half-second intervals was 29,897,867,264 bytes (27.845 GiB) on the 5 × 6 × 6 box.
