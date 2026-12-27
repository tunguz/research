# Polynomial residuals on the whole preceding negative return

[Checker](negative_cut.py) · [Cost ledger](negative_cut.json) ·
[Tests](../../../tests/test_reduced_negative_cut.py) · [Transfer](negative_family.md)

This calculation supplies the input inequalities for all 516 strips
of the signed negative cut, including the recurring earlier history.
It uses the integer proposals under the negative labels in
~~~text
tmp/stage4-late/{0,-453000000,...,-3624000000}/0/
~~~
and the price table in tmp/stage4-negative/cut.json.
The nine signed nodes have \(t_i=-.0003624\,i/8\). In the variable
\(x=2|t|/.0003624-1\) these are still the increasing nodes
\(-1+i/4\). The transport speed is one and the duration of each
of 129 slabs is \(1/250\). Every estimate includes both endpoints
in all three variables.

The [integer lifting and interpolation estimates](ray_residual.md)
are independent of the sign of the parameter. Here we recompute all
1,161 nodal residual vectors and all face differences from the
decompressed seven-field polynomials. At slab zero the initial
reference has \(L=1\) and wave \(P+t_i W+t_i^2 Q_2\). For the
ordinary table \(W\) is the raw areal mode. For the scaled launch it
is the refined dyadic polynomial. In particular it is the **linear**
term that changes sign, and no negation of the base or quadratic
coefficient occurs. For the next slab use the previous right polynomial
face at the same node. The checker verifies each shared face digest and
also reconstructs the original node-major commitment including the nine
reflected targets.

For each of the seven equations use the maximum of the nodal prices
times the Lebesgue bound, then add the sum of absolute majorants
of powers \(j\ge9\) times their interpolation errors. These follow
by applying the interpolation remainder to each monomial. The two
face differences are already of degree at most eight. All 1,161
whole-slab prices divided by the corresponding binary64 allowances
are at most .914643552, rounded up.

The first three momentum evolution prices and first two internal
momentum jumps need a second check. Put \(s=(x+1)/2\).
Keep node zero and the high-power remainder in the constant price.
For nodes \(i>0\), divide each cardinal function by \(s\) and
multiply by \(i/8\). The resulting degree-seven polynomials are
cardinal on the eight nonzero nodes, with Lebesgue bound 255.
This charges \(255\max_{i>0}8v_i/i\) to the coefficient of \(s\).
The maximum price fraction in these comparisons is .996093750.

For the refined launch, divide the exact mismatch minus its value
at zero by \(s\) before taking norms. The [launch checker](ray_start.py)
now admits both orientations. It uses the exact recurrence with
a rounding allowance on 65,536 radial cells for the constant
polynomial of the quotient. Higher powers are charged absolutely.
Group the cells in sixteens and compare both fields, constant and
quotient, against all 4,096 initial origin prices. The two constant
prices round up to one at the saved precision of \(10^{-15}\).
The actual checks are non-strict rational inequalities. All launch
and divided allowances are bound by a common digest to the
[transport that consumes them](negative_family_sweep.py).

Run from the repository root to reconstruct the products and compare
against the saved ledger.

~~~sh
.venv/bin/python -B output/verification/reduced/negative_cut.py --workers 6
~~~

As on the positive side, the exact computation shares FLINT, the
proposal format, and the lifting routines. A short inspection authenticates
the ledger and checks the counts and ceilings. Reconstructing the
inequalities themselves requires the proposal trees.
