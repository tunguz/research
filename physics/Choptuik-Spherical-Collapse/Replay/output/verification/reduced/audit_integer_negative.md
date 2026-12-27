# Negative nodal products and phase extension

[Schedule and checker](audit_integer_negative.py) · [Integer producer](audit_integer.py) ·
[Continuous extension](audit_transfer.md) · [Tests](../../../tests/test_reduced_audit_integer_negative.py)

The same seven polynomial inequalities apply on both sides of the
family. The negative branch has a separate atlas, proposal identities,
launch direction and comparison budgets. This check uses the negative
prices from the new integer producer. It does not use the residual
ratios of the earlier negative calculations.

| Segment | Charts | Nodes | Inverse base step | Speed |
|---|---:|---:|---:|---:|
| Reflected cut | 129 | 1,161 | 250 | 1 |
| Shared prefix | 120 | 1,080 | 500 | 1 |
| First three suffixes | 960 | 8,640 | 500 | 4 |
| Next two suffixes | 550 | 4,950 | 500 | 4 |
| Last nine suffixes | 2,070 | 18,630 | 500 | 4 |
| **Total** | **3,829** | **34,461** | | |

The 241,227 nodal bounds give 34,461 ordinary comparisons after transfer,
including both incoming jumps on every chart. The first three cut slabs
also use 12 separated scalar entries. The refined launch uses four
arrays of 4,096 charges.

## Identity of the inputs

The checker reads the 16 original raw budget tables, including the
cut. It verifies their bytes against the [comparison archive](../../../plan/centre_cone/results/bondi_stage4_negative_cover.json.gz)
and checks each suffix's [transport](../../../plan/centre_cone/bondi_stage4_negative_transport.py)
references to the prefix and local table. The first five charges must be
strictly below \(2^{-19}\) on the cut and prefix, \(2^{-14}\) on the
suffixes. The exact binary64 values are recovered using the
[integer rounding check](audit_transfer_caps.md).

The cut and prefix use \(u_i=-453000000i/10^{13}\) for \(i=0,\ldots,8\).
The group nodes use eighths of their intervals in the magnitude
coordinate \(x=-u/(151/10^7)\). Read each record in atlas order and
transpose the packet hashes from time-major to node-major order to
recover the input commitments. These include the cut templates on the
first two segments and the tuple of prefix length, group interval,
speed and step count on every suffix. Read the raw proposal arrays
again, validate dimensions, integer entries and hashes, and check
the exact linear \(K\) mass and the metric's axis charge as in the
[positive input check](audit_integer_join.md).

## Face matching and phase prices

On the cut the ordinary reference is the polynomial
\(w_*+uW(N_1)+u^2W(N_2)\), with the original linear profile. The actual
scaled comparison uses the refined linear profile. Substitution of the
negative amplitude reverses only the linear contribution. The prefix
uses the reflected physical templates stored in the nine cut files. The
geometric change to the templates is a separate [family estimate](negative_family.md).

After \(120/500=6/25\) units of prefix time, switch from the parent
interval \([0,24]\) to 14 intervals whose edges begin with
\(15/64,5/16,3/8\), followed by the pairs \(a,3a/2\) for
\(a=1/2,1,2,4,8,16\). For a child \([l,r]\) the parent node index
of child node \(i\) is \((8l+i(r-l))/24\). Evaluate the parent face at
these rational indices with the [verified polynomial restriction](audit_transfer_math.py).
Other internal restarts take the same nine phase points. Incoming and
outgoing time traces use alternating and ordinary time sums respectively.
Their difference has phase degree at most eight.

Use the [phase constants](audit_transfer_constants.md), exact nonlinear
coefficient majorants, and integrated constraints of the
[continuum calculation](audit_transfer.md). All speeds are constant
within a chart, hence the order-nine contribution from speed times
linear transport vanishes. Divide only the two evolution bounds by
the speed, after adding the full alias charge. For the first three
scalar rows use the separate left endpoint and eight nonzero nodal
prices, keeping the entire alias term in the constant channel. Pay the
two internal scalar jumps in the same way with zero alias component.

The [archived allowances](audit_integer_data/negative.bin.gz) contain
only the right-hand sides of the refined launch and early comparisons.
They use the binary layout described in the [launch note](audit_transfer_launch.md).
The checker matches the consumer's digest in [the transport record](negative_family.gz)
and checks that record's complete cut proposal history. It bounds
the normalized quotient by the same exact endpoint and curvature
argument as for the positive launch. The optional [exporter](audit_integer_export.py)
uses the original driver only to create a missing snapshot. The
negative product and extension checks require no FLINT arithmetic.

## Reproduction

After generating the nodal stream in a new output directory, run the
following from the repository root with the directory variable set to
that output.

~~~sh
.venv/bin/python -B -S output/verification/reduced/audit_integer_negative.py "$out/negative.ndjson" --workers 12
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit_integer_negative.py
~~~

The extension alone assumes the newly supplied nodal prices have been
proved by the producer. It cannot establish nonlinear products from
arbitrary supplied numerators. Propagation and the terminal weak-field
inequalities remain separate [negative core checks](negative_core.md).
