# Positive continuum budgets and comparison inputs

[The independent budget reader](audit_transfer_caps.py) uses the standard
library and [the rational chart schedule](audit_node_schedule.py).
The budgets are the right sides of the inequalities. Their original
estimation method need not be accurate for the new proof to work.
The transfer checker must prove that each suffices and that the numerical
transport is charged for the same amount.

## Decoding a budget

All 67,944 entries in the raw price tables, including unused rows and
diagnostics, are positive normal floating literals. For the exact decimal
rational \(x=a/b\), the difference in numerator and denominator bit counts
determines \(e=\lfloor\log_2 x\rfloor\) up to a possible decrement checked by
integer comparison. Divide \(2^{52-e}a\) by \(b\), shifting the denominator
when the exponent is negative. Round the quotient to the nearest integer,
breaking midpoint ties toward the even integer. Multiplying this by
\(2^{e-52}\) gives the exact dyadic allowance. This includes a carry into
the next binade. The verifier checks agreement with the JSON binary64
conversion for every such token. Treating a printed decimal as the
allowance itself could overstate what the comparison pays.

## Chart to solver mapping

* The 129 cut rows come from the same file pinned by
  [wide cut](../../../plan/centre_cone/bondi_stage4_wide_cut.py).
  [Scaled cut](../../../plan/centre_cone/bondi_stage4_scaled_cut_transport.py)
  substitutes its launch arrays at entry and replaces the first three
  scalar residual and jump entries with separately paid constant and slope
  terms. Those replacements require additional checks.
* The [prefix solver](../../../plan/centre_cone/bondi_stage4_wide_transport.py)
  reads 272 files for each of three groups in slab-major order. The first
  240 slab rows in each group supply the seven residuals and two jumps.
  Two more entries per row are diagnostics. All 816 files contribute to the
  input commitment. The 25 raw templates also match the separate aggregate
  digest checked at launch.
* For each of the 47 [clock groups](../../../plan/centre_cone/bondi_stage4_clock_transport.py),
  the reader compares the original table bytes against the corresponding
  copy in the pinned cover. The transport references hash these original
  bytes in coarse then fine order. The signed transport settings fix the
  bin count \(B\). For \(n\) patches, \(n\mid B\), bin \(i\) lies in
  patch \(p=\lfloor ni/B\rfloor\). Up to the split at \(s\) it uses
  coarse row \(j<s\). Thereafter it uses fine row
  \(p(N-s)+(j-s)\) for \(s\le j<N\). All replicated rows must agree
  on the same chart. The 5,591 coarse rows include 416 superseded rows
  whose replacements contribute 832 active fine rows. The 240 bins
  therefore use **6,007 distinct clock charts**.
* The first five columns must be strictly below the comparison's
  algebraic defect threshold. This is \(2^{-19}\) on the cut and prefix.
  For each suffix bin this threshold doubles until it strictly exceeds
  the maximum across the bin's entire active path. The largest resulting
  threshold is \(2^{-15}\). Superseded rows play no role in this maximum.

In the full call, the active packet hash map joins the tables to their
actual integer proposals. The prefix commitment additionally uses the
unused tail packets. Omitting the map gives only a table inspection.
The verifier checks the original transport envelope bytes, shapes and
maxima against the pinned cover. This establishes identity of the budget
tables at the interface to the [comparison checks](kernels.py). Proving
the enclosures and the propagation of the errors remains the responsibility
of those checks.
