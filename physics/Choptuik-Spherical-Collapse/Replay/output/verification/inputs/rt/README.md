# RT reference inputs

The [independent existence proof](../../reduced/rt_proof.md) uses two
dyadic tables from the [arXiv v1 source archive](https://arxiv.org/src/1203.3766v1)
of [Reiterer and Trubowitz](https://arxiv.org/abs/1203.3766v1). The archive
retrieved for verification had SHA-256
'3001c85ab701b60262aa1de7e2f2511e6780d3d7f27cdbcfa9429994423e4295'.

| Repository file | Original archive member | SHA-256 of original bytes |
|---|---|---|
| RefA.dat | anc/sourcecode/RefA.dat | 5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b |
| RefAplusB.dat.xz | anc/RefAplusB.dat | db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9 |

The refined input uses lossless XZ compression. Its 129,115,501
decompressed bytes match the archive. The cold replay checks the
compressed file, extracts inside the run directory and checks the
original bytes. The RT proof can read it directly. The coarse table
uses 41 by 101 modes, the refined table 450 by 1350.

The [historical scalar audit](../../reduced/rt_contraction.md) separately
uses compressed copies of anc/INV_0_0_250_750.dat and
anc/SHARP_INV_0_0_250_750.dat stored next to its checker. These omit
the underlying vectors. The new proof constructs its own candidates
and never uses those transcripts. The Track 2 construction is separate.
