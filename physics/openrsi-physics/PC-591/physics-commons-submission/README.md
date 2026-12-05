# PC-591 · A universal Lieb–Oxford upper bound of 1.532813006302011

The rational shell certificate proves $C_{\mathrm{LO}} \le 1.532813006302011$ for the three-dimensional Coulomb interaction, for every particle number and every admissible symmetric particle distribution. The decimal is rounded upward. It lowers Jing-Hong Han’s audited Physics Commons upper bound of 1.533854377386614 by 0.001041371084603 at the reported precision. The sharp value remains open. [Certificate](submission/certificate.json) · [Han’s accepted result](https://github.com/OpenRSI-Foundation/physics-commons/issues/151) · [Problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-591)

## Verification

Two local runs of the unmodified Physics Commons V2 checker returned `valid: true`, level A, milestone L3, and objective 1.532813006302011. Both used CPython 3.12.16 on an Apple M5 Ultra running macOS 27.2 (arm64, 36 logical CPUs visible). The timer included interpreter startup and process exit. Both runs used the same certificate and checker revision, with a fresh input copy and grader directory for each run. [Full runner output](check_output.txt)

| Replay on December 4, 2026 | UTC start | Wall time | Outer deadline | Records |
| --- | --- | ---: | ---: | --- |
| 1 | 21:04:29 | 130.291835500 s | 180 s | [Receipt](receipts/final-v2-01/receipt.json) · [Checker verdict](receipts/final-v2-01/grader/check_output.txt) · [Reward](receipts/final-v2-01/grader/reward.json) |
| 2 | 21:07:02 | 130.261563375 s | 180 s | [Receipt](receipts/final-v2-02/receipt.json) · [Checker verdict](receipts/final-v2-02/grader/check_output.txt) · [Reward](receipts/final-v2-02/grader/reward.json) |

The checker covered 709,224 rectangles, reporting 45,073 monotonicity acceptances and 308,983 curvature leaves. Its bundled record table compares against 1.534173360. A separate rational calculation compares the new certificate directly with Han’s later result. It also verifies the 15-place upward decimal quoted above. The short bound printed inside the checker’s message is rounded for display. [Objective audit](verification/objective-audit.json)

Certificate SHA-256 is `dc44da22be8cc8a49ce7668bfa994bce8efc3d2f6cd405ee92ba5b9315942fea`. Each public receipt substitutes symbolic names for local paths. The input digest, task-file hashes, dates, timings and verdict fields retain their recorded values. The two original receipt SHA-256 digests are `33b3d0c0508f52d344c3aa492ec5f44ecc4ccede40002c563f89b7c69f5fc3c1` (run 1) and `bdd3231f6f41d6b21202348f3cc01a9b5c2855e98c34135877ca7b1727d7b5b8` (run 2). The accompanying stdout, stderr and grader files are byte-for-byte copies.

## Reproduce the bound

From the directory containing this README, check the files and recompute the objective with Python 3.10 or later. The objective audit uses only the standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I verification/objective.py submission/certificate.json
```

To check the continuum inequalities, use an authorized checkout of task `PC-000591` at revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`. Set `PC591_TASK` to the directory containing `tests/run_check.py`. The wrapper checks the Git blob IDs of the runner, verifier and record table, invokes the official runner as `python3 -I <task>/tests/run_check.py`, and enforces the 180-second wall-time limit. Use a fresh output directory for each replay. [Pinned task files](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000591) · [Replay wrapper](verification/replay.py)

```sh
python3 -I verification/replay.py \
  --task "${PC591_TASK:?set PC591_TASK to your PC-000591 task directory}" \
  --submission submission --output replay-01
```

For the exact comparison with Han, download his pinned certificate and pass its path to `python3 -I verification/objective.py submission/certificate.json --han han-certificate.json`. The comparison checks the SHA-256 of that input. [Han’s certificate](https://github.com/youn34756-ship-it/PC-000591/blob/02683f13b151cd0b2ab5d1299074b28587a18d87/submission/certificate.json)

## Construction and attribution

The search used Han’s 98-shell, 16-channel construction as its starting point. It optimized shell measures, refitted the allocation on an adaptive grid, and quantized the result to integers. The final certificate uses 98 radii, 16 zero-mass covariance channels and 1,307 finite intervals. The official checker validates the final integer arrays directly. [Redacted construction log](log.md)

Jing-Hong Han supplied the predecessor certificate and grid. Ye Li developed the multichannel certificate construction on which Han built. The underlying variational method is due to Mathieu Lewin, Elliott H. Lieb and Robert Seiringer. Physics Commons supplies the task and exact verifier. Its Contributor Terms specify CC BY 4.0 for submitted text and data. [Han’s method](https://github.com/youn34756-ship-it/PC-000591/blob/02683f13b151cd0b2ab5d1299074b28587a18d87/Method.md) · [Li’s research materials](https://github.com/pkupkupku123/improvement-lieb-oxford-bound/tree/1b6325c825e8e7cf83404a75ffd843254416d66d) · [Lewin, Lieb and Seiringer](https://arxiv.org/abs/2203.12473) · [Contributor Terms](https://openrsi.foundation/openrsi-physics/#terms) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
