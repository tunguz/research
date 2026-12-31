## Optional regeneration of finite witnesses

The Lean build uses the supplied `.lean` files directly. The checks below compare regenerated text or recomputed coefficients with the supplied files. Run these commands from the directory containing `turns/`, `research/` and `paper/`. Keep those relative paths intact.

Use 64-bit Python 3.12 with `lzma` support and a C++17 compiler with thread support. The binary and cyclic generators use `CXX` or default to `c++`. The secondary generator calls `c++` directly with `-pthread`. The optional primary cofactor search also uses `-march=native`. The nonzero reversal chart search calls `clang++` directly with `-march=native`. Temporary directories must allow execution of compiled programs. Use Python with assertions enabled.

### Compare generated files

The commands below use the package versions from the development environment. Run one generator at a time. Some solve large exact linear systems, especially `generate_spin_sharp.py`.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0 sympy==1.14.0 numpy==2.5.5
unset PYTHONOPTIMIZE
for name in axis binary cycle_finite mixed reciprocal spin_compute spin_sharp \
  reversal_charts reversal_moment reversal_norm reversal_primary \
  reversal_repeat_chunks reversal_secondary reversal_shared_ub \
  reversal_shared_ub_tree reversal_shared_ux reversal_triple; do
  echo "Checking $name"
  .venv/bin/python -B "turns/scripts/generate_$name.py" --check || exit 1
done
.venv/bin/python -B turns/scripts/generate_reversal_peel.py
.venv/bin/python -B turns/scripts/check_reversal_packed22.py
```

These commands check the generated files, including the projection schedules, degree-22 checkpoints, secondary identities and split projections at orders 20 and 22. The seven primary cofactor searches, the nonzero reversal chart and the independent first-pole table check are separate steps below.

To replace generated files, use a working copy. Pass `--write` to `generate_reversal_peel.py`, `check_reversal_packed22.py`, `generate_reversal_triple.py` and all three `generate_reversal_shared_*.py` scripts. For the other generators in the loop, omit `--check`. Regenerate the chart and primary rows before any dependent projections and checkpoints. Rerun the Lean checks after any replacement.

The modules in `research/directional_turns` supply walk recurrences and auxiliary data. The rank calculation and cyclic cofactor search compile their C++ helpers automatically. Separate research checks in `research/directional_turns/cyclic.py` require NumPy and a `c++` executable on the search path. The loop above does not invoke those checks.

The reversal scripts use selected inputs from `paper/reversal/supplement`. The chart, primary and secondary generators read archived walk rows through order 30 from `certificates/walks.txt.xz`. The moment generator uses `boxes/pressure.tsv`, reconstructs its order-16 walk equations and checks the rational cofactors from `certificates/rational.txt.xz` by integer multiplication. The original `SHA256SUMS` lists uncompressed data, including additional supplement files outside this package. The generators reuse these inputs without repeating the large pressure calculation.

### Recompute the seven primary reversal certificates

Use a fresh work directory and allow at least 150 MB of free space for intermediate text files. These searches use more time and memory than the default primary row check.

```sh
mkdir primary-work
.venv/bin/python -B turns/scripts/generate_reversal_primary.py --output primary-work
.venv/bin/python -B turns/scripts/reversal_rows.py --check primary-work
```

This regenerates `turns/Turns/ReversalWalkExtra.lean`, computes the cofactors, verifies their products and compares the packed data in the seven `ReversalFiniteQ*.lean` data files with the results. To test one case, append `--case 0` to both Python commands. To verify an existing work directory without replacing files, add `--check` to the primary generator command as well. To replace the seven data files, omit `--check` from the `reversal_rows.py` command.

### Generate the nonzero reversal chart certificate

This separate search reads nine packed rows from Lean, computes the Frobenius chains for six targets and checks all 18 identities by direct multiplication over the field of three elements. Choose a destination where temporary executables may run. The generator replaces the named cofactor file after successful verification.

```sh
.venv/bin/python -B turns/scripts/generate_reversal_radical.py --output radical.cof
.venv/bin/python -B turns/scripts/generate_reversal_radical_data.py --input radical.cof --check
.venv/bin/python -B turns/scripts/generate_reversal_radical_support.py --check
```

The second command checks 12 Lean data files against the cofactor file and the nine input rows. The third checks the 10 corresponding support proof modules. Omit `--check` from the last two commands to write these files.

### Check the first-pole table directly

The following quick test uses the original walk recurrence through order 8. Omit `--stop 8` to check all 17 rows through order 36.

```sh
.venv/bin/python -B turns/scripts/check_reversal_first_table.py --stop 8
```
