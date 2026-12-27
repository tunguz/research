# Stage 2A · independent reconstruction of the trial chart

**18 December 2026 · PASS_CHART_GIVEN_RT**

[Proof supplement](proof.md) · [Exact chart](chart.json) · [Certificate](certificate.json) · [Transport comparison](comparison.json) · [Arb controls](arbcheck/README.md)

The trial chart, nominal residual, five gain bounds and two normalization
bounds can be certified with the Python standard library alone. This
addresses the remaining numerical dependence on Arb identified in
[the Stage 2A review](../four-stage-independent-2026-12-17/REPORT.md).
The [published calculation](../trial-independent/README.md) is unchanged.

The main result for the proposed terminal variation is
\[
 6.092284682267244\cdot10^{-16}<\|r_p\|_H
                        <6.092284682267245\cdot10^{-16}.
\]
For the true variation, the sharper primitive estimate gives
\[
 \boxed{\|(A-m)D\|_H < 6.101761\cdot10^{-16}}
\]
**given** the four rounded transport allowances in the manuscript.
The exact signed operator, trial, orientation and error transfer are
specified in [the proof](proof.md).

### What is independently proved

| Quantity | Strict bound |
|---|---:|
| Optical Jacobian \(J\) | \(>0.38\) everywhere |
| Absolute normalized time \(\lvert500\tau-257\rvert\) | \(<0.430\) |
| Trial norm \(\|D\|_H\) | \(<1+2.837\cdot10^{-20}\) |
| Projection error \(\lvert\ell D-1\rvert\) | \(<7.978\cdot10^{-30}\) |
| Proposal residual at the anchor | \(<2.247\cdot10^{-18}\) |
| Individual sign reversals of the four response terms | Each gives anchor magnitude \(>1\) |

| Launch discrepancy on the actual first face | Value | Physical derivative |
|---|---:|---:|
| \(L-1\) | \(6.978\cdot10^{-40}\) | \(2.022\cdot10^{-37}\) |
| \(M-w\) | \(1.168\cdot10^{-35}\) | \(2.713\cdot10^{-32}\) |
| \(V=\delta L\) | \(1.546\cdot10^{-34}\) | \(4.151\cdot10^{-31}\) |
| \(U-W_1=\delta M-W_1\) | \(1.111\cdot10^{-28}\) | \(1.585\cdot10^{-25}\) |

| Error in the last slab | Assumed supremum | Verified gain into \(H\) |
|---|---:|---:|
| \(V\) | \(3.907\cdot10^{-22}\) | \(703.565\) ordinary, \(354.247\) combined |
| \(U\) | \(2.788\cdot10^{-21}\) | \(15.599\) |
| \(V_\eta\) | \(6.564\cdot10^{-21}\) | \(14.146\) |
| \(U_\eta\) | \(9.981\cdot10^{-20}\) | \(6.741\) |

The two \(V\) estimates are alternatives. The combined estimate of
[§6](proof.md) uses the same error function for both primitive integrals.
The following are **strict upper bounds** obtained by using the freshly
enclosed gains at full precision.

| Terminal error inputs | Ordinary \(V\) estimate | Combined \(V\) estimate |
|---|---:|---:|
| Four rounded assumptions above | \(6.103125\cdot10^{-16}\) | \(6.101761\cdot10^{-16}\) |
| Published 1,024-cell row, unrounded | \(6.1031240077168128\cdot10^{-16}\) | \(6.101760\cdot10^{-16}\) |

The ordinary estimate with rounded assumptions clears \(6.104\cdot10^{-16}\)
but misses the paper's longer decimal by about \(8.31\cdot10^{-23}\).
With the unrounded row it clears that decimal by about \(9.58\cdot10^{-33}\).
The combined estimate with rounded assumptions clears it by more than
\(1.36\cdot10^{-19}\). Thus this version needs no extra digits of
transport precision to support the [printed trial premise](../../paper/four_stage_review/spectrum.tex).

### Independence and scope

1. [The ray builder](rays/README.md) starts from the compressed RT
   dyadics. It isolates the rising phase, encloses the clock and contracts
   the ray argument using directed integers. A degree-1,024 transform,
   analytic alias bounds and the weighted RT correction give uniform
   value and derivative enclosures through order three.
2. [The packet builder](packets/README.md) starts from the prescribed
   degree-192 polynomial and 645 raw proposals. It checks every packet's
   identity and shape and reconstructs the launch and terminal coefficients
   with two exact formulas. Only slabs 0 and 128 supply chart coefficients.
   The [81 integers](anchor.json) are a byte copy of the
   [defining vector](../trial-independent/anchor.json). They carry no
   enclosure or computed normalization.
3. [The calculus](calculus.py) uses fixed Chebyshev polynomials with
   derivative error bounds. Every multiplication has a separate injective
   integer identity check. Reciprocal and exponential proposals are
   certified by residual equations. [The assembly](assembly.py) controls
   composition by a forced recurrence, integrates squares at full degree
   and evaluates the signed response. The [fresh verifier](verify.py)
   reads no output from prior checkers. It generates all its intermediate
   data in a new directory. In [chart.json](chart.json) every number
   is an integer in units \(2^{-320}\). Pairs for scalars, nominal norm,
   trial norm and projection are closed endpoints. Remainder arrays
   give upper radii in increasing order of ordinary derivative.
4. The optional [comparison](compare.py) reads reports **after** the
   certificate is complete. All 19 chart and normalization ceilings are
   strictly satisfied. It checks the phase intervals for overlap,
   645 packet identities and their predecessors, all eight launch
   allowances including the density jumps, and the terminal units,
   row order and four costs. This comparison uses the published
   [transport](../trial-independent/transport.json) as a premise.
5. The separate [Arb audit](arbcheck/README.md) checks the tested
   scalar, interval, polynomial, matrix, Fourier and nonlocal operations
   against exact or outward integer references at 384, 416 and 448 bits.
   All 301,575 inclusions passed, including signed products and interior
   trigonometric extrema. The audit is finite. It neither establishes
   general library correctness nor supplies any chart proof input.

The proof assumes the Stage 1 RT solution and weighted correction,
the regular optical map, smooth first variation and signed echo identities.
The true residual additionally needs the evolution error bounds on the
last slab. This review did not repeat the 129 interior defect and transport
proofs. It establishes no spectral count or full four-stage theorem by
itself. The arithmetic relies on correct execution of Python integer and
rational operations, integer square root, parsing and file identity checks.
The analytical reasoning and programs have not been formally verified.

### Reproduce from the compact illustrated release

The [isolated driver](from_packet.py) needs only this new directory,
Python and the compact **choptuik-illustrated-review.zip** from the
[illustrated release guide](../../output/pdf/four_stage_illustrated/ILLUSTRATED.md).
All 645 required raw proposals are inside that file. The seven large
proposal parts are unnecessary for this calculation. The driver checks
the illustrated ZIP digest, selects exactly 648 data files, copies only
the five new verifier sources, and executes the calculation from that
separate directory. Only then does it compare four outputs byte for byte.
With the local filename used in this checkout, run

~~~sh
.venv/bin/python -E -B -S review/trial-reconstruction/from_packet.py \
    output/pdf/four_stage_illustrated/choptuik-review.zip \
    --out "$(mktemp -d)/isolated" --jobs 8
~~~

### Reproduce from the repository root with raw files installed

The default proposal folder is
**tmp/stage4-shape/lin**. Pass **--lin PATH** to override it. The other
inputs are the [RT table](../../output/verification/inputs/rt/README.md),
the [mode](../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
and the defining integers included here. The main calculation was tested
on CPython 3.12.16. Use one worker on systems without POSIX fork.

~~~sh
set -e
d=review/trial-reconstruction
p=.venv/bin/python
work=$(mktemp -d)
out="$work/rebuild"
"$p" -E -B -S "$d/verify.py" --out "$out" --jobs 8
for f in certificate.json chart.json packets/certificate.json rays/certificate.json
do
    cmp "$d/$f" "$out/$f"
done
"$p" -E -B -S "$d/test_trial_reconstruction.py" -v
"$p" -E -B -S -m unittest discover -s "$d/packets" -v
"$p" -E -B -S "$d/rays/test.py" --out "$out/rays"
~~~

For the optional published comparison and separate Arb tests, continue
in the same shell. The Arb tests use the installed python-flint
0.9.0 with FLINT 3.6.0 and pytest.

~~~sh
"$p" -E -B -S "$d/compare.py" --out "$out"
cmp "$d/comparison.json" "$out/comparison.json"
"$p" -B "$d/arbcheck/build.py" --out "$out/arbcheck"
cmp "$d/arbcheck/certificate.json" "$out/arbcheck/certificate.json"
"$p" -B -m pytest -q -p no:cacheprovider "$d/arbcheck"
~~~

An 8-worker build in a separate directory containing just the five
verifier source files, the anchor and raw inputs matched a 16-worker
repository build byte for byte. The scripts check the source and data
digests in the saved certificates during reproduction. Additional
controls include 24 independently evaluated RT jets, 33 individual
transform modes, 1,024 signed products, polynomial identities,
Rodrigues integrals and deliberate sign, precision and data faults.
