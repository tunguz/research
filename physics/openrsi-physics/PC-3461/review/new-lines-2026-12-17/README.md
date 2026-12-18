# PC-3461 · Handover: where the review work stands, 18 December 2026

This is the entry point for an agent taking over the review-side research on PC-3461. It summarizes what is settled, what is only numerical evidence, which routes are closed, and the one route that remains, with its open pieces and their cost. The details are in the study READMEs linked below; each has its own replay commands.

PROJECT means the PC-3461 folder. Labels follow the studies:
- **CERTIFIED**: interval or validated arithmetic.
- **WRITTEN ARGUMENT**: a proof written out in a note.
- **FLOATING POINT**: numerics only.

## 1. The problem as stated: not fully resolved

Classify the nonstatic 5D vacuum near-horizon geometries with Λ ≠ 0, S³ sections and U(1)² symmetry.
- **Λ > 0:** only Kerr–de Sitter. Proved, with a global classification in Lean ([lean/POSITIVE_GLOBAL.md](../../lean/POSITIVE_GLOBAL.md)).
- **Λ < 0:** non-Kerr (non-affine) solutions exist. Proved and checked in Lean ([lean/verify.py](../../lean/verify.py) replays it in about 40 s).
- **Open: are there families detached from Kerr?** For Λ < 0 the solutions are only known implicitly, as zeros of a matching condition.
  - Orders 0–3 have none. This is a computer-assisted proof ([ORDER_ZERO_CONNECTIVITY.md](../../ORDER_ZERO_CONNECTIVITY.md), research/detached/), checked by the review on 16 December.
  - Orders ≥ 4 are open. The only explicit order threshold is n ≥ 10^(5·10¹⁵), and it covers only the top of the K range, γ ≤ e^(−10¹²) ([effective_top.md](../../research/detached/general/effective_top.md)). A search for a threshold at all K stopped with 8,990 boxes undecided ([effective_enclosures.md](../../research/detached/general/effective_enclosures.md)).
- **The registered Lean target is false as stated.** A corrected target, `affineness_iff_positive` ([lean/SignCriterion.lean](../../lean/SignCriterion.lean)), is proved and has not been submitted.

Everything below concerns the open part: no detached family at orders ≥ 4, uniformly in the order.

## 2. The setting in one paragraph

Units Λ = −1, unit axis slope. Reduced ODE: Q″ = −2 + 6G and (QZ′)′ = H(Z), with Z = (log G, log P) and H = (−2 + 2G + P/G, 2G − P/G + K/(GP²)). The order n is the number of interior sign changes of W = G‴/G; Kerr has W ≡ 0.

At fixed K the shots from a regular axis with data A = (log g, log p) that return form a disk-like region D(K), bounded by the stable curve of the upper homogeneous state E₊. A phase function on D(K) has the order-n solutions as its level set {phase = n + 1} ([UNIFORM_SHOT.md](../../UNIFORM_SHOT.md)). The order sets are curves in D(K) and surfaces in (A, K).

Further fixed points:
- c(K) is the axis data of the lower homogeneous state (constant profile).
- K_n are the Kerr resonances; odd orders peak at M_n > K_n ([odd_maxima.csv](../../odd_maxima.csv)); K_* = 32/729 is the top.
- A_dbl is the double end of the stable curve, where the levels accumulate.

## 3. What the review work established

**The depth program,** [../depth-program-2026-12-17/](../depth-program-2026-12-17/), four pieces. None closes a range of orders.

| piece | result | label |
|---|---|---|
| [collar](../depth-program-2026-12-17/collar/README.md) | Passage lemma near E₊ with constants independent of the order, for K ∈ [10⁻⁶, 0.034]. Its two further hypotheses (H1, H2) hold only in floating point. | WRITTEN ARGUMENT, CERTIFIED constants |
| [limit](../depth-program-2026-12-17/limit/README.md) | Theorem F reduces convergence to the K → K_* limit, for orders past some n₁, to estimates (E1)–(E5), none proved. (E1), a-priori capture, is the hardest. Certified: band nondegeneracy for τ ∈ [4, 50] and grid constants at 19 levels. | CERTIFIED limit side; rest open |
| [upper-parts](../depth-program-2026-12-17/upper-parts/README.md) | Order-4 replay; 2,410 of 3,040 sample points certified. Tiling whole orders would need about 10¹⁰ tiles per order. | CERTIFIED (partial) |
| [handover](../depth-program-2026-12-17/handover/README.md) (the overlap between collar and upper parts, not an agent handover) | Radial chart from c(K) closes the overlap on sampled rays. It fails in narrow windows near A_dbl (small-k, below). | FLOATING POINT |

**Eight new lines,** in this folder. Every study was replayed from a scratch copy with identical results, and its key claims were spot-checked independently.

| study | result | label |
|---|---|---|
| [counterexample](counterexample/README.md) | No detached family at 61 levels K ∈ [10⁻⁵, 0.04378]: one closed curve per order, with Kerr points iff K < K_n. It misses families living between sampled levels or below the grid size. | FLOATING POINT |
| [radial-phase](radial-phase/README.md) | A well-conditioned mid-section phase Θ (fraction f = ½ or 0.6). No phase is monotone along all rays from c(K). The superlevel statement S(K) holds on sampled rays, but fails in narrow windows near A_dbl. Both ends are analytic: a Jacobi-function formula at c(K), and an explicit slope band [1/λ, λ] at the stable curve. | FLOATING POINT; WRITTEN ARGUMENT for the end formulas |
| [critical-values](critical-values/README.md) | **The route forward (§4).** Topology of the order sets can change only at critical points of the phase with integer value, and these points are convention-free. Numerically only the basin minimum ever has an integer value, exactly at K_n or M_n. | WRITTEN ARGUMENT + FLOATING POINT |
| [small-k](small-k/README.md) | Structure of the K → 0 limit; census extended to K = 10⁻¹². Triple crossings of rays from c(K) in windows 10⁻⁷–10⁻⁴ rad wide near A_dbl, at K = 10⁻³ … 0.03 and as K → 0. These are S-folds of one curve, not detached families. | FLOATING POINT; WRITTEN ARGUMENT for the chart |
| [maslov](maslov/README.md) | Each order's solution surface is an exact Lagrangian surface. Every even-order fixed-K circle has Maslov index −2, so no graph chart exists for even orders. Same-order profiles with equal (K, slope ratio, length) exist at orders 1–6. | WRITTEN ARGUMENT + FLOATING POINT |
| [comparison](comparison/README.md) | The order-n set is exactly {λ_n = 0} for a self-adjoint Robin problem. λ_n is much better conditioned than the cut phase. No pointwise Sturm comparison proves monotonicity. | WRITTEN ARGUMENT + FLOATING POINT |
| [tops](tops/README.md) | One reduced equation at the constant profile describes every order's top, uniformly in n. It reaches only the near-peak window, a few per cent of each upper part. The notes already certify c_* ≥ 1.1·10⁻⁴ at every order. | WRITTEN ARGUMENT + FLOATING POINT |
| [lame](lame/README.md) | The K → K_* limit oscillator is q = 12℘(r + ω₁ + ω₃; g₂ = 1/12, g₃ = d₀(d₀² − 3)/432). Its Jacobi equation is the 3-gap Lamé equation, at a band edge. The limit side is now in closed form, so (E3) can be made explicit; (E1) is unaffected. | WRITTEN ARGUMENT + CERTIFIED grid constants |

**Closed routes; do not repeat them without a new idea:**
- **Order-by-order certification.** It has no usable end: about 10¹⁰ tiles per order, and an explicit threshold of 10^(5·10¹⁵).
- **A monotone phase along rays from c(K) at all levels.** Impossible: the odd resonances force a dip at c(K).
- **S(K) or radial charts near A_dbl.** They fail in narrow windows there.
- **Ideas D and E of the [strategy note](../strategy-2026-12-17-beyond-orders/README.md).** These were a graph over (slope ratio, length) and uniqueness from (K, slope ratio, length). Both are refuted (maslov).
- **A pointwise Sturm or Hellmann–Feynman comparison.** It fails, and choosing the time per sample reduces it to the same sign as ∂_rΘ (comparison).
- **The cut phase I of UNIFORM_SHOT as a numerical residual.** It is a staircase. Use It, Θ or λ_n instead.

## 4. The route forward: the critical-value certificate

**Statement** ([critical-values §2](critical-values/README.md), WRITTEN ARGUMENT).
- **Lemma A.** Near each order set, every phase of the angle-difference type equals ±W times a positive factor, where W is one analytic Wronskian. So the critical points of value n + 1, their Morse index, and the curvature C = H/∂_KΘ of the order surface are the same for every such phase.
- **Lemma B.** The fibre {Θ(·, K) = n + 1} changes topology only at such points.
- **Theorem C.** Suppose that over an interval J of K the only such point on the order-n surface is the cap at the top, and that the order is absent at one level above the top. Then the order-n surface over J is one disk, and no detached order-n component meets J.
- **Base count.** One value-only fact gives the absence above the top for many orders at once: at γ = 0.06, min Θ = 27.95, which covers orders 0–26.

**Evidence** (FLOATING POINT, 32–66 levels, K from 10⁻⁹ to γ = 0.06).
- The phase Θ with f = 0.6 has no critical point other than the basin minimum.
- Other conventions have a few critical points, all at least 0.137 from an integer.
- The basin minimum crosses n + 1 exactly at K_n (even n) or M_n (odd n), for n = 0–11.

**Open pieces, with sources and costs:**

| # | piece | where it stands | cost |
|---|---|---|---|
| 1 | Validated shooter giving Θ (f = 0.6) and ∇_AΘ, with ∂_KΘ and the Hessian at the caps | does not exist; all current shooters are double precision | 1–2 weeks of development |
| 2 | Bulk box certificate over K ∈ [about 10⁻⁴, γ = 0.06]. Each box passes if Θ's enclosure misses every integer, or ∇_AΘ's excludes 0 | sized from the data: about 7·10⁴ gradient boxes and 3–5·10⁴ value-only boxes (critical-values §6) | 15–300 core-hours in C++ |
| 3 | (H2) divergence of Θ at the stable curve, uniformly on compact K-ranges | deep-end slope band (radial-phase §4.2, leading-order argument); collar passage lemma, to be restated for a mid-section phase (certified constants only for K ≤ 0.034) | days of writing; extension to K → K_* open |
| 4 | Caps at the tops: enclose the basin minimum near (c(K_n), K_n) and at M_n; show H > 0 and ∂_KΘ > 0 | formulas in tops §3; certified near-peak charts in the notes (PHASE_CHART.md, ODD_EXTEND.md, FINITE_WIDE.md) | small per order; uniform in n via tops §3.6 |
| 5 | Walls of the tongue at A_dbl, past depth 10^(−5.4)–10^(−6.05) | double precision cannot resolve them; needs the two-wing asymptotics ([FIXED_K_TAIL.md](../../FIXED_K_TAIL.md) §5, [TAIL_EXTERIORS.md](../../TAIL_EXTERIORS.md)) with explicit constants | open; the hardest piece (small-k §7) |
| 6 | K → K_*: orders above 26 have their tops above γ = 0.06 | limit side: Theorem F, with (E1) capture open; Lamé makes (E3) explicit | (E3) 3–5 days; (E1) weeks, not costed in detail |
| 7 | K → 0 | decomposition in small-k §7: interior (no orders), corners V2/V3 ([RAY_BOUNDARY.md](../../RAY_BOUNDARY.md)), edges, corner V1 and the tongue | from days (interior) to open (tongue) |

The odd windows (K_n, M_n] need nothing extra: the cap at M_n is their only event.

**Cheapest informative next experiments:**
- A tongue census in the slope-ratio chart, orders 4–15 at K = 10⁻³ … 10⁻¹²: about 1 hour of machine time (small-k §7).
- Following each order curve continuously in K, which closes the counterexample search's gaps between levels: about 1 day (counterexample §11).

**The common bottleneck** of every route tried so far is capture, the a-priori confinement of solutions near the corners (K → K_*, K → 0 and A_dbl). It is not chart radius and not compute.

## 5. Reading order

1. This README, then [critical-values](critical-values/README.md) (the route) and [small-k](small-k/README.md) §6–§7 (the tongue and the K → 0 decomposition).
2. [radial-phase](radial-phase/README.md) for the phase Θ and its two analytic ends; [comparison](comparison/README.md) §1–§2 for λ_n.
3. The corners: [limit](../depth-program-2026-12-17/limit/README.md) (Theorem F, (E1)–(E5)), [lame](lame/README.md), [tops](tops/README.md), [collar](../depth-program-2026-12-17/collar/README.md).
4. Evidence and closed routes: [counterexample](counterexample/README.md), [maslov](maslov/README.md), [depth experiments](../depth-experiments-2026-12-17/README.md).
5. Background: the [strategy note](../strategy-2026-12-17-beyond-orders/README.md) (with dated corrections) and the earlier review passes in [../](../) (independent-2026-12-14 to independent-2026-12-17-order-four).

Several READMEs carry dated reviewer corrections in italics. Where a correction exists, it supersedes the sentence it annotates.

## 6. Working rules and pitfalls

- **PROJECT/official/ is gated challenge material.** It is git-ignored, "for local use only", and carries a canary GUID. Read instruction.md and Challenge.lean only to check that a statement matches. Never copy or publish anything from it. Before any commit, check that the staged files contain none of it, including the GUID.
- **The repository is public.** Write no absolute paths, user names or e-mail addresses into files; write PROJECT/... and SCRATCH/... instead.
- **Label every claim** CERTIFIED, WRITTEN ARGUMENT or FLOATING POINT, and say what is not covered.
- **Replay from scratch copies.** Most study scripts write their tables into their own folder. The depth program's scripts take environment overrides: LIMIT_CERT_TABLE, LIMIT_BAND_TABLE, UP_SCRATCH, EXP2_DATA.
- **`long double` is the 64-bit double** on the arm64 machine used, so every shooter here is double precision.
- **A shot at exactly c(K) is 0/0** (G″(0) = 0 in the divided mode). Shoot just off c(K).
- **multiprocessing Pool scripts must run from a file.** Run from stdin, they re-spawn forever.
- **Load npz files once,** with dict(np.load(f)). Indexing an NpzFile decompresses again on each access.
- **The machine is shared.** Use 2–3 worker processes, check the load first, and stop only processes you started.
- **All shooters share one integrator.** cx_shoot.cpp (It), rp_shoot.cpp (Θ), hf_shoot.cpp (λ_n) and ms_shoot.cpp (Lagrangian coordinates) all derive from [exp1_shoot.cpp](../depth-experiments-2026-12-17/exp1_shoot.cpp): same axis germ, same Taylor integrator. The only independent integrator is [census_check.py](../independent-2026-12-14-followup/census_check.py), used to join the census.

## 7. Data: none of the bulk data is in the repository

The studies' bulk data (census grids, ray files, sectors: about 2 GB) lived in a session scratch folder. Regenerate it in this order, with the commands in each README:

1. **Census profiles** (needed by maslov and comparison as PROF / CENSUS_PKL): `python3 -B dump_census_profiles.py OUT.pkl 2`. It joins the 33,912 rows of research/census_roots.csv.gz with the independent integrator ([dump_census_profiles.py](dump_census_profiles.py); checked to reproduce the pickle used on 17 December exactly).
2. **The counterexample census**: 61 levels at 360 rays, 6 at 1440, 8 dense sectors. See counterexample §10: 25 s to 4 min per level on 3 processes, a few hours in all. Needed by critical-values (CENSUS), maslov (CENSUS_ROOT) and small-k.
3. **The radial rays**: radial-phase run_all.sh, about 2 h. Needed by critical-values (RAYS) and comparison (RAYDIR).
4. Then each study's own run script: critical-values about 15–45 min, maslov about 45 min, comparison about 15 min, small-k about 1 h, tops 5 min, lame 5 min.

## 8. Where the work lives

- The review passes up to the depth program were on branch `claude/pc-3461-exterior-review` (pull request #8), and the research snapshot was on `claude/pc-3461-connectivity-snapshot` (pull request #9).
- **Frozen on 18 December 2026:** this folder, `dump_census_profiles.py`, and the 17–18 December reviewer corrections were committed to `claude/pc-3461-exterior-review` (`6539489`), and both PR #9 and PR #8 were merged cleanly into `main`. See [SUBMISSION.md](../../SUBMISSION.md) for the frozen deliverables, OpenPhysics-Bench `affineness_iff_positive` submission brief, and manuscript checklist.
