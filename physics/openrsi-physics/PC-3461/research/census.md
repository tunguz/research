# A numerical atlas of the first six orders

**14 December 2026 · Exploratory computation**

[Open the interactive atlas](census.html) and select an angular level. The six panels plot the two first-axis values \(g,p\) for the profiles found at that level. The axes share a scale by default. Select “Fit each panel” to inspect near-resonant data. Each point comes from shooting at fixed \((K,g)\), independently of previous levels or any seed branch.

Across 39 sampled levels we found **33,912 numerical matches**. Every occupied \((K,g,n)\) slice returned two different \(p\) values. This is an observed pattern on a finite grid. A match records an ordered profile candidate. Counts depend on the grid and include both axis orientations when sampled. They do not count inequivalent geometries, branches, or connected components.

| Order \(n\) | Levels with a match | Positive initial sign | Negative initial sign | Matches |
|---:|---:|---:|---:|---:|
| 0 | 17 | 1,037 | 2,239 | 3,276 |
| 1 | 25 | 1,671 | 3,265 | 4,936 |
| 2 | 29 | 2,104 | 3,698 | 5,802 |
| 3 | 32 | 2,306 | 3,954 | 6,260 |
| 4 | 34 | 2,548 | 4,160 | 6,708 |
| 5 | 37 | 2,664 | 4,266 | 6,930 |

Of the 16,956 occupied slices, 11,154 gave opposite initial signs, 5,214 gave two negative signs and 588 gave two positive signs. At each fixed \((K,n)\), the sampled \(g\) values with matches were consecutive in the inspected grid. Near the three odd peaks, the levels halfway between the resonance and the estimated peak gave 132, 32 and 10 matches for orders 1, 3 and 5 respectively. All had negative initial sign. See the [full level table](census_levels.csv).

## Search design

We use \(\Lambda=-1,c=1,Q_x(0)=1\) and distinguish the left axis. The independent inputs are \(g=G(0),p=P(0),K\). The design in [census.py](census.py) combines 30 fixed levels from \(10^{-4}\) to \(0.04389\), six levels at \(0.999 K_n\) and three odd-order levels described above. Here \(K_n=8m_n^3(1-m_n)^2(1-2m_n)\), where \(m_n=(n(n+7)+6)/(3n(n+7)+28)\). The [peak values](../angular_orders.py) enter only in selecting levels.

Each level uses \(g=i/200\), \(1\le i<200\), and \(2^{-j},1-2^{-j}\) for \(8\le j\le22\). The nine targeted levels add samples around \(m_n\). Of 9,381 proposed \((K,g)\) pairs, 381 have an empty or degenerate search interval after applying the [axis jet bound](../UNIFORM_SHOT.md) and [energy bound](../FIXED_AXIS.md)

\[
  g/2+3p/16+K/(96gp)\le 1,\qquad g^2p\le 1/8 .
\]

For each remaining pair we sample the resulting positive interval in \(p\) with 1,152 logarithmic subdivisions, add the uniform mesh \(i/1152\) up to 1 wherever interior, and include the zero-slope and affine loci with offsets \(\pm2^{-j}\) for \(2\le j\le23\) wherever interior. No previously found root enters the search. There were 16,743,252 initial probes, excluding bisection and refinement. All produced a numerical rank.

## How a candidate is found

The [C++ solver](census.cpp) uses the [regular divided germ](../SHOT_EXAMPLES.md) and the polynomial system in [the shooting construction, §3](../UNIFORM_SHOT.md). It divides \((u,v)\) by
\[
 d_0=K/(2gp)-2(1-g)(p-g).
\]
This continues the mode through affine data. The physical initial sign is \(-\operatorname{sgn} d_0\). The smallest observed \(|d_0|\) among the final candidates was above \(2.7\cdot10^{-5}\).

1. Start at \(r=16\). Integrate by degree-18 Taylor steps in \(s\), with step size \(0.28/(1+0.65|r|+0.5|A|+0.4G)\). Count sign changes of \(v\). Assign rank 6 after six zeros or escape. At a negative cut satisfying \(r^2>\max(32,60G)\) and \(v(8u-rv)>0\), use the current count as rank. These are floating-point versions of the [open-side tests](../NODAL_DOMAINS.md).
2. For adjacent probe ranks \(a,b\), bisect separately for each order between \(\min(a,b)\) and \(\max(a,b)-1\), separating ranks at most \(n\) from larger ranks. At \(r=-10\), invert the regular jet by fixed-point iteration. Test the regular direction \(v/u=h_R/10\), where \(h_R\) comes from that inverse jet. Count \(n\) zeros of \(v\) and \(n+1\) of \(u\).
3. Refit \(p\) by a secant iteration inside its original bracket using two-double arithmetic, degree-26 Taylor integration and shorter steps. Check the opposite-axis values, reconstruct \(K\), and integrate independently from both ends up to the time midpoint with degree 20. The reported midpoint discrepancy sums absolute differences of \((G,A,r,u,v)\) in physical units after reversing the signs of \(A,r,v\) and restoring the mode amplitude.

The sections at 16 and −10 and the truncated series are numerical choices. The proof in the cited shooting note uses 32 and −32. Its rigorous error bounds do not transfer to these computations.

## Checks and limitations

* The solver recovered the orders at all ten non-affine [certified bracket centres](../SHOT_EXAMPLES.md) and six homogeneous resonances. The largest absolute phase mismatch at these rounded controls was \(6.94\cdot10^{-9}\) radians or less.
* Mesh sizes 288, 576 and 1,152 gave 33,906, 33,912 and 33,912 crossings. Doubling the first mesh added one pair each at orders 1, 3 and 5. Retaining alternate entries of the final merged probe sequence lost one pair at order 5. These omissions illustrate the dependence on sampling.
* The initial binary64 pass met its tolerances at 33,730 of the 33,912 crossings. The two-double refit succeeded at every crossing. The largest absolute phase mismatch was below \(10^{-17}\) radians, relative discrepancy in reconstructed \(K\) below \(1.89\cdot10^{-17}\), and midpoint discrepancy below \(1.50\cdot10^{-13}\). These are internal residuals. They give no rigorous accuracy guarantee.
* We retested every seventeenth candidate starting with the first, using degree 28, shorter steps and a terminal cut at \(r=-12\). All 1,995 passed in the forward direction. **Only 1,955 passed in reverse** at the replay phase and relative \(K\) tolerances of \(10^{-5}\) and \(10^{-6}\). The 40 failures were confined to orders 3–5 and \(K\le0.002\). All reversed shots recovered the expected node counts. The maximum discrepancy of the recovered input pair was below \(4.11\cdot10^{-9}\), with worst reverse phase mismatch \(1.42\cdot10^{-5}\) radians and relative \(K\) discrepancy \(8.71\cdot10^{-4}\) or less. Precision claims at these levels require particular care.
* Sampling omits smaller positive \(K\), intermediate levels and unsampled axis values. Tangencies, close root pairs or rapid mode changes may be missed. The finite search gives no global count or topology conclusion.

## Follow-up on the 40 reverse discrepancies

We checked all [40 difficult samples](census_reverse.csv) by a second method using Arb balls in the volume coordinate. The [bracket verifier](census_brackets.py) fixes the displayed decimal \(g,K\) and tests the two decimal values \(p\pm10^{-11}\), where \(p\) is the rounded candidate. It uses the rigorous Taylor step from [nodal_shoot.py](../nodal_shoot.py), with degree 54 and smaller steps near either axis. All 40 pairs gave opposite open-side classifications with the same nonzero initial sign, across 23,266 verified Taylor steps.

For fixed \(g,K>0\), the derivative of \(d_0\) with respect to \(p\) is \(-K/(2gp^2)-2(1-g)<0\). The sign therefore persists across each bracket. By the [open-side partition, equation (6)](../NODAL_DOMAINS.md#2-two-open-sets-for-each-order), a real interval joining opposite sides with that sign must contain an order-\(n\) match. This gives an existence bracket for each of the 40 forward candidates. The check leaves the reverse residuals as reported. It gives no uniqueness guarantee and does not certify the rest of the atlas.

## Reproduce

From the PC-3461 directory with Python 3 and a C++17 compiler, run

```sh
python3 -B research/census.py --mesh 1152 --jobs 6
```

Use a separate output directory with `--out` for other meshes. The program uses standard libraries, requires assertions, and compiles without implicit floating-point contraction. The [probe counts](census_lines.csv.gz) and [all candidate coordinates](census_roots.csv.gz) are gzip-compressed CSV. Columns `lo,hi` are the original probe bracket. For high precision each of `p,g_right,p_right` has a corresponding `_low` correction to its binary64 value. Convert each field to binary64 before adding the pair in extended precision. The [view generator](census_view.py) embeds rounded coordinates for display and can rebuild the offline atlas from the saved tables.

For the optional interval follow-up, use Python with `python-flint==0.6.0` and assertions enabled. The saved reverse table suffices.

```sh
python3 -B research/census_brackets.py
```
