# Positive entropy for the Hénon–Heiles return map

## Verified result

At the exact energy \(E=1151319/25000000=0.04605276\), the first return to \(x=0,\ p_x>0\) has positive topological entropy. The fixed-point verification accepted all 201 one-step coverings among the 200 pairwise disjoint parallelograms in `submission/certificate.json`. The difference from the task’s reference energy \(1131/20000\) is exactly \(262431/25000000\).

The directed graph has one branching vertex, N185. Following either outgoing edge leads back to that vertex in 199 or 200 steps, with no intervening choice. Successive choices concatenate freely at that vertex. The first-return equation for the graph spectral radius is \(\rho^{-199}+\rho^{-200}=1\), equivalently \(\rho^{200}=1+\rho\). At \(\rho=2^{1/200}\) the left side of the first equation is \((1+2^{1/200})/2>1\), and it decreases strictly for positive \(\rho\). The covering relations give a compact invariant set on which the return map factors onto this subshift. In particular,
\[
 h_{\mathrm{top}}(P)\geq\log\rho>\frac{\log 2}{200}.
\]

## Reproduction

From the workspace root, run

```sh
RSI_CHECK_WORKERS=8 python3 check.py submission
```

The checker reads the numerical strings as exact rationals. It verifies section containment and pairwise disjointness, bounds the first-return images of each required edge and middle line, and checks the two inverse entry points for each covering. The integrator uses 96 bits, time order 24, Taylor-model degree 2, and time step 3/11. The complete verification is recorded in `trials/mfix5276-audit.log`, with all 1,200 individual task results in `trials/mfix5276-tasks.json`. Its integer kernels evaluate the same directed recurrences as the original checker. The run used 120,426 segment integrations. This energy reaches milestone L3 and scores 62.8945 on the supplied scale. The original checker also accepted the earlier certificate at \(115133/2500000\), as recorded in `trials/full0532check.log`.

The accelerated verification can also be reproduced from the root with Clang and Python 3. The last command reruns every interval task, repeats the exact geometric checks and verifies that the two exit signs are opposite for every covering.

```sh
clang -std=c2x -O3 -march=native -fPIC -shared -fno-semantic-interposition search/fixed96.c -o search/fixed96.so
HH_SEARCH_FIXED96=1 python3 search/validate_screen.py submission .tmp/reproduced-tasks.json --run --workers 8
```

## Construction

I located a pair of saddle fixed points, shot a branch of an unstable manifold to a time-reversal symmetry line, and corrected the computed orbit by multiple shooting. A rotation of the Hamiltonian system and a reversing symmetry gave the two global paths on the section. I refined trajectories and derivatives with a time-Taylor integrator in binary128 arithmetic.

Two opposite corners of each global parallelogram follow neighboring trajectories. Propagated slope inequalities determine its other corners. Small displacements give strict covering margins. Near each saddle, I fitted intermediate parallelograms in coordinates that put the quadratic approximation of the map into diagonal linear form. At one saddle the local construction permits two successive choices of flight length that differ by one return. Each edge in the certificate represents one application of the original first-return map. I differentiated the map across each entire saddle passage to distribute the available clearance between the two connecting trajectories. I then fitted the centers and directions of the intermediate parallelograms against the one-step map.

The numerical shooting and linear programs propose the rational input. The checker recomputes each enclosure from that input using directed fixed-point rounding. The two graph return lengths can be reproduced separately with `python3 search/proof_summary.py submission/certificate.json`.

## Sources and tools

- The task statement and original checker specify the Hamiltonian, section, proof obligations and reference energy.
- Zgliczyński and Gidea give the covering theorem used to realize the symbolic itineraries. [Covering relations for multidimensional dynamical systems](https://doi.org/10.1016/j.jde.2004.03.013)
- Arioli and Zgliczyński established symbolic dynamics at the critical energy and on an explicit energy interval. [Critical-level paper](https://doi.org/10.1006/jdeq.2000.3835), [energy-interval paper](https://doi.org/10.1088/0951-7715/16/5/316)
- Churchill and Rod discuss connections in reversible systems. Fontich and Simó describe the low-energy heteroclinic geometry and estimates for separatrix splitting. [Churchill and Rod](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/homoclinic-and-heteroclinic-orbits-of-reversible-vectorfields-under-perturbation/5CBFF25EB98E245DC022A802DCD3CC0E), [Fontich and Simó, §6](https://doi.org/10.1017/S0143385700005563)
- Zotos reports a numerical classification of orbit families, which I consulted for context when exploring secondary resonances. [Numerical orbit classification](https://arxiv.org/abs/1502.02510)
- I consulted Wilczak and Barrio’s continuation of an elliptic family when checking alternative low-energy resonances. [Theorem 7.1](https://ww2.ii.uj.edu.pl/~wilczak/papers/invtori/bw_siads_2017.pdf)
- I wrote the search and screening code in `search/` using GCC, libquadmath, Clang, Python, NumPy, SciPy and mpmath. I ran the supplied checker with CPython and PyPy. All h-set data were generated in this workspace.

## Open questions

This certificate establishes the result at its stated energy. The infimum of energies admitting such a certificate with at most 200 h-sets, and positive entropy throughout a low-energy interval, remain open in this work.
