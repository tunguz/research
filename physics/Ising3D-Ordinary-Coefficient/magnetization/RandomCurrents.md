# Appendix A • Random currents

Import `Magnetization.RCMain` for the current identities and `Magnetization.CurrentTests` for the torus variance tests. The theorem names below are in `Magnetization.RC`.
The graph results allow nonnegative couplings, repeated real marks, and
isolated vertices. The torus results use side length `2 * (N + 2)`.

## Main results

| Paper statement | Lean declarations |
| --- | --- |
| Ghost spin and partition expansion | `ghost_sign_half`, `conditional_plus`, `conditional_minus`, `Z_spin`, `pair_spin`, `mean_ratio`, `pair_ratio` |
| Single-unit inequality (mass) | `unit_mass_exact`, `unit_mass_full`, `mass_bound`, `torus_mass_bound` |
| Labelled switching | `doubleCurrentWeight_labelled`, `exchangeEquiv`, `exchange_other_sources`, `allocations_switch`, `switch_ghost`, `cov_disconnected` |
| Covariance (miss) | `first_entrance`, `piece_eq`, `covariance`, `cov_pieces`, `torus_covariance` |
| Susceptibility (chi) | `chi`, `torus_chi` |
| Exact ghost laws | `U_sum`, `D_sum`, `p_component`, `p_of_not_subset`, `p_sum`, `D_affinity` |
| Labelled vacuum count | `vacuum_colour_count`, `labelled_weight`, `connected_double_eq`, `ghost_labelled` |
| Two replicas and the variance test | `insertion_current`, `two_copy_current`, `D_le_affinity`, `D_variance_test`, `torus_test`, `torus_test_green` |

## Normalizations

`RCGraph` lifts a real site to `some i` and adds the ghost `none`.
`sites A` omits the ghost and `full A` includes it. The edge set `bonds E S`
is induced on `S`. `Oriented E` requires no loops and a single orientation
per real edge, as verified by `torus_oriented`. Each real edge has coupling
`K` and each spoke has coupling `h`. The LLQS definitions
`Ising3D.currentWeight`, `currentSources`, and `currentGraph` use integer
multiplicities, factorial denominators, odd incident degrees, and strictly
positive support. `marks i i` is empty.

`RCInduced` defines the paper's masses and probabilities.
The table suppresses the edge and coupling arguments. The set `S` records the real vertices of the ghost
component, so the isolated ghost has `S = ∅`.

| Quantity | Relation to the finite spin expansion |
| --- | --- |
| `Z (sites A)`, `Z (full A)` | The zero-field or field partition sum divided by $2^{\lvert A\rvert}$, by `Z_sites` and `Z_full`. Summing the two ghost signs cancels the extra factor of two. |
| `L T i j` | Connected marked mass equals `link` divided by $2^{\lvert T\rvert}$ when both marks lie in $T$, by `L_eq_link`. |
| `w A T i j` | Exact rooted event mass divided by the full vacuum partition sum, by `w_eq_event_all`. It equals `SpinGraph.mass` for $j\in T\subseteq A$, by `w_eq_mass`. |
| `U S` | Connected double vacuum mass equals `ghost` divided by $2^{2\lvert S\rvert}$, by `U_eq_ghost`. |
| `D A T` | Probability that the ghost misses $T$ in two independent vacua on the full and deleted graphs, by `mixed_total` and `D_mem`. It equals `SpinGraph.miss` by `D_eq_miss`. |
| `p A S`, `p (A ∖ T) S` | The exact double-current probabilities $p_S,q_S$, both given by `p_eq_ghostProbability`. |

## Proof route

1. `RCCutPadding` and `RCCut` join currents on the two sides of a cut
   by extending each by zero. `event_cut` and `mixedMarked_cut` factor
   weights and sources while retaining an arbitrary event in the interior.
   The component partition in `RCComponents` then gives the recursions
   `L_sum` and `U_sum`. Their empty-exterior coefficients are positive.
   Uniqueness by induction on strict subsets identifies the connected
   masses with the finite spin coefficients.
2. `RCUnit` inserts one unit in an unoccupied spoke. Removing the ghost
   recovers the component. The unique occupied spoke from it recovers
   the endpoint. This proves disjointness before summing the sector weights.
3. `RCExchange` toggles label zero on edges used oddly by a fixed walk.
   Both colours change sources at the endpoints. `RCSwitch` applies the
   LLQS switching lemma to the full graph. `RCCovariance` resolves the
   ghost component and then the marked component of the first current.
   Exchanging the disjoint sets gives the sum of $wD$.
   `RCEntrance` also identifies each term separately by stopping at first
   entrance into the marked component.
4. `RCCount` counts allocations by projecting onto even degrees with
   spin signs. Connected support leaves two constant sign choices. For a
   connected even total current of size $l$ on $B$, the number of
   labelled vacuum allocations is $2^{l+1-\lvert B\rvert}$.
   This argument also covers a singleton. `RCCoefficient` relates the
   count to the spin coefficient. `RCIdentification` substitutes the
   exact component probabilities into the normalized two-copy identity.
5. `long_cov` and `long_mass` in `RCLong` supply the shell decomposition
   used by `Magnetization.AppendixA.components`.

## Checking the results

Run `lake build Magnetization.RCMain` in the `magnetization` directory.
An audit file can check the principal dependencies directly.

```lean
import Magnetization.RCMain

#print axioms Magnetization.RC.torus_mass_bound
#print axioms Magnetization.RC.torus_covariance
#print axioms Magnetization.RC.torus_chi
#print axioms Magnetization.RC.two_copy_current
#print axioms Magnetization.RC.ghost_labelled
#print axioms Magnetization.RC.D_variance_test
```
