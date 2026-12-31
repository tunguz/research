import Turns.Pressure
import Ising.Shared.Lattice.Series.HTIdentity
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Lattice.Series.TorusHtBridge
import Ising.Shared.Lattice.Clusters.TightBox

/-!
# From spins on a free box to the walk coefficients

An edge is a pair `(x,d)`, directed from a site `x` to `x + e_d` to count
each undirected edge once. All three side lengths count sites. A spin assignment
is specified by the subset of sites carrying the negative sign.
-/

noncomputable section

namespace Turns.Pressure

open Ising3D Finset Filter Topology

/-- The even-subgraph polynomial evaluated at an arbitrary element of a
commutative ring, including the formal variable itself. -/
def evenSum {R : Type*} [CommRing R] (Λ : Finset Site) (t : R) : R :=
  ∑ E ∈ evenSubgraphs Λ, t ^ E.card

/-- Summing the expanded bond product over all spin assignments retains
precisely the edge sets with even degree at every site. -/
theorem spin_sum (Λ : Finset Site) (t : ℝ) :
    (∑ S ∈ Λ.powerset, ∏ b ∈ bonds Λ, (1 + t * (spin S b.1 * spin S (b.1 + unitVec b.2)))) =
      2 ^ Λ.card * evenSum Λ t := by
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, evenSum, evenSubgraphs, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have regroup (S : Finset Site) :
      (∏ b ∈ E, t * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        t ^ E.card * ∏ x ∈ Λ, spin S x ^ bondDegree E x := by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      prod_bond_spins_eq Λ E (Finset.mem_powerset.mp hE)]
  simp_rw [regroup, ← Finset.mul_sum, sum_powerset_prod_spin_pow]
  split_ifs <;> ring

/-- The elementary `2^N` and `cosh(K)^m` factors removed in the definition of
the reduced pressure. -/
theorem partition (L : Fin 3 → ℕ) (K : ℝ) :
    partitionFn (box L) (fun _ ↦ K) 0 =
      2 ^ (box L).card * Real.cosh K ^ (bonds (box L)).card *
        evenSum (box L) (Real.tanh K) := by
  rw [partitionFn_eq_htPolynomial, Finset.prod_const]
  simp [evenSum, htPolynomial, map_sum, map_prod, MvPolynomial.aeval_X]

/-- `[t^n] log E_L(t)`, before division by volume. -/
def boxCoeff (L : Fin 3 → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.log ℚ).subst
    (evenSum (box L) (PowerSeries.X : PowerSeries ℚ) - 1))

theorem boxCoeff_eq (L : Fin 3 → ℕ) (n : ℕ) :
    boxCoeff L n = if 2 ∣ n then PowerSeries.coeff (n / 2)
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (bonds (box L))) : PowerSeries ℚ)
      else 0 := by
  rw [boxCoeff, evenSum, evenSubgraphs_eq_evenSubsets, ← torusHtGraphSeries_latticeEdges]
  exact torusHt_coeff_graphLog_latticeEdges _ _

/-- The walk target is the coefficientwise pressure limit as *all three*
free side lengths tend to infinity, with no restriction on aspect ratio. -/
theorem tendsto_boxCoeff (n : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦ (boxCoeff L n : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))
      atTop (𝓝 (coeff n : ℝ)) := by
  by_cases hn : 2 ∣ n
  · simp only [boxCoeff_eq, coeff, series, PowerSeries.coeff_expand, ite_eq_left hn]
    exact tendsto_coeff_rename_logSeries_box (n / 2)
  · simp only [boxCoeff_eq, coeff, series, PowerSeries.coeff_expand, ite_eq_right hn,
      Rat.cast_zero, zero_div]
    exact tendsto_const_nhds

/-- Eight-box formula. The coordinate span of a monomial with half-exponent
vector `m` is bounded in direction `d` by `m d`, hence by the total half-degree. -/
theorem coeff_mixed (n : ℕ) (L : Fin 3 → ℕ) (h : ∀ d, n / 2 + 1 ≤ L d) :
    coeff n = ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
      boxCoeff (fun d ↦ L d - (ε d : ℕ)) n := by
  by_cases hn : 2 ∣ n
  · simp only [boxCoeff_eq, coeff, series, PowerSeries.coeff_expand, ite_eq_left hn]
    rw [isotropicSeries]
    simp only [PowerSeries.coeff_def (s := Finsupp.single () (n / 2)) (n := n / 2) (by simp),
      MvPowerSeries.coeff_rename, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm
    have hdeg : m.degree = n / 2 := by
      rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hm, Finsupp.degree_single]
    apply coeff_htFreeEnergy_eq_mixedDifference_tight
    intro d
    have := Finsupp.le_degree d m
    specialize h d
    omega
  · simp [boxCoeff_eq, coeff, series, PowerSeries.coeff_expand, hn]

end Turns.Pressure
