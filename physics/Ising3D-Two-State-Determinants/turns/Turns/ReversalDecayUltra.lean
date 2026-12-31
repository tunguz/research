import Turns.ReversalDecayFactors
import Turns.ReversalDecayScaled

/-!
# Grouped decay over an ultrametric field

A coefficient ring mapping to the unit ball suffices. Reduction at a
positive real tolerance uses its strict-ball ideal, so neither a discrete
valuation nor a bound on ramification is needed. The finite partial sums are
indexed by an arbitrary type, including finitely supported multiindices.
-/
noncomputable section
namespace Turns.Decay.PoleGroup
open Filter IsUltrametricDist Topology
open scoped PowerSeries Polynomial

variable {R K ι : Type*} [CommRing R] [Nontrivial R] [NormedField K]
    [IsUltrametricDist K] (G : PoleGroup R) (φ : R →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {z : ι → R⟦X⟧} {L : ℕ → K}

omit [Nontrivial R] in
def tolerance {ε : ℝ} (he : 0 < ε) : Ideal R where
  carrier := {x | ‖φ x‖ < ε}
  zero_mem' := by simpa
  add_mem' {x y} hx hy := by
    change ‖φ (x+y)‖ < ε
    rw [map_add]
    exact (norm_add_le_max _ _).trans_lt (max_lt hx hy)
  smul_mem' a x hx := by
    change ‖φ (a*x)‖ < ε
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ a)).trans_lt hx

include hφ

omit [Nontrivial R] in
/-- One finite selection of parameter terms suffices for all Taylor indices.
No interchange of an infinite sum and coefficient operations is used. -/
theorem approximate
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (PowerSeries.coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (PowerSeries.coeff n (z i))) (L n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ n : ℕ,
      ‖L n - φ (PowerSeries.coeff n (∑ i ∈ s, z i))‖ < ε := by
  classical
  let bad := (eventually_cofinite.mp (hu ε he)).toFinset
  filter_upwards [eventually_ge_atTop bad] with s hbad
  intro n
  have h : Tendsto (fun t : Finset ι => φ (PowerSeries.coeff n (∑ i ∈ t, z i)))
      atTop (𝓝 (L n)) := by
    simp only [map_sum]
    exact hs n
  rw [← dist_zero_right, ← Metric.mem_ball]
  apply (IsUltrametricDist.isClosed_ball 0 ε).mem_of_tendsto
    (h.sub_const (φ (PowerSeries.coeff n (∑ i ∈ s, z i))))
  filter_upwards [eventually_ge_atTop s] with t hst
  rw [Metric.mem_ball, dist_zero_right, ← map_sub, ← map_sub,
    ← Finset.sum_sdiff_eq_sub hst, map_sum]
  change _ ∈ tolerance φ hφ he
  apply sum_mem
  intro i hi
  by_contra h'
  apply (Finset.mem_sdiff.mp hi).2
  apply hbad
  exact (Set.Finite.mem_toFinset _).mpr (fun h => h' (h n))

/-- In fact every Taylor coefficient of the projected partial sum vanishes
at once at the required precision. -/
theorem uniform_project
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (PowerSeries.coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (PowerSeries.coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ n : ℕ,
      ‖∑ i ∈ s, φ (PowerSeries.coeff n (G.split.part (z i)))‖ < ε := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hd ε he
  filter_upwards [approximate φ hφ hu hs he] with s hs'
  have ht : FiniteTail (PowerSeries.map (Ideal.Quotient.mk (tolerance φ hφ he))
      (∑ i ∈ s, z i)) := by
    refine ⟨N,fun n hn => ?_⟩
    rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    have hl : ‖L n‖ < ε := by simpa using hN n hn
    have ht := hs' n
    rw [← norm_neg] at ht
    have hu' := (norm_add_le_max _ _).trans_lt (max_lt hl ht)
    rw [← sub_eq_add_neg, sub_sub_cancel] at hu'
    exact hu'
  have hp := G.part_zero_mod _ (show (∑ i ∈ s, z i) ∈ G.split.ambient from
    sum_mem fun i _ => hz i) ht
  intro n
  rw [← map_sum, ← map_sum, ← G.part_sum (fun i _ => hz i)]
  change _ ∈ tolerance φ hφ he
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map, hp, map_zero]

theorem ultra_part_zero
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (PowerSeries.coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (PowerSeries.coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (n : ℕ) :
    HasSum (fun i => φ (PowerSeries.coeff n (G.split.part (z i)))) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [G.uniform_project φ hφ hz hu hs hd he] with s h
  rw [dist_zero_right]
  exact h n

end Turns.Decay.PoleGroup
