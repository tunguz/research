import Turns.ReversalDecaySplit

/-!
# Vanishing of the grouped pole projection at every precision

The number of Taylor coefficients retained may depend on the precision
and on the partial sum. Pole orders in that partial sum can be arbitrarily
large. Only the bound on the omitted summands is uniform in Taylor degree.
-/

noncomputable section
namespace Turns.Decay.PoleGroup
open scoped PowerSeries Polynomial
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R]
  (G : PoleGroup R)

theorem part_of_split {F f : R⟦X⟧} (hf : f ∈ G.split.left)
    (hg : F - f ∈ G.split.right) : G.split.part F = f := by
  simpa using G.split.part_add hf hg

theorem part_sum {ι : Type*} {s : Finset ι} {z : ι → R⟦X⟧}
    (h : ∀ i ∈ s, z i ∈ G.split.ambient) :
    G.split.part (∑ i ∈ s, z i) = ∑ i ∈ s, G.split.part (z i) := by
  apply G.part_of_split
  · exact G.split.left.sum_mem fun i hi => (G.split.part_mem (h i hi)).1
  · rw [← Finset.sum_sub_distrib]
    exact G.split.right.sum_mem fun i hi => (G.split.part_mem (h i hi)).2

/-- The left summand disappears whenever the whole series reduces to a
polynomial. The target may be R modulo any ideal power. -/
theorem part_zero_mod (φ : R →+* S) {z : R⟦X⟧} (hz : z ∈ G.split.ambient)
    (h : FiniteTail (PowerSeries.map φ z)) :
    PowerSeries.map φ (G.split.part z) = 0 := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim _ _
  obtain ⟨hf,hg⟩ := G.split.part_mem hz
  obtain ⟨A,hA,hp⟩ := G.left_iff.mp hf
  obtain ⟨B,hB,hr⟩ := G.right_iff.mp hg
  obtain ⟨p,hz'⟩ := h.polynomial
  have hf := hp.map (G.lead A hA) φ
  have hr' := hr.map φ
  rw [map_sub] at hr'
  have hpol : Regular (B.map φ) (PowerSeries.map φ z) := by
    rw [hz']; exact Regular.polynomial _
  have hreg := hpol.sub hr'
  rw [sub_sub_cancel] at hreg
  refine hf.zero_of_regular hreg ((G.coprime A hA B hB).map (mapRingHom φ)) ?_ ?_
  · rw [leadingCoeff_map_eq_of_isUnit_leadingCoeff φ (G.lead A hA)]
    exact (G.lead A hA).map φ
  · rw [coeff_map]
    exact (G.base A hA).map φ

/-- Precision is preserved coefficientwise by projection. -/
theorem part_congr (φ : R →+* S) {z w : R⟦X⟧} (hz : z ∈ G.split.ambient)
    (hw : w ∈ G.split.ambient) (h : PowerSeries.map φ z = PowerSeries.map φ w) :
    PowerSeries.map φ (G.split.part z) = PowerSeries.map φ (G.split.part w) := by
  have he := G.part_zero_mod φ (G.split.ambient.sub_mem hz hw) (by
    rw [map_sub,h,sub_self]
    exact ⟨0,fun _ _ => map_zero _⟩)
  obtain ⟨h₁,h₂⟩ := G.split.part_mem hz
  obtain ⟨h₃,h₄⟩ := G.split.part_mem hw
  have hpart := G.part_of_split (F := z-w) (G.split.left.sub_mem h₁ h₃)
    (by rw [sub_sub_sub_comm]; exact G.split.right.sub_mem h₂ h₄)
  rwa [hpart,map_sub,sub_eq_zero] at he

/-- At each precision the high coefficients of sufficiently late partial sums
vanish. No completeness assumption is required. -/
theorem part_eventual {I : Ideal R} {z : ℕ → R⟦X⟧}
    (hz : ∀ i, z i ∈ G.split.ambient)
    (ht : ∀ d : ℕ, ∃ N, ∀ m ≥ N,
      FiniteTail (PowerSeries.map (Ideal.Quotient.mk (I ^ d)) (∑ i ∈ Finset.range m, z i)))
    (n : ℕ) :
    HasAdicSum I (fun i => PowerSeries.coeff n (G.split.part (z i))) 0 := by
  intro d
  obtain ⟨N,hN⟩ := ht d
  refine ⟨N,fun m hm => ?_⟩
  have he := G.part_zero_mod (Ideal.Quotient.mk (I ^ d))
    (show (∑ i ∈ Finset.range m, z i) ∈ G.split.ambient from sum_mem fun i _ => hz i) (hN m hm)
  rw [G.part_sum (fun i _ => hz i)] at he
  rw [← map_sum, ← PowerSeries.coeff_map, he, map_zero, map_zero]

theorem part_hasSum_zero {I : Ideal R} {z : ℕ → R⟦X⟧} {f : R⟦X⟧}
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hu : ∀ d : ℕ, ∃ N, ∀ i ≥ N, ∀ n, PowerSeries.coeff n (z i) ∈ I ^ d)
    (hs : ∀ n, HasAdicSum I (fun i => PowerSeries.coeff n (z i)) (PowerSeries.coeff n f))
    (hd : Decays I f) (n : ℕ) :
    HasAdicSum I (fun i => PowerSeries.coeff n (G.split.part (z i))) 0 := by
  apply G.part_eventual hz _ n
  intro d
  obtain ⟨N,hN⟩ := hu d
  refine ⟨N,fun m hm => ?_⟩
  have he : PowerSeries.map (Ideal.Quotient.mk (I ^ d)) (∑ i ∈ Finset.range m, z i) =
      PowerSeries.map (Ideal.Quotient.mk (I ^ d)) f := by
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,map_sum]
    exact (hs k).at_cutoff fun i hi => hN i (hm.trans hi) k
  rw [he]
  exact hd.reduce d

theorem log_part_hasSum_zero {I : Ideal R} {z : ℕ → R⟦X⟧} {f : R⟦X⟧} (e : ℕ)
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hu : ∀ i n, PowerSeries.coeff n (z i) ∈ I ^ (i - e * (1 + Nat.log 3 i)))
    (hs : ∀ n, HasAdicSum I (fun i => PowerSeries.coeff n (z i)) (PowerSeries.coeff n f))
    (hd : Decays I f) (n : ℕ) :
    HasAdicSum I (fun i => PowerSeries.coeff n (G.split.part (z i))) 0 :=
  G.part_hasSum_zero hz (uniform_of_log_bound e _ hu) hs hd n

end Turns.Decay.PoleGroup
