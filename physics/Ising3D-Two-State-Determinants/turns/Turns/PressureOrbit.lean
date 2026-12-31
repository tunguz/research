import Turns.PressureQuotient
import Ising.Shared.Lattice.Series.LowOrder
import Ising.Shared.Lattice.Series.HalfSeriesMul
import Ising.Shared.Lattice.Series.HtLogBridge

/-!
# Even edge sets in the quotient by cyclic axis rotation

A site on the main diagonal is fixed by rotation, so its degree in the
lift is three times its degree in the quotient. The factor is odd and
therefore preserves the parity test. All other sites have orbit size three.
-/

namespace Turns.Pressure
open Ising3D Finset

private theorem orbit_weight (x y : Site) :
    (if x = y then 1 else 0) + (if x = cycSite y then 1 else 0) +
      (if x = cycSite (cycSite y) then 1 else 0) =
    (if cycSite y = y then 3 else 1) *
      (if x = y ∨ x = cycSite y ∨ x = cycSite (cycSite y) then 1 else 0 : ℕ) := by
  by_cases hy : cycSite y = y
  · by_cases h : x = y <;> simp [h, hy]
  have h1 : cycSite (cycSite y) ≠ y := by
    intro h
    apply hy
    exact (congrArg cycSite h).symm.trans (cycSite_three y)
  have h2 : cycSite (cycSite y) ≠ cycSite y := fun h ↦ hy (cycSite_injective h)
  by_cases h0 : x = y
  · simp [h0, hy, Ne.symm hy, Ne.symm h1]
  by_cases h3 : x = cycSite y
  · simp [h3, hy, Ne.symm h2]
  simp [h0, h3, hy]

private theorem degree_lift {m : ℕ} {F : Finset Bond} (hF : F ⊆ R m) (y : Site) :
    bondDegree (lift F) y =
      bondDegree F y + bondDegree F (cycSite y) + bondDegree F (cycSite (cycSite y)) := by
  obtain ⟨h01, h012⟩ := lift_disjoint hF
  have h1 := bondDegree_image_cycBond F (cycSite (cycSite y))
  rw [cycSite_three] at h1
  have h2 := bondDegree_image_cycBond (F.image cycBond) (cycSite (cycSite y))
  rw [cycSite_three, bondDegree_image_cycBond, image_image] at h2
  rw [lift, bondDegree_union_of_disjoint h012, bondDegree_union_of_disjoint h01, h1, h2]
  omega

private theorem even_factor (y : Site) (n : ℕ) :
    Even ((if cycSite y = y then 3 else 1) * n) ↔ Even n := by
  split <;> simp only [even_iff_two_dvd] <;> omega

/-- A quotient vertex receives one incidence per endpoint of each representative.
In particular a loop contributes two to its degree. -/
theorem even_lift_iff {m : ℕ} {F : Finset Bond} (hF : F ⊆ R m) (label : Site → ℕ)
    (h : ∀ x ∈ box (fun _ ↦ m), ∀ y ∈ box (fun _ ↦ m),
      label x = label y ↔ x = y ∨ x = cycSite y ∨ x = cycSite (cycSite y)) :
    IsEvenSet (lift F) ↔ ∀ v : ℕ, Even (∑ b ∈ F,
      ((if label b.1 = v then 1 else 0) + if label (b.1 + unitVec b.2) = v then 1 else 0) : ℕ) := by
  let deg (v : ℕ) : ℕ := ∑ b ∈ F,
    ((if label b.1 = v then 1 else 0) + if label (b.1 + unitVec b.2) = v then 1 else 0)
  have hd (y : Site) (hy : y ∈ box (fun _ ↦ m)) :
      bondDegree (lift F) y = (if cycSite y = y then 3 else 1) * deg (label y) := by
    unfold deg
    rw [degree_lift hF, bondDegree_eq_sum, bondDegree_eq_sum, bondDegree_eq_sum,
      ← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    obtain ⟨hl, hr⟩ := mem_bonds_iff.mp (mem_filter.mp (hF hb)).1
    simp only [mul_add, h b.1 hl y hy, h (b.1 + unitVec b.2) hr y hy,
      ← orbit_weight b.1 y, ← orbit_weight (b.1 + unitVec b.2) y]
    ac_rfl
  change IsEvenSet (lift F) ↔ ∀ v, Even (deg v)
  rw [← forall_even_bondDegree_iff (lift_subset hF)]
  constructor
  · intro he v
    by_cases hv : ∃ y ∈ box (fun _ ↦ m), label y = v
    · obtain ⟨y, hy, rfl⟩ := hv
      have hy' := he y hy
      rwa [hd y hy, even_factor] at hy'
    push Not at hv
    have hz : deg v = 0 := by
      refine sum_eq_zero fun b hb ↦ ?_
      obtain ⟨hl, hr⟩ := mem_bonds_iff.mp (mem_filter.mp (hF hb)).1
      simp [hv _ hl, hv _ hr]
    rw [hz]
    exact Even.zero
  · intro he y hy
    rw [hd y hy, even_factor]
    exact he _

end Turns.Pressure
