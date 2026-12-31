import Turns.PressureQuotient
import Turns.PressureOrbitData

/-!
# From transfer indices to cubic bond representatives

The sweep labels a first-direction bond by the three coordinates of its
initial site. The first coordinate has one fewer possible value, since
the final site must stay inside the free cube.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- The positively oriented bond starting at a site with nonnegative coordinates. -/
def srcBond (e : ℕ × ℕ × ℕ) : Bond :=
  (![↑e.1, ↑e.2.1, ↑e.2.2], 0)

theorem srcBond_inj : Function.Injective srcBond := by
  intro e f h
  have h₀ : (e.1 : ℤ) = f.1 := congrArg (fun b : Bond ↦ b.1 0) h
  have h₁ : (e.2.1 : ℤ) = f.2.1 := congrArg (fun b : Bond ↦ b.1 1) h
  have h₂ : (e.2.2 : ℤ) = f.2.2 := congrArg (fun b : Bond ↦ b.1 2) h
  exact Prod.ext (Int.ofNat_inj.mp h₀) (Prod.ext (Int.ofNat_inj.mp h₁) (Int.ofNat_inj.mp h₂))

theorem range_image_srcBond (m : ℕ) :
    (range (m-1) ×ˢ range m ×ˢ range m).image srcBond = R m := by
  ext ⟨x, d⟩
  rw [R, mem_filter, mem_bonds_iff, mem_box, mem_box, mem_image]
  constructor
  · rintro ⟨⟨a,b,c⟩, h, he⟩
    simp only [mem_product, mem_range] at h
    change ((![↑a, ↑b, ↑c] : Site), (0 : Fin 3)) = (x, d) at he
    cases he
    refine ⟨⟨?_, ?_⟩, rfl⟩
    all_goals intro j; fin_cases j <;> simp [unitVec] <;> omega
  · rintro ⟨⟨h₁, h₂⟩, hd⟩
    change d = 0 at hd
    subst d
    dsimp only at h₁ h₂
    have hx := h₁ 0
    have hy := h₁ 1
    have hz := h₁ 2
    have hx' := h₂ 0
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same] at hx'
    refine ⟨((x 0).toNat, (x 1).toNat, (x 2).toNat), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      omega
    · refine Prod.ext ?_ rfl
      funext j
      fin_cases j <;> simp [srcBond] <;> omega

/-- The transfer list has no repeated entry. -/
theorem sweepEdges_nodup (m : ℕ) (hm : m = 4 ∨ m = 5) : (sweepEdges m).Nodup := by
  rcases hm with rfl | rfl <;> decide +kernel

/-- The two transfer lists cover every representative in their respective cubes. -/
theorem sweepEdges_eq (m : ℕ) (hm : m = 4 ∨ m = 5) :
    (sweepEdges m).toFinset.image srcBond = R m := by
  have h : (sweepEdges m).toFinset = range (m - 1) ×ˢ range m ×ˢ range m := by
    rcases hm with rfl | rfl <;> decide +kernel
  rw [h, range_image_srcBond]

end Turns.Pressure
