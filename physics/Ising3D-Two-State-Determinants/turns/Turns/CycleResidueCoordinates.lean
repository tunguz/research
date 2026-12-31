import Turns.CycleResidueInterface
import Turns.CycleExcept

/-!
# Diagonal-coordinate descent and the exceptional point

When the square root of minus one has been oriented by the two reversal
entries, only a factor of two has to be inverted.
-/

noncomputable section
namespace Turns.CycleResidue
open Residue

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [CharP K 3]

theorem coordinates {i : R} (p : Fin 7 → R) (ht : IsUnit (2 : R))
    (hi : i^2 = -1) (hrev : p 3 = i * p 2) :
    ∃ z : Var → R, Coordinates p i z := by
  obtain ⟨r,hr⟩ := ht.exists_right_inv
  let z : Var → R
    | .a => r * (p 0 + p 1)
    | .b => r * i * (p 1 - p 0)
    | .x => r * (p 4 + p 5)
    | .y => r * i * (p 5 - p 4)
    | .c => r * (1+i) * p 2
    | .d => p 6 ^ 2
  refine ⟨z, hi, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp [z]
    linear_combination -p 0 * hr + r * (p 0 - p 1) * hi
  · dsimp [z]
    linear_combination -p 1 * hr + r * (p 1 - p 0) * hi
  · dsimp [z]
    linear_combination -p 2 * hr + r * p 2 * hi
  · dsimp [z]
    linear_combination hrev - i * p 2 * hr - r * p 2 * hi
  · dsimp [z]
    linear_combination -p 4 * hr + r * (p 4 - p 5) * hi
  · dsimp [z]
    linear_combination -p 5 * hr + r * (p 5 - p 4) * hi

variable {ρ : R →+* K} {p : Fin 7 → R} {i : R} {z : Var → R}

omit [CharP K 3] in
private theorem offdiag (h : Coordinates p i z) (hd : ρ (z .d) = 0) :
    ρ (p 6) = 0 := by
  rw [← h.h6, map_pow] at hd
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hd

theorem straight_of_finite [IsDomain R] [CharZero R] {s : R}
    (h : Coordinates p i z) (hs : (∃ e : ℕ, (3:R) ∣ s ^ e) ∨ ρ s ≠ 0)
    (hm : Euler.PressureRows s
      (PowerSeries.mk (fun n => if n = 0 then 0 else -Walk.moment (CyclicDescent.model p) n)))
    {rows : ℕ → Poly} (hc : Certificates rows) (hr : FiniteMatch rows (ρ ∘ z)) :
    ρ (p 2) = 0 ∧ ρ (p 3) = 0 ∧ ρ (p 4) = 0 ∧ ρ (p 5) = 0 ∧ ρ (p 6) = 0 := by
  rcases finite_split hc hr with ha | ha
  · simp only [Straight, Function.comp_apply] at ha
    obtain ⟨hc',hx,hy,hd⟩ := ha
    exact ⟨by simp [h.h2,hc'], by simp [h.h3,hc'], by simp [h.h4,hx,hy],
      by simp [h.h5,hx,hy], offdiag h hd⟩
  · simp only [Exceptional, Function.comp_apply] at ha
    obtain ⟨hc',ha,hb,hx,hy,hd⟩ := ha
    exfalso
    apply CycleExcept.exclude ρ p (z .c) i h.hi hc' _ _ _ _ _ _ (offdiag h hd) hs hm
    all_goals simp [h.h0,h.h1,h.h2,h.h3,h.h4,h.h5,ha,hb,hx,hy]
    all_goals ring

end Turns.CycleResidue
