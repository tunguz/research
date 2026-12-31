import Turns.CycleResidueInterface
import Turns.CycleScaleNorm
import Turns.PressureTwentyFour
import Turns.ReversalPolesVal

/-!
# Finite valuation split for the normalized cyclic transfer

Apply the same rational gap argument to the trace rows of the cyclic
family and reduce at the chosen place. This includes the exact divided
order-18 row, so no inverse of three is ever taken in the residue field.
-/

noncomputable section
namespace Turns.CycleResidue
open Residue CycleScale

private theorem close_int {x : O} {a : ℤ} (h : ‖ι x - (a : F)‖ < 1) :
    ρ x = (a : k) := by
  rw [← map_intCast ρ, ← sub_eq_zero, ← map_sub, ← norm_small, map_sub, map_intCast]
  exact h

theorem finite_match {Q : ℚ} {p : Fin 7 → O} {s : O} {z : Var → O} {rows : ℕ → Poly}
    (hs : s = 1 ∨ ¬ IsUnit s)
    (hz : Pressure.z 22 % 3 = 2)
    (hm : ∀ n : ℕ, 0 < n → ι (Walk.moment (CyclicDescent.model p) n) =
      6 * algebraMap ℚ F Q * Pressure.z n * ι s ^ n)
    (hr : TraceRows ρ rows p z) :
    FiniteMatch rows (ρ ∘ z) := by
  obtain ⟨T,U,hT,hU,he⟩ := hr
  let t : ℕ → F := fun n => (Q : F) * (Pressure.z n : F) * (ι s)^n
  have ht (n : ℕ) (hn : active 0 n) : ι (T n) = t n := by
    apply mul_left_cancel₀ (show (6 : F) ≠ 0 by norm_num)
    rw [← map_ofNat ι, ← map_mul, hT n hn, hm n (by have := hn.1; omega)]
    rw [map_ofNat]; simp [t, mul_assoc]
  have hu : 3 * ι U = t 18 - t 6 ^ 3 := by
    rw [← ht 18 ⟨by decide,by decide,by decide,by decide⟩,
      ← ht 6 ⟨by decide,by decide,by decide,by decide⟩,
      ← map_ofNat ι, ← map_mul, hU, map_sub, map_pow]
  have h4 : ‖t 4‖ ≤ 1 := by
    rw [← ht 4 ⟨by decide,by decide,by decide,by decide⟩]
    exact norm_integral _
  have hscale : ι s = 1 ∨ ‖ι s‖ < 1 := by
    rcases hs with h | h
    · exact Or.inl (by rw [h,map_one])
    · exact Or.inr ((norm_small _).mpr ((rho_zero _).mpr h))
  have act {skip n : ℕ} (h : active skip n) : active 0 n :=
    ⟨h.1,h.2.1,h.2.2.1,by have := h.1; omega⟩
  rcases Reversal.valuation_split norm_three Q (ι s) hscale t (ι U) (fun _ _ => rfl) hu h4 with
    ⟨_,_,q,hq,hr,hv⟩ | ⟨_,hr⟩ | ⟨_,hr,hv⟩
  · have hq' : ¬ 3 ∣ q := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      omega
    refine Or.inl ⟨q,hq',?_⟩
    intro n hn
    rw [he _ hn]
    by_cases h18 : n = 18
    · rw [ite_eq_left h18, target, ite_eq_left h18, map_intCast]
      exact close_int hv
    rw [ite_eq_right h18, Pressure.target_of_z22 hz q n hn.2.1, ite_eq_right h18, map_intCast]
    apply close_int
    rw [ht n hn]
    exact hr n hn.1
  · refine Or.inr (Or.inr ?_)
    intro n hn
    rw [he _ (act hn), ite_eq_right hn.2.2.2, zero_target, map_zero, ← norm_small, ht _ (act hn)]
    exact hr n hn.1
  · refine Or.inr (Or.inl ?_)
    intro n hn
    rw [he _ (act hn), zero_target, map_zero, ← norm_small]
    split
    · exact hv
    · rw [ht _ (act hn)]
      exact hr n (lt_of_le_of_ne hn.1 hn.2.2.2.symm)

end Turns.CycleResidue
