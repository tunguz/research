import Turns.CycleBoth
import Turns.CycleScaleRows

/-! # In a straight residue at a pole exactly one label is a unit -/

noncomputable section
namespace Turns.CycleBoth
open CycleScale CyclicDescent Walk

theorem not_both {q : ℚ} (hq : q ≠ 0) {s : O} {p : Fin 7 → O}
    (hs : s ≠ 0) (hp : ¬ IsUnit s)
    (h : ∀ k : Fin 7, 2 ≤ k.val → ρ (p k) = 0)
    (hm : ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
      6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n)
    (ha : IsUnit (p 0)) (hb : IsUnit (p 1)) : False := by
  have hzero := model_zero_of_pole ha hb
    (fun k hk => pow_dvd ((rho_zero _).mp (h k hk))) (pow_dvd hp) (pressure_rows hq hm)
  have ht := hm 4 (by decide)
  rw [hzero, map_zero, Euler.z_table_le_twelve 4 (by decide),
    show Residue.pressure 4 = 1 by decide, Int.cast_one, mul_one] at ht
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    ((map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr (div_ne_zero (by norm_num) hq)))
    (pow_ne_zero 4 ((map_ne_zero_iff _ hi).mpr hs)) ht.symm

theorem one_active {q : ℚ} (hq : q ≠ 0) {s : O} {p : Fin 7 → O}
    (hs : s ≠ 0) (hp : ¬ IsUnit s) (hu : ∃ j, IsUnit (p j))
    (h : ∀ k : Fin 7, 2 ≤ k.val → ρ (p k) = 0)
    (hm : ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
      6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n) :
    (IsUnit (p 0) ∧ ρ (p 1) = 0) ∨ (IsUnit (p 1) ∧ ρ (p 0) = 0) := by
  have hn := not_both hq hs hp h hm
  obtain ⟨j,hj⟩ := hu
  have hj' : j = 0 ∨ j = 1 := by
    by_contra hh
    exact (rho_zero _).mp (h j (by omega)) hj
  rcases hj' with rfl | rfl
  · exact .inl ⟨hj, (rho_zero _).mpr (hn hj)⟩
  · exact .inr ⟨hj, (rho_zero _).mpr (fun h₀ => hn h₀ hj)⟩

end Turns.CycleBoth
