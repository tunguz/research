import EvansPacketSystem
import EvansPrefixes

/-! A lower bound on all nonconstant prefix sums gives a lower bound
on the polynomial throughout [0,1], including where individual high
coefficients are negative. -/
open Finset Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Evans.Pack

def partials (N : ℕ) (F : Fin 20 → Fin 4 → ℝ) :=
  ∑ k, ∑ n, if 1 ≤ k.val+n.val ∧ k.val+n.val ≤ N then F k n else 0

private theorem geom (x : ℝ) (t m : ℕ) (q : ℝ) :
    (∑ j ∈ range m, x^(j+1)*(1-x) * (if 1 ≤ t ∧ t ≤ j+1 then q else 0)) =
      if 1 ≤ t ∧ t ≤ m then (x^t - x^(m+1))*q else 0 := by
  induction m with
  | zero => rw [sum_range_zero, ite_eq_right (by omega)]
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h : 1 ≤ t ∧ t ≤ m+1
    · rw [ite_eq_left h, ite_eq_left h]
      split
      · ring
      · have : t = m+1 := by omega
        rw [this]
        ring
    · have e : ¬ (1 ≤ t ∧ t ≤ m) := by omega
      simp [h,e]

private theorem reshuffle {ι κ : Type} [Fintype ι] [Fintype κ] (N : ℕ) (u : ℕ → ℝ)
    (v : ℕ → ι → κ → ℝ) :
    (∑ j ∈ range N, u j * (∑ i, ∑ k, v j i k)) =
      ∑ i, ∑ k, ∑ j ∈ range N, u j * v j i k := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem abel (F : Fin 20 → Fin 4 → ℝ) (x : ℝ) :
    (∑ k, ∑ n, F k n * x^(k.val+n.val)) =
      F 0 0 + ((∑ j ∈ range 22, x^(j+1)*(1-x)*partials (j+1) F) + x^23*partials 22 F) := by
  have he : F 0 0 = ∑ k, ∑ n, if (0:Fin 20) = k then
      if (0:Fin 4) = n then F k n else 0 else 0 := by
    simp
  rw [he, partials]
  unfold partials
  rw [reshuffle (ι := Fin 20) (κ := Fin 4) (u := fun j => x^(j+1)*(1-x))
    (v := fun j k n => if 1 ≤ k.val+n.val ∧ k.val+n.val ≤ j+1 then F k n else 0)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro n _
  rw [geom x (k.val+n.val) 22 (F k n)]
  by_cases h : k.val+n.val = 0
  · have hk : k = 0 := by omega
    have hn : n = 0 := by omega
    simp [hk, hn]
  · have h1 : 1 ≤ k.val+n.val ∧ k.val+n.val ≤ 22 := by omega
    rw [ite_eq_left h1, ite_eq_left h1]
    have hz : (if (0:Fin 20) = k then if (0:Fin 4) = n then F k n else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hz]
    ring

theorem prefix_positive (F : Fin 20 → Fin 4 → ℝ) (h0 : 0 ≤ F 0 0)
    (h : ∀ m : Fin 22, 1 ≤ partials (m.val+1) F) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x ≤ ∑ k, ∑ n, F k n * x^(k.val+n.val) := by
  have hh : x = (∑ j ∈ range 22, x^(j+1)*(1-x)*1) + x^23*1 := by
    have ht := geom x 1 22 1
    simp only [Nat.le_add_left, le_refl, and_self, show (1:ℕ) ≤ 22 by decide,
      ite_true, pow_one] at ht
    rw [ht]
    ring
  rw [abel]
  apply le_add_of_nonneg_of_le h0
  calc
    x = _ := hh
    _ ≤ _ := by
      refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (h 21) (pow_nonneg hx.1 _))
      intro j hj
      exact mul_le_mul_of_nonneg_left (h ⟨j,mem_range.mp hj⟩)
        (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr hx.2))

#print axioms prefix_positive
end PC3461.Evans.Pack
