import Turns.CycleTraceSelection
import Turns.CycleTraceLowActive

/-! # Summing the marked words at the first two poles -/

noncomputable section
namespace Turns.Leading.TraceWord
open Finset
variable {n k : ℕ}

theorem low_kernel (w : Rooted n) (hv : Low.Valid k w.val) :
    (kernel ⟨n,w,0⟩).coeff (-((k+1:ℕ):ℤ)) =
    ((axisNumerator (k+2) : ℤ) - 2 * axisNumerator (k+1)) * Low.c w.val := by
  have he := top_word w (by simp [hv.1])
  rw [show pole w.val = k from hv.pole_eq] at he
  rw [he, Low.c, ← Fintype.prod_ite_eq' 0
    (fun _ : Fin 3 => (axisNumerator (k+2) : ℤ) - 2 * axisNumerator (k+1)),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp [topFactor, fastRoot, hv.1, hv.a_zero, hv.b_zero]
  · simp [topFactor, hv.a_ne hj, hj]

variable {F : Type*} [NormedField F]

theorem low_term (w : Rooted n) (hk : k = 1 ∨ k = 2) (x : Parameters F) :
    selectedSum x k ⟨n,w,0⟩ =
      (((axisNumerator (k+2) : ℤ) - 2 * axisNumerator (k+1) : ℤ) : F) *
        Low.term k x.α x.κ w.val := by
  have hk8 : k ≠ 8 := by omega
  have hsel : selected k ⟨n,w,0⟩ ↔
      ¬ (mkIndex w.val 0).extra ∧ (active w.val).card = k+1 := by
    rw [selected, removed, index_zero, ite_eq_right hk8, TraceIndex.weight]
    rfl
  by_cases hv : Low.Valid k w.val
  · have hs := hsel.mpr ⟨hv.no_extra,hv.2.1⟩
    rw [selectedSum, Set.indicator_of_mem hs, contribution, index_zero, low_kernel w hv,
      hv.traceProduct, Low.term, ite_eq_left hv, Int.cast_mul]
    ring
  rw [Low.term, ite_eq_right hv, mul_zero]
  by_contra h
  obtain ⟨hs,ht⟩ := selected_ne h
  obtain ⟨hne,ha⟩ := hsel.mp hs
  obtain ⟨hp,hh⟩ := pole_of_contribution ht
  have h₀ := hh (hp.antisymm (pole_le_low w.val ha))
  have hn := right_ne_zero_of_mul ht
  rw [index_zero] at hn
  exact hv (Low.valid_of_trace w ha hp hne h₀ hn)

theorem sum_low (x : Parameters F) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    HasSum (selectedSum x k) (2 * (k : F) * singleAxisForm k x.α x.κ) := by
  classical
  let s : Finset Index := (range 6).sigma (fun n => univ ×ˢ ({0} : Finset (Fin 3 → ℕ)))
  have h : ∀ i ∉ s, selectedSum x k i = 0 := by
    rintro ⟨n,w,d⟩ hn
    by_contra h
    have hd : d = 0 := selected_slow (selected_ne h).1
    subst d
    simp [s] at hn
    rw [low_term w hk, Low.term_zero_of_long hk hn, mul_zero] at h
    contradiction
  have hs : HasSum (selectedSum x k) (∑ i ∈ s, selectedSum x k i) := hasSum_sum_of_ne_finset_zero h
  have he : ∑ i ∈ s, selectedSum x k i =
      (((axisNumerator (k+2) : ℤ) - 2 * axisNumerator (k+1) : ℤ) : F) * Low.form k x.α x.κ := by
    dsimp [s]
    rw [sum_sigma, Low.form, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [sum_product, mul_sum]
    exact sum_congr rfl (fun w _ => by rw [sum_singleton, low_term w hk])
  rw [he, Low.form_eq hk, axisNumerator_succ, axisNumerator_succ] at hs
  unfold singleAxisForm
  rcases hk with rfl | rfl <;> norm_num [Nat.choose] at hs ⊢ <;> convert hs using 1; ring

end Turns.Leading.TraceWord
