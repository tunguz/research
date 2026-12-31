import Turns.CycleTraceSelection
import Turns.CycleTraceLowHighTop

/-! # Exact eighth selected sum over all marked words and all slow degrees -/

namespace Turns.Leading.TraceWord
open Finset

variable {F : Type*} [NormedField F]

private def eighth (j : Fin 3) : Index := ⟨9, High.alt j, 0⟩

private theorem eighth_ne : eighth 1 ≠ eighth 2 := by
  intro h
  exact High.alt_ne (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2))

/-- Any nonzero summand has no slow labels or slow straight factors,
and must be one of the two alternating rooted words. -/
private theorem eighth_support {i : Index} {x : Parameters F}
    (h : selectedSum x 8 i ≠ 0) : i = eighth 1 ∨ i = eighth 2 := by
  obtain ⟨n,w,d⟩ := i
  obtain ⟨hs,hc⟩ := selected_ne h
  have hd : d = 0 := selected_slow hs
  subst d
  have hp : 8 ≤ pole w.val := (pole_of_contribution hc).1
  rw [selected, index_zero, removed, ite_eq_left rfl] at hs
  have hv : High.Valid w := ⟨hs.2.1,hs.2.2,hs.1,hp⟩
  obtain rfl : n = 9 := hv.length
  rcases (High.valid_iff w).mp hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem eighth_value (x : Parameters F) {j : Fin 3} (hj : j ≠ 0) :
    selectedSum x 8 (eighth j) = 7840 * x.γ ^ 10 := by
  have hv := High.valid_alt hj
  have hs : selected 8 (eighth j) := by
    rw [selected, eighth, index_zero, removed, ite_eq_left rfl]
    exact ⟨hv.2.2.1,hv.1,hv.2.1⟩
  rw [selectedSum, Set.indicator_of_mem hs, contribution, eighth, index_zero, hv.traceProduct]
  change ((kernel ⟨9, High.alt j, 0⟩).coeff (-9) : F) * _ = _
  rw [hv.kernel_eq, Int.cast_ofNat]

/-- Recover the factor 2k at k = 8. No truncation of the word length
or the slow degree is assumed in this equality. -/
theorem sum_eight (x : Parameters F) :
    HasSum (selectedSum x 8) (2 * ((8 : ℕ) : F) * twoAxisForm x.γ) := by
  classical
  have he : (∑ i ∈ {eighth 1, eighth 2}, selectedSum x 8 i) =
      2 * ((8 : ℕ) : F) * twoAxisForm x.γ := by
    rw [sum_pair eighth_ne, eighth_value _ (by decide), eighth_value _ (by decide),
      twoAxisForm_eq, Nat.cast_ofNat]
    ring
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  by_contra hn
  exact hi (by simpa using eighth_support hn)

end Turns.Leading.TraceWord
