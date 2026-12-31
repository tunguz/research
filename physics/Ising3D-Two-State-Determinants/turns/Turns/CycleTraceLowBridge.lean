import Turns.CycleTraceLow

/-!
# Relating isolated excursions to the actual cyclic trace product

If the pole bound is attained at weight k + 1, every active axis agrees
with the initial active axis. Each inactive position then has an active
predecessor and successor when the slow block is absent. Its two matrix
entries contribute ξη times a product of opposite signs, giving κ.
-/

namespace Turns.Leading.Low

open Finset TraceWord CyclicAlgebra

variable {n k : ℕ} {w : Word n} {F : Type*} [NormedField F]

theorem mem_active (w : Word n) (i : Fin (n+1)) :
    i ∈ active w ↔ (w i).isLeft := by simp [active]

theorem block_product (x : Parameters F) (w : Word n) :
    (mkIndex w 0).traceProduct x = ∏ i, x.block (w i) (w (i+1)) := by
  let st : Word n := fun i => (mkIndex w 0).state i
  have h (i : Fin (n+1)) : st i = w i := by
    change (if i ∈ active w then Sum.inl (axis (w i)) else Sum.inr (axis (w i))) = w i
    simp only [mem_active]
    cases w i <;> rfl
  rw [TraceIndex.traceProduct]
  change x.δ ^ 0 * (∏ i : Fin (n+1),
    x.block (st i) (st (i+1))) = _
  simp_rw [h, pow_zero, one_mul]

private theorem isolated {u : TraceIndex} (hne : ¬ u.extra) (i : Fin u.len) :
    i ∈ u.active ∨ u.next i ∈ u.active := by
  by_contra! h
  have hi : i ∈ (u.active ∪ u.before)ᶜ := by
    rw [mem_compl, mem_union]
    exact fun hh => hh.elim h.1 fun hb => h.2 (mem_filter.mp hb).2
  apply hne
  right
  by_cases heq : u.axis i = u.axis (u.next i)
  · left
    exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, heq⟩⟩).ne'
  · right
    exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, heq⟩⟩).ne'

theorem isolated_of_no_extra (hne : ¬ (mkIndex w 0).extra) (i : Fin (n+1)) :
    i ∈ active w ∨ i+1 ∈ active w :=
  isolated hne i

theorem valid_of_trace {x : Parameters F} (w : Rooted n)
    (ha : (mkIndex w.val 0).active.card = k + 1)
    (hp : k ≤ poleBound (activeWord (active w.val) (axis ∘ w.val)))
    (hne : ¬ (mkIndex w.val 0).extra) (h0 : (w.val 0).isLeft)
    (ht : (mkIndex w.val 0).traceProduct x ≠ 0) :
    Valid k w.val := by
  have hfirst := (mem_active w.val 0).mpr h0
  have hall (i : Fin (n+1)) (hi : i ∈ active w.val) : w.val i = .inl 0 := by
    have hh := leastWeight_constant hp ha
      ((active w.val).equivFin ⟨i,hi⟩) ((active w.val).equivFin ⟨0,hfirst⟩)
    have hz : axis (w.val i) = 0 := by simpa [activeWord, w.property] using hh
    rw [mem_active] at hi
    cases hwi : w.val i with
    | inl j => rw [hwi] at hz; exact congrArg Sum.inl hz
    | inr j => simp [hwi] at hi
  have hiso := isolated_of_no_extra hne
  refine ⟨hall 0 hfirst, ha, ?_, hiso⟩
  intro i
  by_cases hi : i ∈ active w.val
  · exact Or.inl (hall i hi)
  have hnext := hall (i+1) ((hiso i).resolve_left hi)
  right
  cases hwi : w.val i with
  | inl j => simp [mem_active, hwi] at hi
  | inr j =>
    refine ⟨j, rfl, ?_⟩
    intro hj
    apply ht
    rw [block_product]
    apply prod_eq_zero (mem_univ i)
    simp [hwi, hnext, hj, Parameters.block, M]

private def outFactor (x : Parameters F) : Axis ⊕ Axis → F :=
  Sum.elim (fun _ => 1) (fun h => x.η * K h 0)

private def inFactor (x : Parameters F) : Axis ⊕ Axis → F :=
  Sum.elim (fun _ => 1) (fun h => x.ξ * K 0 h)

private theorem Valid.entry (hv : Valid k w) (x : Parameters F) (i : Fin (n+1)) :
    x.block (w i) (w (i+1)) =
      (if i ∈ active w ∧ i+1 ∈ active w then x.α else 1) *
      (outFactor x (w i) * inFactor x (w (i+1))) := by
  have hi := hv.2.2.2 i
  rcases hv.2.2.1 i with e1 | ⟨j, e1, _⟩ <;>
    rcases hv.2.2.1 (i+1) with e2 | ⟨l, e2, _⟩ <;>
    simp [mem_active, e1, e2, Parameters.block, M, outFactor, inFactor] at hi ⊢

private theorem Valid.pair (hv : Valid k w) (x : Parameters F) (i : Fin (n+1)) :
    outFactor x (w i) * inFactor x (w i) = if i ∈ active w then 1 else x.κ := by
  rcases hv.2.2.1 i with e | ⟨j, e, hj⟩
  · simp [e, mem_active, outFactor, inFactor]
  simp only [mem_active, e, outFactor, inFactor, Sum.elim_inr, Sum.isLeft_inr,
    Bool.false_eq_true, ↓reduceIte, Parameters.κ]
  rw [mul_mul_mul_comm, K_return hj]
  ring

private theorem Valid.paired_count (hv : Valid k w) :
    #{i | i ∈ active w ∧ i+1 ∈ active w} = k+1 - (active w)ᶜ.card := by
  let B := beforeActive (active w) (Equiv.addRight 1)
  have hp : (univ.filter fun i => i ∈ active w ∧ i+1 ∈ active w) = active w ∩ B := by
    ext i
    simp only [B, beforeActive, mem_filter, mem_inter, mem_univ, true_and]
    rfl
  have he : B \ active w = (active w)ᶜ := by
    ext i
    rw [mem_sdiff, mem_compl]
    exact ⟨And.right, fun hi => ⟨mem_filter.mpr ⟨mem_univ _, (hv.2.2.2 i).resolve_left hi⟩, hi⟩⟩
  have hc := card_inter_add_card_sdiff (active w) B
  rw [show #(active w \ B) = #(B \ active w) from xi_eta_counts _ _, he, hv.2.1] at hc
  rw [hp]
  omega

theorem Valid.traceProduct (hv : Valid k w) (x : Parameters F) :
    (mkIndex w 0).traceProduct x = x.α ^ (k+1 - (active w)ᶜ.card) * x.κ ^ (active w)ᶜ.card := by
  rw [block_product]
  simp_rw [hv.entry x, prod_mul_distrib]
  have hin : (∏ i, inFactor x (w (i+1))) = ∏ i, inFactor x (w i) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n+1))) (fun i => inFactor x (w i))
  rw [hin, ← prod_mul_distrib]
  simp_rw [hv.pair x]
  simp [prod_ite, hv.paired_count, ← compl_eq_univ_sdiff, filter_notMem_eq_sdiff]

end Turns.Leading.Low
