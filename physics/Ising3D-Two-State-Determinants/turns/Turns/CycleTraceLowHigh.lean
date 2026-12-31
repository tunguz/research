import Turns.CycleTraceLowActive

/-!
# The pure tenth-degree trace words at pole eight

With zero slow degree, no slow-to-slow steps and no exits from the
active state, every position is active. The pole order and the count
of off-diagonal transitions then force exactly two rooted words.
-/
namespace Turns.Leading.High

open Finset TraceWord CyclicAlgebra

variable {n : ℕ} {w : Rooted n}

def Valid (w : Rooted n) : Prop :=
  (mkIndex w.val 0).countα + (mkIndex w.val 0).countξ = 0 ∧
  (mkIndex w.val 0).countγ = 10 ∧
  ¬ (mkIndex w.val 0).extra ∧
  8 ≤ poleBound (activeWord (active w.val) (axis ∘ w.val))

def alt (h : Fin 3) : Rooted 9 := ⟨fun i => .inl (alternating 0 h i), rfl⟩

private theorem allActive {u : TraceIndex} (hξ : u.countξ = 0) (he : ¬ u.extra) :
    u.active = univ := by
  have hU : (u.active ∪ u.before)ᶜ = ∅ := by
    rw [← card_eq_zero]
    rw [← card_filter_add_card_filter_not (fun i => u.axis i = u.axis (u.next i))]
    have h3 : u.count₃ = 0 := by by_contra h; exact he (Or.inr (Or.inl h))
    have h4 : u.count₄ = 0 := by by_contra h; exact he (Or.inr (Or.inr h))
    exact congrArg₂ (· + ·) h3 h4
  have hsub : u.before ⊆ u.active := by
    have heξ : #(u.before \ u.active) = 0 := (xi_eta_counts u.active u.next).symm.trans hξ
    intro i hi
    by_contra hn
    exact (card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hi,hn⟩⟩).ne' heξ
  rw [union_eq_left.mpr hsub] at hU
  apply eq_univ_iff_forall.mpr
  intro i
  by_contra hn
  exact (eq_empty_iff_forall_notMem.mp hU i) (mem_compl.mpr hn)

theorem Valid.all_active (hv : Valid w) : active w.val = univ :=
  allActive (u := mkIndex w.val 0) (Nat.eq_zero_of_add_eq_zero_left hv.1) hv.2.2.1

theorem Valid.length (hv : Valid w) : n = 9 := by
  have h := (mkIndex w.val 0).weight
  rw [hv.1, hv.2.1] at h
  change (0:ℕ) + 10 = (active w.val).card at h
  rw [hv.all_active, card_univ, Fintype.card_fin] at h
  omega

theorem Valid.left (hv : Valid w) (i : Fin (n+1)) : w.val i = .inl (axis (w.val i)) := by
  have hi : i ∈ active w.val := hv.all_active ▸ mem_univ i
  rw [Low.mem_active] at hi
  cases he : w.val i with
  | inl j => rfl
  | inr j => simp [he] at hi

private theorem distinct {u : TraceIndex} (ha : u.active = univ) (hα : u.countα = 0)
    (i : Fin u.len) : u.axis i ≠ u.axis (u.next i) := by
  intro heq
  have hi : i ∈ u.active ∩ u.before := by simp [TraceIndex.before, beforeActive, ha]
  exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, heq⟩⟩).ne' hα

theorem Valid.distinct_axes (hv : Valid w) (i : Fin (n+1)) :
    axis (w.val i) ≠ axis (w.val (i+1)) :=
  distinct (u := mkIndex w.val 0) hv.all_active (Nat.eq_zero_of_add_eq_zero_right hv.1) i

private theorem pole_all (z : Word n) (ha : active z = univ) :
    poleBound (activeWord (active z) (axis ∘ z)) = poleBound (axis ∘ z) := by
  let e : Fin (active z).card ≃ Fin (n+1) :=
    (active z).equivFin.symm.trans
      { toFun := fun i => i.val
        invFun := fun i => ⟨i,by simp [ha]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  apply sum_congr rfl
  intro j _
  have h : visits (activeWord (active z) (axis ∘ z)) j = visits (axis ∘ z) j := by
    apply card_equiv e
    intro i
    simp only [mem_filter, mem_univ, true_and]
    rfl
  rw [h]

theorem Valid.pure {w : Rooted 9} (hv : Valid w) : PureTen (axis ∘ w.val) :=
  ⟨hv.distinct_axes, hv.2.2.2.trans_eq (pole_all w.val hv.all_active)⟩

private theorem active_iff (z : Word n) :
    active z = univ ↔ ∀ i, z i = .inl (axis (z i)) := by
  rw [eq_univ_iff_forall]
  apply forall_congr'
  intro i
  rw [Low.mem_active]
  cases z i <;> simp [axis]

private theorem noαξ {u : TraceIndex} (ha : u.active = univ)
    (hd : ∀ i, u.axis i ≠ u.axis (u.next i)) : u.countα + u.countξ = 0 := by
  have hb : u.before = univ := by ext i; simp [TraceIndex.before, beforeActive, ha]
  have hn : u.countα = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro i hi
    exact hd i (mem_filter.mp hi).2
  simp [hn, TraceIndex.countξ, hb]

theorem valid_of_pure (w : Rooted 9) (hl : ∀ i, w.val i = .inl (axis (w.val i)))
    (hp : PureTen (axis ∘ w.val)) : Valid w := by
  have ha := (active_iff w.val).mpr hl
  have he := noαξ (u := mkIndex w.val 0) ha hp.1
  refine ⟨he, ?_, Low.no_extra_of_isolated (fun _ => Or.inl (by simp [ha])),
    hp.2.trans_eq (pole_all w.val ha).symm⟩
  have hw := (mkIndex w.val 0).weight
  rw [he, zero_add] at hw
  exact hw.trans (by change (active w.val).card = 10; rw [ha, card_univ]; rfl)

theorem valid_alt {j : Fin 3} (hj : j ≠ 0) : Valid (alt j) :=
  valid_of_pure _ (fun _ => rfl) (pureTen_alternating hj.symm)

theorem valid_iff (w : Rooted 9) : Valid w ↔ w = alt 1 ∨ w = alt 2 := by
  constructor
  · intro hv
    have hh := hv.pure.alternates
    have hj := hv.pure.first_ne
    simp only [Function.comp_apply, w.property] at hh hj
    let j := axis (w.val 1)
    have he : w = alt j := by
      apply Subtype.ext
      funext i
      exact (hv.left i).trans (congrArg Sum.inl (congrFun hh i))
    have : j = 1 ∨ j = 2 := by unfold j; omega
    rcases this with h | h
    · exact Or.inl (h ▸ he)
    · exact Or.inr (h ▸ he)
  · rintro (rfl | rfl) <;> exact valid_alt (by decide)

theorem Valid.traceProduct {F : Type*} [NormedField F] (hv : Valid w) (x : Parameters F) :
    (mkIndex w.val 0).traceProduct x = x.γ ^ 10 := by
  rw [Low.block_product]
  have hd (i j : Axis) (h : i ≠ j) : x.block (.inl i) (.inl j) = x.γ := by
    fin_cases i <;> fin_cases j <;> simp_all [Parameters.block, M, D, H]
  have he (i : Fin (n+1)) : x.block (w.val i) (w.val (i+1)) = x.γ := by
    conv_lhs => lhs; rw [hv.left i]
    conv_lhs => rhs; rw [hv.left (i+1)]
    exact hd _ _ (hv.distinct_axes i)
  simp_rw [he, prod_const, card_univ, Fintype.card_fin, hv.length]

end Turns.Leading.High
