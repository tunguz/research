import Magnetization.PinSetup

/-! Double induction on the graph and then the support of the real fields. -/

namespace Magnetization

variable {V : Type*} [DecidableEq V] {J : V → V → ℝ}

/-- One-site induction step. The second hypothesis also permits removal
of all phases away from the chosen vertex. -/
def PinStep (J : V → V → ℝ) : Prop :=
  ∀ (s : Finset V) (v : V), v ∉ s → ∀ z : V → ℂ,
    (∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1) → 0 < ‖z v‖ → ‖z v‖ < 1 →
    HalfOn J s (pinned J v z) →
    ((∃ i ∈ s, ‖z i‖ < 1) → ∀ w : V → ℂ, (∀ i ∈ s, ‖w i‖ = ‖z i‖) →
       ∀ u : ℂ, ‖u‖ = 1 → HalfOn J (insert v s) (Function.update w v u)) →
    HalfOn J (insert v s) z

omit [DecidableEq V] in
theorem pin_disk (hJ : ∀ i j, 0 < J i j ∧ J i j < 1) {v i : V} {z : V → ℂ}
    (hi : 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1) :
    0 < ‖pinned J v z i‖ ∧ ‖pinned J v z i‖ < 1 := by
  rw [pinned, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ i v).1]
  exact ⟨mul_pos hi.1 (hJ i v).1,
    (mul_le_of_le_one_left (hJ i v).1.le hi.2).trans_lt (hJ i v).2⟩

theorem pin_induction (hJ : ∀ i j, 0 < J i j ∧ J i j < 1) (hstep : PinStep J)
    (s : Finset V) (z : V → ℂ) (hz : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1)
    (hstrict : ∃ i ∈ s, ‖z i‖ < 1) : HalfOn J s z := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    generalize hs : s.filter (fun i ↦ ‖z i‖ < 1) = t
    induction t using Finset.strongInductionOn generalizing z with
    | _ t it =>
      obtain ⟨v, hv, hv'⟩ := hstrict
      obtain ⟨s, hs₀, rfl⟩ : ∃ a : Finset V, v ∉ a ∧ s = insert v a :=
        ⟨s.erase v, Finset.notMem_erase _ _, (Finset.insert_erase hv).symm⟩
      have hi : ∀ i ∈ s, 0 < ‖z i‖ ∧ ‖z i‖ ≤ 1 :=
        fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
      refine hstep s v hs₀ z hi (hz v (Finset.mem_insert_self _ _)).1 hv' ?_ ?_
      · rcases s.eq_empty_or_nonempty with rfl | ⟨i, his⟩
        · exact fun _ h ↦ False.elim (Finset.notMem_empty _ h)
        exact ih s (Finset.ssubset_insert hs₀) (pinned J v z)
          (fun j hj ↦ ⟨(pin_disk hJ (hi j hj)).1, (pin_disk hJ (hi j hj)).2.le⟩)
          ⟨i, his, (pin_disk hJ (hi i his)).2⟩
      · rintro ⟨i, his, his'⟩ w hw u hu
        let a := Function.update w v u
        have ha : ∀ j ∈ s, ‖a j‖ = ‖z j‖ := by
          intro j hj
          rw [show a j = w j from Function.update_of_ne (by rintro rfl; contradiction) _ _, hw j hj]
        have hav : ‖a v‖ = 1 := by simp [a, hu]
        refine it ((insert v s).filter (fun j ↦ ‖a j‖ < 1)) ?_ a ?_
          ⟨i, Finset.mem_insert_of_mem his, by rwa [ha i his]⟩ rfl
        · rw [← hs]
          refine ⟨?_, ?_⟩
          · intro j hj
            obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hj
            rcases Finset.mem_insert.mp hm with rfl | h
            · exact False.elim (hl.ne hav)
            · exact Finset.mem_filter.mpr ⟨hm, (ha j h) ▸ hl⟩
          · intro hsub
            have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_insert_self v s, hv'⟩)
            exact (Finset.mem_filter.mp hmem).2.ne hav
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | h
          · exact ⟨by rw [hav]; norm_num, hav.le⟩
          · rw [ha j h]
            exact hi j h

end Magnetization
