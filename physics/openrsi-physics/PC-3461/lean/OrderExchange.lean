import OrderMode

/- Reflection changes the sign of the third derivative, and restoring
unit slope multiplies it by a nonzero constant. The integer is independent
of the choice of first axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

private theorem jet_rule {f φ : ℝ → ℝ} {c : ℝ} (d : ∀ t, HasDerivAt φ c t)
    (n : ℕ) {x : ℝ} (a : AnalyticAt ℝ f (φ x)) :
    AnalyticAt ℝ (iteratedDeriv n f) (φ x) ∧
      iteratedDeriv n (f ∘ φ) x=c^n*iteratedDeriv n f (φ x) := by
  induction n generalizing x with
  | zero => simpa using a
  | succ n ih =>
    have v := (ih a).1
    have i : iteratedDeriv n (f ∘ φ) =ᶠ[𝓝 x] fun y => c^n * iteratedDeriv n f (φ y) := by
      filter_upwards [(d x).continuousAt.eventually a.eventually_analyticAt] with y hy
      exact (ih hy).2
    simp only [iteratedDeriv_succ]
    refine ⟨v.deriv,?_⟩
    have j := (v.differentiableAt.hasDerivAt.comp x (d x)).const_mul (c^n)
    exact ((j.congr_of_eventuallyEq i).deriv).trans (by ring)

private theorem reflect_nodes (u : Root) {α : ℝ} (h : 0<α) :
    BijOn (fun t => extent u-t/α) (nodes (fun t => warp u (extent u-t/α)) (α*extent u))
      (nodes (warp u) (extent u)) := by
  let φ := fun t => extent u-t/α
  have d (t : ℝ) : HasDerivAt φ (-(1/α)) t :=
    ((hasDerivAt_id' t).div_const α).const_sub _
  have r (t : ℝ) (ht : t ∈ Ioo 0 (α*extent u)) : φ t ∈ Ioo 0 (extent u) :=
    ⟨sub_pos.mpr ((div_lt_iff₀ h).mpr (by rw [mul_comm]; exact ht.2)),
      sub_lt_self _ (div_pos ht.1 h)⟩
  have z (t : ℝ) (ht : t ∈ Ioo 0 (α*extent u)) :
      t ∈ nodes (warp u ∘ φ) (α*extent u) ↔ φ t ∈ nodes (warp u) (extent u) := by
    have m := r t ht
    have a := (family u (Ioo_subset_Icc_self m)).slice m
    have e := (jet_rule d 3 a).2
    have p := pg u (Ioo_subset_Icc_self m)
    have b : (-(1/α))^3 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero one_ne_zero h.ne'))
    simp only [nodes,mem_ofPred_eq,ht,m,true_and,e,Function.comp_apply,div_eq_zero_iff,
      mul_eq_zero,b,p.ne',false_or,or_false]
  refine ⟨fun t ht => (z t ht.1).mp ht,?_,?_⟩
  · intro t _ y _ eq
    exact (div_left_inj' h.ne').mp (by linarith)
  intro y hy
  let t := (extent u-y)*α
  have ht : t ∈ Ioo 0 (α*extent u) :=
    ⟨mul_pos (sub_pos.mpr hy.1.2) h,by
      unfold t
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (sub_lt_self _ hy.1.1) h⟩
  have e : φ t=y := by simp [φ,t,h.ne']
  exact ⟨t,(z t ht).mpr (e.symm ▸ hy),e⟩

theorem swap_invariant (u : Root) : order (swap u)=order u := by
  let r := extent u
  let p := (prof u).p
  have b : Negative.System (-1) 1 u.val.2.2 0 r (warp u) p (area u) := (prof u).sys
  have o : Opposite u.val.2.2 (u.val.1,u.val.2.1) (warp u r,p r) :=
    ⟨twist u,r,_,_,_,b,(prof u).slope,Prod.ext (prof u).first (prof u).second,rfl⟩
  have e := (unique_end u).unique o (Match.exchange u)
  have v := (NegativeReversal.reflect b).1
  let α := (derivWithin (fun x => area u (0+r-x)) (Icc 0 r) 0)⁻¹
  have h : 0<α := inv_pos.mpr v.la
  obtain ⟨j,l⟩ := NegativeNormalization.rebase v h
  have s := l.trans (inv_mul_cancel₀ v.la.ne')
  simp only [sub_zero,zero_add] at j s
  have m := physical (u:=swap u) j
    (by simpa only [zero_div,sub_zero] using! congrArg Prod.fst e)
    (by simpa only [zero_div,sub_zero] using! congrArg Prod.snd e) s
  have n := physical (u:=u) b (prof u).first (prof u).second (prof u).slope
  exact m.ncard_eq.trans ((reflect_nodes u h).ncard_eq.trans n.ncard_eq.symm)

#print axioms swap_invariant
end PC3461.Nodal
end
