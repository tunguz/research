import OrderResult

/- Relate the sign of the polynomial defect at each end to that of
the third derivative measured in one fixed orientation. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


theorem start (u : Root) : value u 0=jet 3 u 0 := by
  rw [value,clip_eq (left_mem_Icc.mpr zero_le_one),zero_mul]

theorem finish (u : Root) : value u 1=jet 3 u (extent u) := by
  rw [value,clip_eq (right_mem_Icc.mpr zero_le_one),one_mul]

theorem defect_jet (u : Root) :
    defect u=2*warp u 0*(prof u).p 0 * jet 2 u 0 := by
  have m := left_mem_Icc.mpr (pos u).le
  have g := (prof u).sys.pg 0 m
  have p := (prof u).sys.pp 0 m
  have d : jet 2 u 0=u.val.2.2 / (2*(prof u).g 0*(prof u).p 0) -
      2*(1-(prof u).g 0)*((prof u).p 0-(prof u).g 0) := by
    simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using!
      NegativeJet.second (prof u).sys (prof u).slope
  rw [defect,← (prof u).first,← (prof u).second,d,warp]
  field_simp
  ring

theorem start_defect (u : Root) : 0<defect u ↔ value u 0<0 := by
  have m := left_mem_Icc.mpr (pos u).le
  have g := pg u m
  have p := (prof u).sys.pp 0 m
  have z : area u 0=0 := (prof u).sys.qa
  have s : derivWithin (area u) (segment u) 0=1 := (prof u).slope
  have e := balance u m
  simp only [mode,s,z,zero_mul,zero_add,mul_one] at e
  rw [defect_jet,mul_pos_iff_of_pos_left (by positivity : 0<2*warp u 0*(prof u).p 0),
      start,← show jet 3 u 0 / warp u 0<0 ↔ jet 3 u 0<0 by rw [div_lt_iff₀ g,zero_mul]]
  constructor <;> intro <;> linarith

theorem jet_pull {u v : Root} {c : ℝ} {φ : ℝ → ℝ}
    (e : EqOn (warp v) (warp u ∘ φ) (segment v)) (d : ∀ t, HasDerivAt φ c t)
    (m : MapsTo φ (segment v) (segment u)) (n : ℕ) :
    EqOn (jet n v) (fun t => c^n * jet n u (φ t)) (segment v) := by
  induction n with
  | zero =>
    intro x hx
    simpa only [jet,iteratedDerivWithin_zero,pow_zero,one_mul,Function.comp_apply] using e hx
  | succ n ih =>
    intro x hx
    have k := ((jet_smooth u n).differentiableOn (by simp) _ (m hx)).hasDerivWithinAt
    have a := ((k.comp x (d x).hasDerivWithinAt m).const_mul (c^n)).derivWithin
      (uniqueDiffOn_Icc (pos v) x hx)
    rw [show jet (n+1) v = derivWithin (jet n v) (segment v) by rw [jet,iteratedDerivWithin_succ]; rfl]
    rw [derivWithin_congr ih (ih hx)]
    refine a.trans ?_
    simp only [jet,iteratedDerivWithin_succ,pow_succ]
    ring

theorem reflected_jet (u : Root) : ∃ α : ℝ, 0<α ∧
    extent (swap u)=α*extent u ∧
    ∀ n : ℕ, EqOn (jet n (swap u)) (fun t => (-(1/α))^n*jet n u (extent u-t/α))
      (segment (swap u)) := by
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
  obtain ⟨i,f,_⟩ := represents (u:=swap u) j
    (by simpa only [zero_div,sub_zero] using! congrArg Prod.fst e)
    (by simpa only [zero_div,sub_zero] using! congrArg Prod.snd e) s
  let φ := fun t => extent u-t/α
  have d (t : ℝ) : HasDerivAt φ (-(1/α)) t :=
    ((hasDerivAt_id' t).div_const α).const_sub _
  have m : MapsTo φ (segment (swap u)) (segment u) := by
    intro x hx
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr ?_),sub_le_self _ (div_nonneg hx.1 h.le)⟩
    rw [mul_comm,← show extent (swap u)=α*extent u from i]
    exact hx.2
  exact ⟨α,h,i,jet_pull f d m⟩

theorem finish_defect (u : Root) : 0<defect (swap u) ↔ 0<value u 1 := by
  obtain ⟨α,h,_,e⟩ := reflected_jet u
  have r := e 3 (left_mem_Icc.mpr (pos (swap u)).le)
  simp only [zero_div,sub_zero] at r
  rw [start_defect,start,r,finish]
  have g : 0<(1/α)^3 := by positivity
  rw [show (-(1/α))^3 = -((1/α)^3) by ring,neg_mul,neg_lt_zero,mul_pos_iff_of_pos_left g]

#print axioms start_defect
#print axioms reflected_jet
#print axioms finish_defect
end PC3461.Nodal
end
