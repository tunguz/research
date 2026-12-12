import KerrScalar

/- The radial Dirichlet equation fixes the cubic. The two flux
equations then determine the other angular coefficient and twist
square, without assumptions about the angular gauge. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Kerr
open Global
variable {Λ c m s k : ℝ} {g p q : ℝ → ℝ}

theorem radial (h : Negative.System Λ c k (-1) 1 g p q) (e : EqOn g (G m s) I) :
    EqOn q (Q Λ c m s) I := by
  let F (x) := q x-Q Λ c m s x
  let D (x) := deriv q x-deriv (Q Λ c m s) x
  have cf : ContinuousOn F I := h.cq.continuousOn.sub
    (fun x _ => (dQ _ _ _ _ x).continuousAt.continuousWithinAt)
  have df (x) (hx : x ∈ J) : HasDerivAt F (D x) x :=
    (PositiveReduction.dif h.cq hx).fun_sub (dQ _ _ _ _ x).differentiableAt.hasDerivAt
  have dd (x) (hx : x ∈ J) : HasDerivAt D 0 x := by
    refine ((h.acc x hx).fun_sub (acc Λ c m s x)).congr_deriv ?_
    rw [e (Ioo_subset_Icc_self hx),sub_self]
  have a : F (-1) = 0 := by norm_num [F,Q,h.qa]
  have b : F 1 = 0 := by norm_num [F,Q,h.qb]
  obtain ⟨z,hz,zero⟩ := exists_hasDerivAt_eq_slope F D h.ordered cf df
  rw [a,b,sub_self,zero_div] at zero
  have dz (x) (hx : x ∈ J) : D x = 0 :=
    (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (dd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dd x hx).deriv) hx hz).trans zero
  intro x hx
  apply sub_eq_zero.mp
  change F x = 0
  rcases hx.1.eq_or_lt with e|e
  · rw [← e,a]
  obtain ⟨y,hy,r⟩ := exists_hasDerivAt_eq_slope F D e
    (cf.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy => df y ⟨hy.1,hy.2.trans_le hx.2⟩)
  rw [dz _ ⟨hy.1,hy.2.trans_le hx.2⟩,a,sub_zero] at r
  simpa using (eq_div_iff (sub_ne_zero.mpr e.ne')).mp r |>.symm

theorem extract (neg : Λ < 0) (h : Negative.System Λ c k (-1) 1 g p q)
    (e : EqOn g (G m s) I) :
    Range Λ c m s ∧ EqOn p (P Λ c m s) I ∧ EqOn q (Q Λ c m s) I ∧ k = K Λ c m s := by
  have eq := radial h e
  have l : (-1:ℝ) ∈ I := by norm_num
  have r : (1:ℝ) ∈ I := by norm_num
  have range : Range Λ c m s := by
    refine ⟨neg,abs_lt.mpr ?_,?_,?_⟩
    · have a := h.pg _ l
      have b := h.pg _ r
      rw [e l,G] at a
      rw [e r,G] at b
      constructor <;> linarith
    · have a := h.la
      rw [derivWithin_congr eq (eq l),
        (dQ _ _ _ _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h.ordered _ l),S] at a
      linarith
    have b := h.lb
    rw [derivWithin_congr eq (eq r),
      (dQ _ _ _ _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h.ordered _ r),S] at b
    linarith
  have near {f g : ℝ → ℝ} (ef : EqOn f g I) {x} (hx : x ∈ J) : f =ᶠ[𝓝 x] g :=
    eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hy => ef hy
  have ep : EqOn p (P Λ c m s) I := by
    refine EqOn.of_subset_closure (s := J) ?_ h.cp.continuousOn
      range.system.cp.continuousOn Ioo_subset_Icc_self
      (by rw [show closure J = I from closure_Ioo (by norm_num)])
    intro x hx
    have he := (h.u x hx).unique ((range.first hx).congr_of_eventuallyEq
      ((near eq hx).mul ((near e hx).deriv.div (near e hx))))
    rw [e (Ioo_subset_Icc_self hx),sub_left_inj,sub_left_inj] at he
    exact (div_left_inj' (range.pg (Ioo_subset_Icc_self hx)).ne').mp he
  refine ⟨range,ep,eq,?_⟩
  have hj : (0:ℝ) ∈ J := by norm_num
  have hi := Ioo_subset_Icc_self hj
  have he := (h.v 0 hj).unique ((range.second hj).congr_of_eventuallyEq
    ((near eq hj).mul ((near ep hj).deriv.div (near ep hj))))
  rw [e hi,ep hi,sub_left_inj,sub_left_inj] at he
  exact (div_left_inj' (mul_pos (range.pg hi) (pow_pos (range.pp hi) 2)).ne').mp he

#print axioms radial
#print axioms extract
end PC3461.Kerr
end
