import NegativeSystem

/- Recover the first two derivatives at the initial axis from the
normalized flux equations, using one-sided derivatives throughout. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeJet

variable {r K : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc (0 : ℝ) r
local notation "J" => Ioo (0 : ℝ) r

private theorem smoothD {W : ℝ → ℝ} (hr : 0 < r) (hw : ContDiffOn ℝ ∞ W I) :
    ContDiffOn ℝ ∞ (derivWithin W I) I :=
  hw.derivWithin (uniqueDiffOn_Icc hr) (m := ∞) (by simp)

private theorem flux {W H : ℝ → ℝ} (hr : 0 < r) (cq : ContDiffOn ℝ ∞ Q I)
    (cw : ContDiffOn ℝ ∞ W I) (pw : ∀ x ∈ I, 0 < W x) (ch : ContinuousOn H I)
    (dh : ∀ x ∈ J, HasDerivAt (fun y => Q y * (deriv W y/W y)) (H x) x) :
    let u := fun y => derivWithin W I y/W y
    EqOn (fun x => derivWithin Q I x * u x + Q x * derivWithin u I x) H I := by
  intro u
  have cu : ContDiffOn ℝ ∞ u I :=
    (smoothD hr cw).div cw (fun x hx => (pw x hx).ne')
  have cf : ContinuousOn (fun x => derivWithin Q I x * u x + Q x * derivWithin u I x) I :=
    ((smoothD hr cq).continuousOn.mul cu.continuousOn).add
      (cq.continuousOn.mul (smoothD hr cu).continuousOn)
  have he : EqOn (fun x => derivWithin Q I x * u x + Q x * derivWithin u I x) H J := by
    intro x hx
    have hk := Ioo_subset_Icc_self hx
    have dQ := (cq.differentiableOn (by simp) x hk).hasDerivWithinAt
    have du := (cu.differentiableOn (by simp) x hk).hasDerivWithinAt
    have d : HasDerivAt (fun y => Q y * u y) (H x) x := by
      apply (dh x hx).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      simp only [u, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact ((dQ.fun_mul du).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).unique d
  exact he.of_subset_closure cf ch Ioo_subset_Icc_self (by rw [closure_Ioo hr.ne])

private theorem acc (h : Negative.System (-1) 1 K 0 r G P Q) :
    derivWithin (derivWithin Q I) I 0 = -2+6*G 0 := by
  have cf := (smoothD h.ordered (smoothD h.ordered h.cq)).continuousOn
  have cg : ContinuousOn (fun x => -2+6*G x) I :=
    continuousOn_const.add (continuousOn_const.mul h.cg.continuousOn)
  have he : EqOn (derivWithin (derivWithin Q I) I) (fun x => -2+6*G x) J := by
    intro x hx
    have d : HasDerivAt (derivWithin Q I) (-2+6*G x) x := by
      refine ((h.acc x hx).congr_deriv (by ring : -2*1-6*(-1)*G x = -2+6*G x)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact d.deriv
  exact he.of_subset_closure cf cg Ioo_subset_Icc_self (by rw [closure_Ioo h.ordered.ne])
    (left_mem_Icc.mpr h.ordered.le)

private theorem algebra {g p g₁ p₁ g₂ : ℝ} (hg : g ≠ 0) (hp : p ≠ 0)
    (hu : g₁/g = p/g - 2*1 - 2*(-1)*g)
    (hv : p₁/p = K/(g*p^2) - p/g - 2*(-1)*g)
    (hd : (-2+6*g)*(g₁/g) + 2*((g₂*g-g₁*g₁)/g^2) =
      (p₁*g-p*g₁)/g^2 - 2*(-1)*g₁) :
    g₂ = K/(2*g*p) - 2*(1-g)*(p-g) := by
  rw [(div_eq_iff hg).mp hu, (div_eq_iff hp).mp hv] at hd
  linear_combination (norm := (field_simp; ring)) (g/2)*hd

theorem second (h : Negative.System (-1) 1 K 0 r G P Q)
    (hs : derivWithin Q I 0 = 1) :
    derivWithin (derivWithin G I) I 0 = K/(2*G 0*P 0) - 2*(1-G 0)*(P 0-G 0) := by
  have hr := h.ordered
  have h0 := left_mem_Icc.mpr hr.le
  have uniq := uniqueDiffOn_Icc hr 0 h0
  have hg := (h.pg 0 h0).ne'
  have hp := (h.pp 0 h0).ne'
  have cg := h.cg.continuousOn
  have cp := h.cp.continuousOn
  have L := cp.div cg (fun x hx => (h.pg x hx).ne')
  have T : ContinuousOn (fun x => K/(G x*P x^2)) I :=
    continuousOn_const.div (cg.mul (cp.pow 2)) (fun x hx =>
      mul_ne_zero (h.pg x hx).ne' (pow_ne_zero _ (h.pp x hx).ne'))
  have eu := flux (H := fun x => P x/G x - 2*1 - 2*(-1)*G x) hr h.cq h.cg h.pg
    ((L.sub continuousOn_const).sub (continuousOn_const.mul cg)) h.u
  have ev := flux (H := fun x => K/(G x*P x^2) - P x/G x - 2*(-1)*G x) hr h.cq h.cp h.pp
    ((T.sub L).sub (continuousOn_const.mul cg)) h.v
  have gu := eu h0
  have pv := ev h0
  simp only [hs, h.qa, one_mul, zero_mul, add_zero] at gu pv
  apply algebra hg hp gu pv
  let u := fun y => derivWithin G I y/G y
  have cu : ContDiffOn ℝ ∞ u I :=
    (smoothD hr h.cg).div h.cg (fun x hx => (h.pg x hx).ne')
  have dg := (h.cg.differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have dp := (h.cp.differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have dq := (h.cq.differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have d2g := ((smoothD hr h.cg).differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have d2q := ((smoothD hr h.cq).differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have du := (cu.differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have d2u := ((smoothD hr cu).differentiableOn (by simp) 0 h0).hasDerivWithinAt
  have dl := ((d2q.fun_mul du).fun_add (dq.fun_mul d2u)).derivWithin uniq
  have dr := (((dp.fun_div dg hg).sub_const (2*1)).fun_sub
    (dg.const_mul (2*(-1)))).derivWithin uniq
  have de := dl.symm.trans ((derivWithin_congr eu (eu h0)).trans dr)
  have deq : derivWithin u I 0 = _ := (d2g.fun_div dg hg).derivWithin uniq
  rw [acc h, hs, h.qa, deq] at de
  unfold u at de
  linarith only [de]

theorem first (h : Negative.System (-1) 1 K 0 r G P Q)
    (hs : derivWithin Q I 0 = 1) :
    derivWithin G I 0 = P 0 - 2*G 0*(1-G 0) := by
  have h0 := left_mem_Icc.mpr h.ordered.le
  have hg := (h.pg 0 h0).ne'
  have L := h.cp.continuousOn.div h.cg.continuousOn (fun x hx => (h.pg x hx).ne')
  have eu := flux (H := fun x => P x/G x - 2*1 - 2*(-1)*G x) h.ordered h.cq h.cg h.pg
    ((L.sub continuousOn_const).sub (continuousOn_const.mul h.cg.continuousOn)) h.u
  have gu := eu h0
  simp only [hs, h.qa, one_mul, zero_mul, add_zero] at gu
  rw [(div_eq_iff hg).mp gu]
  field_simp
  ring

theorem second_zero_iff (h : Negative.System (-1) 1 K 0 r G P Q)
    (hs : derivWithin Q I 0 = 1) :
    derivWithin (derivWithin G I) I 0 = 0 ↔
      K = 4*G 0*P 0*(1-G 0)*(P 0-G 0) := by
  have h0 := left_mem_Icc.mpr h.ordered.le
  have hg := h.pg 0 h0
  have hp := h.pp 0 h0
  rw [second h hs, sub_eq_zero, div_eq_iff (by positivity : 2*G 0*P 0 ≠ 0)]
  ring_nf

#print axioms first
#print axioms second_zero_iff
#print axioms second
end PC3461.NegativeJet
end
