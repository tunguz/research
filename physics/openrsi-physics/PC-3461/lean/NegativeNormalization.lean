import NegativeSystem

/- Changes of scale for the scalar boundary problem. All endpoint slopes
   are one-sided and all differential equations are checked on the interior. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false

namespace PC3461.NegativeNormalization
open Negative PositiveReduction

variable {Λ c K a b : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

/-- Simultaneous change of the two physical constants. -/
theorem scale {L C : ℝ} (h : System Λ c K a b G P Q) (hl : 0 < L) (hc : 0 < C) :
    System (Λ/L) (c/C) (L^3*K/C^6) a b
      (fun x => L*G x/C) (fun x => L*P x/C^2) (fun x => Q x/C) := by
  have slope (x : ℝ) (hx : x ∈ I) :
      derivWithin (fun y => Q y/C) I x = derivWithin Q I x / C :=
    ((h.cq.differentiableOn (by simp) x hx).hasDerivWithinAt.div_const C).derivWithin
      (uniqueDiffOn_Icc h.ordered x hx)
  refine ⟨h.ordered, (contDiffOn_const.mul h.cg).div_const C,
    (contDiffOn_const.mul h.cp).div_const (C^2), h.cq.div_const C,
    fun x hx => div_pos (mul_pos hl (h.pg x hx)) hc,
    fun x hx => div_pos (mul_pos hl (h.pp x hx)) (pow_pos hc 2),
    fun x hx => div_pos (h.pq x hx) hc, by simp [h.qa], by simp [h.qb],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [slope a (left_mem_Icc.mpr h.ordered.le)]
    exact div_pos h.la hc
  · rw [slope b (right_mem_Icc.mpr h.ordered.le)]
    exact div_neg_of_neg_of_pos h.lb hc
  · intro x hx
    refine (((h.acc x hx).div_const C).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ((dif h.cq hy).div_const C).deriv
  · intro x hx
    refine (((h.u x hx).div_const C).congr_deriv ?_).congr_of_eventuallyEq ?_
    · have gp := (h.pg x (Ioo_subset_Icc_self hx)).ne'
      field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have gp := (h.pg y (Ioo_subset_Icc_self hy)).ne'
      rw [(((dif h.cg hy).const_mul L).div_const C).deriv]
      field_simp
  · intro x hx
    refine (((h.v x hx).div_const C).congr_deriv ?_).congr_of_eventuallyEq ?_
    · have gp := (h.pg x (Ioo_subset_Icc_self hx)).ne'
      have pp := (h.pp x (Ioo_subset_Icc_self hx)).ne'
      field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have pp := (h.pp y (Ioo_subset_Icc_self hy)).ne'
      rw [(((dif h.cp hy).const_mul L).div_const (C^2)).deriv]
      field_simp

/-- Reduction to Λ = −1 and c = 1 without changing either endpoint. -/
theorem normalize (h : System Λ c K a b G P Q) (hl : Λ < 0) (hc : 0 < c) :
    System (-1) 1 ((-Λ)^3*K/c^6) a b
      (fun x => -Λ*G x/c) (fun x => -Λ*P x/c^2) (fun x => Q x/c) := by
  simpa only [div_neg, div_self hl.ne, div_self hc.ne'] using scale h (neg_pos.mpr hl) hc

/-- Normalization is reversible on the entire scalar boundary problem. -/
theorem normalize_iff (hl : Λ < 0) (hc : 0 < c) :
    System Λ c K a b G P Q ↔ System (-1) 1 ((-Λ)^3*K/c^6) a b
      (fun x => -Λ*G x/c) (fun x => -Λ*P x/c^2) (fun x => Q x/c) := by
  refine ⟨fun h => normalize h hl hc, fun h => ?_⟩
  have hl' := neg_pos.mpr hl
  have Λ0 := hl.ne
  have r := scale h (inv_pos.mpr hl') (inv_pos.mpr hc)
  have g : (fun x => (-Λ)⁻¹ * (-Λ*G x/c) / c⁻¹) = G := by
    funext x
    field_simp
  have p : (fun x => (-Λ)⁻¹ * (-Λ*P x/c^2) / (c⁻¹)^2) = P := by
    funext x
    field_simp
  have q : (fun x => Q x / c / c⁻¹) = Q := by
    funext x
    field_simp
  rwa [g, p, q, show (-1) / (-Λ)⁻¹ = Λ by simp,
    show 1 / c⁻¹ = c by simp, show ((-Λ)⁻¹)^3*((-Λ)^3*K/c^6)/(c⁻¹)^6 = K by field_simp] at r

/-- The pullback along an increasing affine map φ with slope 1/α scales
Q by α² and its left slope by α. This works for arbitrary origin. -/
theorem reparametrize {l r α : ℝ} {φ : ℝ → ℝ} (h : System Λ c K a b G P Q)
    (hα : 0 < α) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ x, HasDerivAt φ (1/α) x)
    (hl : φ l = a) (hr : φ r = b) :
    System Λ c K l r (G ∘ φ) (P ∘ φ) (fun x => α^2*Q (φ x)) ∧
      derivWithin (fun x => α^2*Q (φ x)) (Icc l r) l = α*derivWithin Q I a := by
  have mono : StrictMono φ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    positivity
  have hlr : l < r := mono.lt_iff_lt.mp (by rw [hl, hr]; exact h.ordered)
  have mi : MapsTo φ (Icc l r) I := by
    intro x hx
    rw [← hl, ← hr]
    exact ⟨mono.monotone hx.1, mono.monotone hx.2⟩
  have mj : MapsTo φ (Ioo l r) J := by
    intro x hx
    rw [← hl, ← hr]
    exact ⟨mono hx.1, mono hx.2⟩
  have slope (x : ℝ) (hx : x ∈ Icc l r) :
      derivWithin (fun y => α^2*Q (φ y)) (Icc l r) x = α*derivWithin Q I (φ x) := by
    have d := (h.cq.differentiableOn (by simp) _ (mi hx)).hasDerivWithinAt
    have e := (d.comp x (hd x).hasDerivWithinAt mi).const_mul (α^2)
    refine (e.derivWithin (uniqueDiffOn_Icc hlr x hx)).trans ?_
    field_simp
  have left := slope l (left_mem_Icc.mpr hlr.le)
  have right := slope r (right_mem_Icc.mpr hlr.le)
  rw [hl] at left
  rw [hr] at right
  refine ⟨⟨hlr, h.cg.comp hφ.contDiffOn mi, h.cp.comp hφ.contDiffOn mi,
    contDiffOn_const.mul (h.cq.comp hφ.contDiffOn mi),
    fun x hx => h.pg _ (mi hx), fun x hx => h.pp _ (mi hx),
    fun x hx => mul_pos (pow_pos hα 2) (h.pq _ (mj hx)),
    by simp [hl, h.qa], by simp [hr, h.qb], ?_, ?_, ?_, ?_, ?_⟩, left⟩
  · rw [left]
    exact mul_pos hα h.la
  · rw [right]
    exact mul_neg_of_pos_of_neg hα h.lb
  · intro x hx
    refine ((((h.acc _ (mj hx)).comp x (hd x)).const_mul α).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      refine ((((dif h.cq (mj hy)).comp y (hd y)).const_mul (α^2)).deriv).trans ?_
      simp only [Function.comp_apply]
      field_simp
  · intro x hx
    refine ((((h.u _ (mj hx)).comp x (hd x)).const_mul α).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [((dif h.cg (mj hy)).comp y (hd y)).deriv]
      simp only [Function.comp_apply]
      field_simp
  · intro x hx
    refine ((((h.v _ (mj hx)).comp x (hd x)).const_mul α).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      field_simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [((dif h.cp (mj hy)).comp y (hd y)).deriv]
      simp only [Function.comp_apply]
      field_simp

/-- Introduce the coordinate y = α(x − a). -/
theorem rebase {α : ℝ} (h : System Λ c K a b G P Q) (hα : 0 < α) :
    System Λ c K 0 (α*(b-a)) (fun y => G (a+y/α)) (fun y => P (a+y/α))
      (fun y => α^2*Q (a+y/α)) ∧
    derivWithin (fun y => α^2*Q (a+y/α)) (Icc 0 (α*(b-a))) 0 = α*derivWithin Q I a := by
  refine reparametrize (φ := fun y => a+y/α) h hα (by fun_prop)
    (fun y => ((hasDerivAt_id' y).div_const α).const_add a) (by simp) ?_
  field_simp
  ring

/-- The left slope fixes the remaining freedom of positive coordinate scale. -/
theorem unitSlope (h : System Λ c K a b G P Q) :
    let α := (derivWithin Q I a)⁻¹
    System Λ c K 0 (α*(b-a)) (fun y => G (a+y/α)) (fun y => P (a+y/α))
      (fun y => α^2*Q (a+y/α)) ∧
    derivWithin (fun y => α^2*Q (a+y/α)) (Icc 0 (α*(b-a))) 0 = 1 := by
  obtain ⟨hs, he⟩ := rebase h (inv_pos.mpr h.la)
  exact ⟨hs, he.trans (inv_mul_cancel₀ h.la.ne')⟩

#print axioms scale
#print axioms normalize
#print axioms normalize_iff
#print axioms reparametrize
#print axioms rebase
#print axioms unitSlope
end PC3461.NegativeNormalization
