import EvansRecenter

/-! Arbitrary-order error estimates for one fixed horizon solution.
A polynomial correction of degrees d and d+1 raises the error order from
d to d+1. The argument does not identify two solutions by their jets. -/
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace PC3461.Evans.Horizon
namespace Irregular

variable (S : Irregular)

def Equation (d : ℕ) (e R : ℝ → Jet) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ e t ∧
    (S.f t * (radius*t^2)) • deriv e t =
      S.f t • (-scaledK S.k (e t)) + t • S.C t (e t) + t^(d+1) • R t

def forcingTerm (d : ℕ) (e R : ℝ → Jet) (t : ℝ) :=
  t • ((S.f t)⁻¹ • S.C t) (e t) + t^(d+1) • ((S.f t)⁻¹ • R t)

theorem eq_iff {d : ℕ} {e R : ℝ → Jet} :
    S.Equation d e R ↔
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt e ((1/(radius*t^2)) •
        (-scaledK S.k (e t) + S.forcingTerm d e R t)) t := by
  have eq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (S.f t * (radius*t^2)) • ((1/(radius*t^2)) •
        (-scaledK S.k (e t) + S.forcingTerm d e R t)) =
      S.f t • (-scaledK S.k (e t)) + t • S.C t (e t) + t^(d+1) • R t := by
    have hv := (mul_pos radius_pos (pow_pos ht.1 2)).ne'
    have hf := (zero_lt_one.trans_le (S.hf1 t ht)).ne'
    rw [mul_smul,smul_smul (radius*t^2),mul_one_div_cancel hv,one_smul,forcingTerm,smul_apply,
      smul_add,smul_add,smul_comm (S.f t) t, smul_inv_smul₀ hf,
      smul_comm (S.f t) (t^(d+1)), smul_inv_smul₀ hf, add_assoc]
  constructor
  · intro h t ht
    obtain ⟨hd,he⟩ := h t ht
    apply hd.hasDerivAt.congr_deriv
    apply smul_right_injective Jet
      (mul_pos (zero_lt_one.trans_le (S.hf1 t ht)) (mul_pos radius_pos (pow_pos ht.1 2))).ne'
    exact he.trans (eq t ht).symm
  · intro h t ht
    exact ⟨(h t ht).differentiableAt, by rw [(h t ht).deriv, eq t ht]⟩

def Order (d : ℕ) (e : ℝ → Jet) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo (0:ℝ) 1, ‖e t‖ ≤ L*t^d

theorem gain {d : ℕ} (hd : 130 ≤ d) {e R : ℝ → Jet}
    (he : S.Equation (d+1) e R) (hR : FinitePoly R) (ho : Order d e) : Order (d+1) e := by
  obtain ⟨L,hL,h⟩ := ho
  obtain ⟨ρ,hρ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hR.smooth.continuous.continuousOn
  have hp := (norm_nonneg _).trans (hρ 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨20000*ρ, by positivity, power_gain S.hk.le hd hp (S.eq_iff.mp he) ?_ hL h⟩
  intro t ht
  have ht0 := ht.1
  have hf := S.hf1 t ht
  have h' : ‖(S.f t)⁻¹ • R t‖ ≤ ρ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans_le hf)).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)).trans
      (hρ t (Ioo_subset_Icc_self ht))
  unfold forcingTerm
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
    Real.norm_of_nonneg (by positivity), pow_succ' t (d+1), mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (((S.f t)⁻¹ • S.C t).le_of_opNorm_le (S.hnorm t ht) _)
    (mul_le_mul_of_nonneg_left h' (by positivity))) ht0.le

def adjust (d : ℕ) (u w : Jet) (t : ℝ) := t^d • u + t^(d+1) • w

theorem adjust_poly (d : ℕ) (u w : Jet) : FinitePoly (adjust d u w) :=
  (FinitePoly.power d u).add (FinitePoly.power (d+1) w)

theorem adjust_order (d : ℕ) (u w : Jet) {e : ℝ → Jet} (h : Order d e) :
    Order d (e - adjust d u w) := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨L + (‖u‖ + ‖w‖),by positivity, ?_⟩
  intro t ht
  have ht0 := ht.1
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add (h t ht) ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),mul_comm ‖u‖,mul_comm ‖w‖,pow_succ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) ht.2.le) (norm_nonneg _))

private theorem adjust_deriv (d : ℕ) (u w : Jet) (t : ℝ) :
    HasDerivAt (adjust (d+1) u w)
      ((((d:ℝ)+1)*t^d) • u + (((d:ℝ)+1+1)*t^(d+1)) • w) t := by
  have h := ((((hasDerivAt_id' t).pow (d+1)).smul_const u).add
      (((hasDerivAt_id' t).pow (d+1+1)).smul_const w))
  simp only [Nat.cast_succ, Nat.add_sub_cancel, mul_one, Pi.pow_apply] at h
  exact h

theorem correct {d : ℕ} {e R G : ℝ → Jet} {u w : Jet}
    (he : S.Equation d e R) (hu : scaledK S.k u = 0)
    (h : ∀ t, t • G t = S.C t u + R t +
        S.f t • (-(scaledK S.k w + (radius*d) • u)) +
        t • (S.C t w + S.f t • (-((radius*((d:ℝ)+1)) • w)))) :
    S.Equation (d+1) (e - adjust d u w) G := by
  intro t ht
  obtain ⟨he₁,he₂⟩ := he t ht
  cases d with
  | zero =>
    have ha : HasDerivAt (adjust 0 u w) w t := by
      unfold adjust
      simpa only [pow_zero, one_smul, Nat.zero_add, pow_one] using (((hasDerivAt_id' t).smul_const w).const_add u)
    have hdr := he₁.hasDerivAt.sub ha
    refine ⟨hdr.differentiableAt, ?_⟩
    rw [hdr.deriv, smul_sub, he₂, Pi.sub_apply, adjust, pow_succ t (0+1),
      mul_smul _ _ (G t), h t]
    simp only [map_add,map_smul,map_sub,hu,smul_zero,Nat.cast_zero,pow_succ,pow_zero]
    module
  | succ n =>
    have hdr := he₁.hasDerivAt.sub (adjust_deriv n u w t)
    refine ⟨hdr.differentiableAt, ?_⟩
    rw [hdr.deriv, smul_sub, he₂, Pi.sub_apply, adjust, pow_succ t (n+1+1),
      mul_smul _ _ (G t), h t]
    simp only [map_add,map_smul,map_sub,hu,smul_zero,Nat.cast_succ,pow_succ]
    module

theorem step {d : ℕ} (hd : 130 ≤ d) {e R : ℝ → Jet}
    (he : S.Equation d e R) (hR : FinitePoly R) (ho : Order d e) :
    ∃ (u w : Jet) (G : ℝ → Jet), FinitePoly G ∧
      S.Equation (d+1) (e - adjust d u w) G ∧ Order (d+1) (e - adjust d u w) := by
  obtain ⟨u,w,G,hG,hu,h⟩ := S.higher (by omega : 0 < d) hR
  suffices hE : S.Equation (d+1) (e - adjust d u w) G from
    ⟨u,w,G,hG,hE,S.gain hd hE hG (adjust_order d u w ho)⟩
  exact S.correct he hu h

/-- One solution has polynomial approximations to arbitrarily high order,
with a polynomial numerator in the error equation at each order. -/
theorem iterate {d : ℕ} (hd : 130 ≤ d) {e R : ℝ → Jet}
    (he : S.Equation d e R) (hR : FinitePoly R) (ho : Order d e) (n : ℕ) :
    ∃ T G : ℝ → Jet, FinitePoly T ∧ FinitePoly G ∧ T 0 = 0 ∧
      S.Equation (d+n) (e-T) G ∧ Order (d+n) (e-T) := by
  induction n with
  | zero =>
    refine ⟨_,R,FinitePoly.const 0,hR,rfl,?_⟩
    change S.Equation d (e - 0) R ∧ Order d (e - 0)
    rw [sub_zero]
    exact ⟨he,ho⟩
  | succ n ih =>
    obtain ⟨T,G,hT,hG,h0,h₁,h₂⟩ := ih
    obtain ⟨u,w,H,hH,h₃,h₄⟩ := S.step (by omega) h₁ hG h₂
    refine ⟨_, H, hT.add (adjust_poly (d+n) u w), hH, ?_, ?_⟩
    · simp [adjust, h0, zero_pow (show d+n ≠ 0 by omega)]
    · rw [sub_sub] at h₃ h₄
      exact ⟨h₃,h₄⟩

end Irregular
#print axioms Irregular.eq_iff
#print axioms Irregular.gain
#print axioms Irregular.correct
#print axioms Irregular.step
#print axioms Irregular.iterate
end PC3461.Evans.Horizon
