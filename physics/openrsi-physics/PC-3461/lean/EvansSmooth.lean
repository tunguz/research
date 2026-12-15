import EvansAsymptotic

/-! Each derivative may cost two powers. Arbitrary order estimates for the
same solution thus give smooth one-sided data up to and including t=0. -/
open Filter Topology Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PC3461.Evans.Horizon
namespace Irregular

def cut (p : ℕ) (e : ℝ → Jet) (t : ℝ) := (t⁻¹)^p • e t

variable {d p : ℕ} {e R : ℝ → Jet}

theorem cut_cont_zero (ho : Order d e) (hz : e 0 = 0) (h : p < d) :
    ContinuousWithinAt (cut p e) (Ico 0 1) 0 := by
  obtain ⟨L,hL,he⟩ := ho
  change Tendsto _ _ (𝓝 (cut p e 0))
  rw [show cut p e 0 = 0 by simp [cut,hz]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun x : ℝ => x) (𝓝[Ico 0 1] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := (ht.pow (d-p)).const_mul L
  rw [zero_pow (by omega : d-p ≠ 0),mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases hx.1.eq_or_lt with hx0|hx0
  · subst x; simp [cut,hz,zero_pow (by omega : d-p ≠ 0)]
  rw [cut,norm_smul,Real.norm_of_nonneg (by positivity),inv_pow,inv_mul_le_iff₀ (by positivity)]
  apply (he x ⟨hx0,hx.2⟩).trans_eq
  rw [mul_left_comm, ← pow_add,Nat.add_sub_of_le h.le]

theorem cut_deriv_zero (ho : Order d e) (hz : e 0 = 0) (h : p+1 < d) :
    HasDerivWithinAt (cut p e) 0 (Ico 0 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ico_sdiff_left]
  have hc := (cut_cont_zero ho hz h).mono Ioo_subset_Ico_self
  have he : slope (cut p e) 0 = cut (p+1) e := by
    funext x
    simp [slope_def_module,cut,hz,pow_succ',mul_smul]
  rw [he, ← show cut (p+1) e 0 = 0 by simp [cut,hz]]
  exact hc

private theorem inv_pow_deriv (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x⁻¹)^p) (- (p:ℝ) * (t⁻¹)^(p+1)) t := by
  refine (((hasDerivAt_id' t).inv ht.ne').pow p).congr_deriv ?_
  cases p with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,Pi.inv_apply,pow_succ]
    field_simp

variable (S : Irregular)

def nextD (d p : ℕ) (e R : ℝ → Jet) (t : ℝ) :=
  radius⁻¹ • (-cl (scaledK S.k) (cut (p+2) e t) +
    (S.f t)⁻¹ • S.C t (cut (p+1) e t) +
    t^(d-(p+1)) • ((S.f t)⁻¹ • R t)) -
  (p:ℝ) • cut (p+1) e t

theorem cut_deriv (he : S.Equation d e R) (h : p+1 ≤ d)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (cut p e) (S.nextD d p e R t) t := by
  have hv := radius_pos
  have ht0 := ht.1
  have hder := (inv_pow_deriv p ht0).smul (S.eq_iff.mp he t ht)
  refine hder.congr_deriv ?_
  have eq : (t⁻¹)^p * (1/(radius*t^2)) = radius⁻¹ * (t⁻¹)^(p+2) := by
    rw [pow_add]
    field_simp
  have eq₁ : (t⁻¹)^(p+2)*t = (t⁻¹)^(p+1) := by rw [pow_succ]; field_simp
  have eq₂ : (t⁻¹)^(p+2)*t^(d+1) = t^(d-(p+1)) := by
    conv_lhs => rw [show d+1 = p+2 + (d-(p+1)) by omega, pow_add t]
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [smul_smul, eq, mul_smul, forcingTerm, smul_add (t⁻¹ ^ (p+2)), smul_add (t⁻¹ ^ (p+2)), smul_smul _ t,
    smul_smul _ (t^(d+1)), eq₁, eq₂, nextD]
  simp only [cut, map_smul, smul_apply, smul_neg, neg_smul, mul_smul]
  have ce : cl (scaledK S.k) (e t) = scaledK S.k (e t) := rfl
  rw [ce]
  module

theorem cut_regularity (he : S.Equation d e R) (hR : FinitePoly R)
    (ho : Order d e) (hz : e 0 = 0) (n : ℕ) (h : p + 2*n < d) :
    ContDiffOn ℝ n (cut p e) (Ico 0 1) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    rcases hx.1.eq_or_lt with h0|h0
    · subst x; exact cut_cont_zero ho hz (by omega)
    exact (S.cut_deriv he (by omega : p+1 ≤ d) ⟨h0,hx.2⟩).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
        HasDerivWithinAt (cut p e) (S.nextD d p e R x) (Ico 0 1) x := by
      rcases hx.1.eq_or_lt with h0|h0
      · subst x
        rw [show S.nextD d p e R 0 = 0 by
          simp [nextD,cut,hz,zero_pow (show d-(p+1) ≠ 0 by omega)]]
        exact cut_deriv_zero ho hz (by omega)
      exact (S.cut_deriv he (by omega : p+1 ≤ d) ⟨h0,hx.2⟩).hasDerivWithinAt
    have hc : ContDiffOn ℝ n (S.nextD d p e R) (Ico 0 1) := by
      have hn : (n:ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top)
      have hi := (S.hf.smooth.of_le hn).contDiffOn.inv
        (s := Ico (0:ℝ) 1) (by
          intro x hx
          rcases hx.1.eq_or_lt with h0|h0
          · subst x; rw [S.hf0]; exact one_ne_zero
          exact (zero_lt_one.trans_le (S.hf1 x ⟨h0,hx.2⟩)).ne')
      have hC := (S.hC.smooth.of_le hn).contDiffOn (s := Ico (0:ℝ) 1)
      have h₁ := ih (p := p+1) (by omega)
      have h₂ := ih (p := p+2) (by omega)
      exact ((contDiffOn_const (c := radius⁻¹)).smul (((((contDiffOn_const (c := cl (scaledK S.k))).clm_apply h₂).neg).add
        (hi.smul (hC.clm_apply h₁))).add ((contDiffOn_id.pow (d-(p+1))).smul
          (hi.smul (hR.smooth.of_le hn).contDiffOn)))).sub ((contDiffOn_const (c := (p:ℝ))).smul h₁)
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico _ _)]
    exact ⟨fun x hx => (hd x hx).differentiableWithinAt,
      fun htop => False.elim ((WithTop.natCast_ne_top n) htop),
      hc.congr (fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Ico _ _ x hx))⟩

/-- Smoothness of the same error on the half-open collar, including the horizon. -/
theorem smooth (hd : 130 ≤ d) (he : S.Equation d e R) (hR : FinitePoly R)
    (ho : Order d e) (hz : e 0 = 0) : ContDiffOn ℝ ∞ e (Ico 0 1) := by
  rw [contDiffOn_infty]
  intro n
  obtain ⟨T,G,hT,hG,h0,h₁,h₂⟩ := S.iterate hd he hR ho (2*n)
  have h₃ := S.cut_regularity h₁ hG h₂ (by simp [hz,h0]) n (p := 0) (by omega)
  have ht : ContDiffOn ℝ n T (Ico 0 1) := (contDiffOn_infty.mp hT.smooth.contDiffOn) n
  exact (h₃.add ht).congr (fun x _ => by simp [cut])

end Irregular
#print axioms Irregular.cut_cont_zero
#print axioms Irregular.cut_deriv
#print axioms Irregular.cut_regularity
#print axioms Irregular.smooth
end PC3461.Evans.Horizon
