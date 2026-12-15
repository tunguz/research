import EvansCollars
import Mathlib.Analysis.Calculus.MeanValue

/-! Gain a power at the irregular singular point. This is an a priori
estimate for a differentiable solution, independent of how it was built.
For a fixed target t we estimate the solution on (0,t] by comparison
with a multiple of r^d and repeatedly halve the excess coefficient. -/
open Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Horizon

theorem scaled_commute (k t : ℝ) (x : Jet) :
    scaledK k (scaledFlow k t x) = scaledFlow k t (scaledK k x) := by
  have h := (scaledFlow k t).hasFDerivAt.comp_hasDerivAt 0 (scaled_deriv k 0 x)
  have h' : HasDerivAt (fun r => scaledFlow k t (scaledFlow k r x))
      (-scaledK k (scaledFlow k t x)) 0 := by
    have e : (fun r => scaledFlow k t (scaledFlow k r x)) =
        (fun r => scaledFlow k r (scaledFlow k t x)) := by
      funext r
      rw [scaled_add, scaled_add, add_comm]
    rw [e]
    simpa only [scaled_start] using scaled_deriv k 0 (scaledFlow k t x)
  rw [scaled_start, map_neg] at h
  exact neg_injective (h'.unique h)

def travel (t r : ℝ) := 1/(r*radius) - 1/(t*radius)

private theorem travel_deriv (t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (travel t) (-(1/(radius*r^2))) r := by
  have hv := radius_pos
  have h := ((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).mul_const radius)
    (mul_pos hr hv).ne').sub_const (1/(t*radius))
  refine h.congr_deriv ?_
  field_simp
  ring

theorem travel_bound {t r k : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (hrt : r ≤ t) :
    ‖scaledFlow k (travel t r)‖ ≤ 37/5 := by
  apply (scaled_bound hk _).trans scaledEnvelope_le
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hr radius_pos)
    (mul_le_mul_of_nonneg_right hrt radius_pos.le))

/-- Cancel the singular constant generator before estimating the derivative. -/
theorem transport_deriv {k r : ℝ} (t : ℝ) (hr : 0 < r) {e : ℝ → Jet} {p : Jet}
    (h : HasDerivAt e ((1/(radius*r^2)) • (-scaledK k (e r) + p)) r) :
    HasDerivAt (fun x => scaledFlow k (travel t x) (e x))
      ((1/(radius*r^2)) • scaledFlow k (travel t r) p) r := by
  have hd := travel_deriv t hr
  have hF : ContinuousAt (fun x => scaledFlow k (travel t x)) r :=
    (scaled_cont k).continuousAt.comp hd.continuousAt
  refine (Volterra.deriv_apply hF ((scaled_deriv k _ _).scomp r hd) h).congr_deriv ?_
  rw [scaled_commute, map_smul, map_add, map_neg]
  module

private theorem constants {L ρ t : ℝ} {d : ℕ}
    (hd : 130 ≤ d) (hl : 0 ≤ L) (hp : 0 ≤ ρ) (ht : 0 ≤ t) :
    (37/5) * (budget .inner * L + t * ρ) ≤
      radius * ((L + 20000 * ρ * t)/2 * (d:ℝ)) := by
  have hd' : (130:ℝ) ≤ d := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (L + 20000 * ρ * t)/2 by positivity)
  unfold budget radius
  linarith [mul_nonneg hp ht]

variable {k ρ L t : ℝ} {d : ℕ} {e p : ℝ → Jet}

private theorem improve (hk : 0 ≤ k) (hd : 130 ≤ d) (hp : 0 ≤ ρ)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt e
      ((1/(radius*x^2)) • (-scaledK k (e x) + p x)) x)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, ‖p x‖ ≤ x * (budget .inner * ‖e x‖ + x^(d+1)*ρ))
    (ht : t ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ L)
    (hL : ∀ r ∈ Ioc (0:ℝ) t, ‖e r‖ ≤ L*r^d) :
    ∀ s ∈ Ioc (0:ℝ) t, ‖e s‖ ≤ (L + 20000*ρ*t)/2*s^d := by
  intro s hs
  let H := (L + 20000*ρ*t)/2
  let F (x : ℝ) := scaledFlow k (travel s x) (e x)
  let D (x : ℝ) := (1/(radius*x^2)) • scaledFlow k (travel s x) (p x)
  have h₀ := hs.1
  have h₁ := ht.1
  have hH : 0 ≤ H := by unfold H; positivity
  have hv := radius_pos
  have sub (x : ℝ) (hx : x ∈ Ioc (0:ℝ) s) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨hx.1, hx.2.trans_lt (hs.2.trans_lt ht.2)⟩
  have hf (x : ℝ) (hx : x ∈ Ioc (0:ℝ) s) : HasDerivAt F (D x) x :=
    transport_deriv s hx.1 (he x (sub x hx))
  have bd (x : ℝ) (hx : x ∈ Ioc (0:ℝ) s) :
      ‖D x‖ ≤ H * (d * x^(d-1)) := by
    have hx0 := hx.1
    have hxt := hx.2.trans hs.2
    have hp' : ‖p x‖ ≤ x * ((budget .inner * L + t * ρ) * x^d) := by
      refine (hb x (sub x hx)).trans (mul_le_mul_of_nonneg_left ?_ hx0.le)
      rw [add_mul, mul_assoc, pow_succ', mul_assoc, mul_comm (x ^ d), ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL x ⟨hx0,hxt⟩)
        (by norm_num [budget])) (by gcongr)
    dsimp only [D]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
    refine ((scaledFlow k _).le_of_opNorm_le (travel_bound hk hx0 hx.2) _).trans ?_
    refine (mul_le_mul_of_nonneg_left hp' (by norm_num)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (constants hd hl hp h₁.le)
      (show 0 ≤ x*x^d by positivity)
    have heq : x*x^d = x^2*x^(d-1) := by
      rw [← pow_succ', ← pow_add, show 2+(d-1) = d+1 by omega]
    unfold H
    convert hh using 1
    · ring
    · rw [heq]; ring
  have grow (a : ℝ) (ha : a ∈ Ioo (0:ℝ) s) : ‖e s‖ ≤ 37/5*(L*a^d) + H*s^d := by
    have hsub : Icc a s ⊆ Ioc (0:ℝ) s := Icc_subset_Ioc_left ha.1
    have hm (x : ℝ) : HasDerivAt (fun r => 37/5*(L*a^d) + H*r^d)
        (H * (d * x^(d-1))) x := by
      simpa using (((hasDerivAt_id' x).pow d).const_mul H).const_add (37/5*(L*a^d))
    have ha' : ‖F a‖ ≤ 37/5*(L*a^d) + H*a^d := by
      have ha0 := ha.1
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact ((scaledFlow k _).le_of_opNorm_le (travel_bound hk ha.1 ha.2.le) _).trans
        (mul_le_mul_of_nonneg_left (hL a ⟨ha.1,ha.2.le.trans hs.2⟩) (by norm_num))
    have hg := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := F) (f' := D) (a := a) (b := s)
      (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt) ha' hm
      (fun x hx => bd x (hsub (Ico_subset_Icc_self hx))) (right_mem_Icc.mpr ha.2.le)
    simpa only [F, travel, sub_self, scaled_start] using hg
  have hlim : Tendsto (fun a : ℝ => 37/5*(L*a^d) + H*s^d) (𝓝[>] 0) (𝓝 (H*s^d)) := by
    have ht0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_pow (show d ≠ 0 by omega), mul_zero, zero_add] using
      (((ht0.pow d).const_mul L).const_mul (37/5)).add_const (H*s^d)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hs.1] using grow

theorem power_gain (hk : 0 ≤ k) (hd : 130 ≤ d) (hp : 0 ≤ ρ)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt e
      ((1/(radius*x^2)) • (-scaledK k (e x) + p x)) x)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, ‖p x‖ ≤ x * (budget .inner * ‖e x‖ + x^(d+1)*ρ))
    (hl : 0 ≤ L) (hL : ∀ x ∈ Ioo (0:ℝ) 1, ‖e x‖ ≤ L*x^d) :
    ∀ x ∈ Ioo (0:ℝ) 1, ‖e x‖ ≤ 20000*ρ*x^(d+1) := by
  intro t ht
  have ht0 := ht.1
  have aux (n : ℕ) : ∀ r ∈ Ioc (0:ℝ) t,
      ‖e r‖ ≤ (20000*ρ*t + (1/2:ℝ)^n*L)*r^d := by
    induction n with
    | zero =>
      intro r hr
      have h := hr.1
      refine (hL r ⟨h,hr.2.trans_lt ht.2⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [pow_zero,one_mul]
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro r hr
      refine (improve hk hd hp he hb ht (by positivity) ih r hr).trans_eq ?_
      ring
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hlim := ((h.mul_const L).const_add (20000*ρ*t)).mul_const (t^d)
  rw [zero_mul,add_zero] at hlim
  rw [pow_succ', ← mul_assoc]
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => aux n t ⟨ht.1,le_rfl⟩)

#print axioms scaled_commute
#print axioms transport_deriv
#print axioms power_gain
end PC3461.Evans.Horizon
