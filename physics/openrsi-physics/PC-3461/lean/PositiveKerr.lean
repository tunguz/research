import Comparison

/- Invert the positive-Lambda affine profile using squared radii and
   squared spins. Here lambda of the Kerr metric is Lambda/4. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveKerr

/-- Polar function U at x = cos(2 theta). R, A, B are squared parameters. -/
def polar (R A B x : ℝ) := R + A*((1+x)/2) + B*((1-x)/2)

/-- Exact regularity, rotation and profile tests. The signed base constant
    in Kerr normalization is M*t, with no assumption on its sign. -/
structure Match (Λ s t R M A B : ℝ) : Prop where
  radius : 0 < R
  mean : 0 < M
  spin₁ : 0 < A
  spin₂ : 0 ≤ B
  ordered : B ≤ A
  equal : A = B ↔ s = 0
  single : B = 0 ↔ t+Λ = Λ*s
  horizon : 0 < 1-Λ/4*R
  normalized : 2*(1-Λ/4*R)*M = 1
  degenerate : A*B = R^2*(1-Λ/4*(2*R+A+B))
  curvature : 4*R*(1-Λ/4*(3*R+A+B))/((R+A)*(R+B)) = M*t
  warp : ∀ x : ℝ, R*polar R A B x/((R+A)*(R+B)) = M*(1+s*x)
  profile : ∀ x : ℝ, 4*R*(1-Λ/4*R+Λ/4*polar R A B x)*(1-x^2)/((R+A)*(R+B)) =
      M*(1-x^2)*(t+3*Λ+Λ*s*x)

set_option maxHeartbeats 3500000 in
/-- Every admissible nonstatic profile has a matching degenerate Kerr
    horizon. No division by a spin, slope or signed curvature is needed. -/
theorem parameters (Λ s t : ℝ) (hl : 0 < Λ) (hs : 0 ≤ s) (hs1 : s < 1)
    (ht : Λ*s ≤ t+Λ) (hns : 0 < t+Λ) :
    ∃ R M A B : ℝ, Match Λ s t R M A B := by
  let D := t+2*Λ
  let N := 2*t+3*Λ+Λ*s^2
  let R := 2*(1-s^2)/D
  let M := D/N
  let A := 2*(1+s)^2*(t+Λ*(1+s))/D^2
  let B := 2*(1-s)^2*(t+Λ*(1-s))/D^2
  have hd : 0 < D := by unfold D; linarith
  have hn : 0 < N := by unfold N; linarith [mul_nonneg hl.le (sq_nonneg s)]
  have hr : 0 < R := div_pos (by nlinarith) hd
  have hm : 0 < M := div_pos hd hn
  have h₁ : 0 < t+Λ*(1+s) := by linarith [mul_nonneg hl.le hs]
  have h₂ : 0 ≤ t+Λ*(1-s) := by linarith
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hdif : A - B = 4*s*N/D^2 := by
    unfold A B N
    field_simp
    ring
  have hnorm : 2*(1-Λ/4*R)*M = 1 := by
    unfold M R
    field_simp
    unfold D N
    ring
  have hprod : (R+A)*(R+B) = 4*(1-s^2)*N^2/D^4 := by
    unfold A B R
    field_simp
    unfold N D
    ring
  have inputs : 0 < 1-s^2 := by nlinarith
  refine ⟨R,M,A,B,hr,hm,ha,hb,?_,?_,?_,?_,hnorm,?_,?_,?_,?_⟩
  · apply sub_nonneg.mp
    rw [hdif]
    positivity
  · rw [← sub_eq_zero, hdif, div_eq_zero_iff]
    simp [hd.ne', hn.ne']
  · unfold B
    have hs0 : 1-s ≠ 0 := (sub_pos.mpr hs1).ne'
    simp [div_eq_zero_iff, hd.ne', hs0]
    constructor <;> intro h <;> linarith
  · by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hm.le]
  · unfold A B R
    field_simp
    unfold D
    ring
  · rw [hprod]
    unfold A B R M
    field_simp
    unfold D N
    ring
  · intro x
    rw [hprod]
    unfold polar A B R M
    field_simp
    unfold D N
    ring
  · intro x
    rw [hprod]
    unfold polar A B R M
    field_simp
    unfold D N
    ring

/-- The mass is positive and the radial polynomial has a repeated root R.
    Its remaining root Y is zero only for a single rotation. Y = R exactly
    at t = 0, and Y lies above R exactly for positive t. -/
theorem radial_factorization {Λ s t R M A B : ℝ} (hl : 0 < Λ)
    (h : Match Λ s t R M A B) :
    ∃ μ Y : ℝ, 0 < μ ∧ 0 ≤ Y ∧ (Y = 0 ↔ B = 0) ∧
      (R < Y ↔ 0 < t) ∧ (R = Y ↔ t = 0) ∧
      ∀ y : ℝ, (1-Λ/4*y)*(y+A)*(y+B)-μ*y = -Λ/4*(y-R)^2*(y-Y) := by
  let μ := (1-Λ/4*R)*(R+A)*(R+B)/R
  let Y := 4/Λ - 2*R - A - B
  have hr := h.radius
  have ha := h.spin₁
  have hb := h.spin₂
  have hh := h.horizon
  have hm := h.mean
  have hp : 0 < (R+A)*(R+B) := by positivity
  have hμ : 0 < μ := by unfold μ; positivity
  have he : Λ/4*Y = 1-Λ/4*(2*R+A+B) := by
    unfold Y
    field_simp
    ring
  have heq : R^2*(Λ/4)*Y = A*B := by
    rw [mul_assoc, he, h.degenerate]
  have hp₁ : 0 < R^2*(Λ/4) := by positivity
  have hc : R*Λ*(Y-R) = M*t*((R+A)*(R+B)) := by
    rw [← (div_eq_iff hp.ne').mp h.curvature]
    linear_combination 4*R*he
  refine ⟨μ, Y, hμ, ?_, ?_, ?_, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right (heq.symm ▸ mul_nonneg ha.le hb) hp₁
  · have h0 := congrArg (fun z : ℝ => z = 0) heq
    simpa [mul_eq_zero, hp₁.ne', ha.ne', hr.ne', hl.ne'] using h0
  · have h0 := congrArg (fun z : ℝ => 0 < z) hc
    simp only [mul_pos_iff_of_pos_right hp, mul_pos_iff_of_pos_left hm,
      mul_pos_iff_of_pos_left (mul_pos hr hl), sub_pos] at h0
    exact propext_iff.mp h0
  · have h0 := congrArg (fun z : ℝ => z = 0) hc
    simp only [mul_eq_zero, hp.ne', hm.ne', hr.ne', hl.ne', sub_eq_zero,
      false_or, or_false] at h0
    exact eq_comm.trans (propext_iff.mp h0)
  · intro y
    apply mul_left_cancel₀ hr.ne'
    unfold μ Y
    field_simp
    linear_combination 4*(R-y)*h.degenerate

#print axioms parameters
#print axioms radial_factorization
end PC3461.PositiveKerr
end
