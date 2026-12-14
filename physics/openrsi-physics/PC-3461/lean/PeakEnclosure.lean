import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- One-dimensional peak enclosure in ODD_EXTEND.md §7. Use f = γ,
w = 2ℓ+1, I = [0,d₀ρ]. The chart curvature, reduction to this interval,
and accuracy of the Taylor data are external inputs. -/
open Set Topology Filter
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Peak

structure Curvature (f : ℝ → ℝ) (I : Set ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  convex : Convex ℝ I
  diff : ∀ x ∈ I, DifferentiableAt ℝ f x
  twice : ∀ x ∈ interior I, DifferentiableAt ℝ (deriv f) x
  bound : ∀ x ∈ interior I, deriv (deriv f) x < -(8/w)

/-- Restrict the previously bounded axial function G(Z) = Γ(0,Z) to
Z = y / √w. Only derivatives on the portion actually used are needed. -/
theorem rescale {I : Set ℝ} (hc : Convex ℝ I) {w : ℝ} (hw : 0 < w) {G : ℝ → ℝ}
    (hG : ∀ t ∈ I, DifferentiableAt ℝ G (t / √w))
    (h₂ : ∀ t ∈ interior I, DifferentiableAt ℝ (deriv G) (t / √w))
    (h₃ : ∀ t ∈ interior I, deriv (deriv G) (t / √w) < -8) :
    Curvature (fun t => G (t / √w)) I w := by
  let u := fun t => t / √w
  have hu (t : ℝ) : HasDerivAt u (1 / √w) t := (hasDerivAt_id' t).div_const _
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (G ∘ u) (deriv G (u t) * (1 / √w)) t :=
    (hG t ht).hasDerivAt.comp t (hu t)
  have he (t : ℝ) (ht : t ∈ interior I) :
      HasDerivAt (deriv (G ∘ u)) (deriv (deriv G) (u t) / w) t := by
    have eq : deriv (G ∘ u) =ᶠ[𝓝 t] fun x => (deriv G ∘ u) x * (1 / √w) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with x hx
      exact (hd x hx).deriv
    have hh := (((h₂ t ht).hasDerivAt.comp t (hu t)).mul_const (1 / √w)).congr_of_eventuallyEq eq
    convert hh using 1
    change _ = deriv (deriv G) (u t) * (1 / √w) * (1 / √w)
    rw [mul_assoc,← mul_div_mul_comm,← sq (√w),Real.sq_sqrt hw.le]
    ring
  refine ⟨hw,hc,fun t ht => (hd t ht).differentiableAt,
    fun t ht => (he t ht).differentiableAt,?_⟩
  intro t ht
  change deriv (deriv (G ∘ u)) t < _
  rw [(he t ht).deriv,← neg_div]
  exact div_lt_div_of_pos_right (h₃ t ht) hw


variable {f : ℝ → ℝ} {I : Set ℝ} {w : ℝ} (H : Curvature f I w)
include H

/-- Adding the curvature correction gives a concave function. -/
theorem tangent {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x ≤ f y + deriv f y * (x-y) - (4/w)*(x-y)^2 := by
  let g := fun t => f t + (4/w)*t^2
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivAt g (deriv f t + (8/w)*t) t := by
    have h := (H.diff t ht).hasDerivAt.add ((hasDerivAt_pow 2 t).const_mul (4/w))
    convert h using 1
    norm_num
    ring
  have hc : ConcaveOn ℝ I g := by
    refine (strictConcaveOn_of_deriv2_neg H.convex
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) ?_).concaveOn
    intro t ht
    have he : deriv g =ᶠ[𝓝 t] fun u => deriv f u + (8/w)*u := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with u hu
      exact (hg u hu).deriv
    have hd := (H.twice t ht).hasDerivAt.fun_add ((hasDerivAt_id' t).const_mul (8/w))
    change deriv (deriv g) t < 0
    rw [he.deriv_eq,hd.deriv]
    linarith [H.bound t ht]
  rcases lt_trichotomy x y with h|rfl|h
  · have hs := hc.le_slope_of_hasDerivAt hx hy h (hg y hy)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
    dsimp [g] at hs
    rw [show 8 / w = 2 * (4/w) by ring] at hs
    linarith
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hy hx h (hg y hy)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hs
    dsimp [g] at hs
    rw [show 8 / w = 2 * (4/w) by ring] at hs
    linarith

/-- Existence and uniqueness also hold if the maximum is at an endpoint. -/
theorem unique (hc : IsCompact I) (hne : I.Nonempty) :
    ∃! x, x ∈ I ∧ IsMaxOn f I x := by
  have h : ContinuousOn f I := fun t ht => (H.diff t ht).continuousAt.continuousWithinAt
  have hs : StrictConcaveOn ℝ I f := strictConcaveOn_of_deriv2_neg H.convex h
    (fun t ht => (H.bound t ht).trans (neg_neg_of_pos (div_pos (by norm_num) H.pos)))
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hne h
  exact ⟨x,⟨hx,hm⟩,fun _ hy => hs.eq_of_isMaxOn hy.2 hm hy.1 hx⟩

/-- Any data p, p' within the indicated absolute tolerances at y suffice. -/
theorem enclosure {x y p p' e₀ e₁ : ℝ} (hx : x ∈ I) (hm : IsMaxOn f I x)
    (hy : y ∈ I) (he₀ : |f y - p| ≤ e₀) (he₁ : |deriv f y - p'| ≤ e₁) :
    p - e₀ ≤ f x ∧ f x ≤ p + e₀ + (w/16)*(|p'|+e₁)^2 := by
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp he₀
  refine ⟨(show p - e₀ ≤ f y by linarith).trans (hm hy),?_⟩
  have hd : |deriv f y| ≤ |p'| + e₁ := by
    linarith [(abs_sub_abs_le_abs_sub (deriv f y) p').trans he₁]
  have hv : (deriv f y)^2 ≤ (|p'| + e₁)^2 :=
    sq_le_sq.mpr (hd.trans (le_abs_self _))
  have hw := H.pos
  have hq : deriv f y * (x-y) - (4/w)*(x-y)^2 ≤ (w/16)*(deriv f y)^2 := by
    field_simp
    linarith [sq_nonneg (w*deriv f y - 8*(x-y))]
  linarith [tangent H hx hy, mul_le_mul_of_nonneg_left hv (show 0 ≤ w/16 by positivity)]

/-- Normalized logarithmic peak for a compact chart with scale b and seed K. -/
theorem peakBounds (hc : IsCompact I) {y p p' e₀ e₁ b K : ℝ}
    (hb : b ≠ 0) (hK : 0 < K) (hy : y ∈ I)
    (he₀ : |f y - p| ≤ e₀) (he₁ : |deriv f y - p'| ≤ e₁) :
    ∃! x, x ∈ I ∧ IsMaxOn f I x ∧
       let M := K * Real.exp (b^2 * f x)
       p - e₀ ≤ Real.log (M/K) / b^2 ∧
       Real.log (M/K) / b^2 ≤ p + e₀ + (w/16)*(|p'|+e₁)^2 := by
  obtain ⟨x,⟨hx,hm⟩,hu⟩ := unique H hc ⟨y,hy⟩
  refine ⟨x,⟨hx,hm,?_⟩,fun z hz => hu z ⟨hz.1,hz.2.1⟩⟩
  dsimp only
  rw [mul_div_cancel_left₀ _ hK.ne',Real.log_exp,mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  exact enclosure H hx hm hy he₀ he₁

#print axioms rescale
#print axioms tangent
#print axioms unique
#print axioms enclosure
#print axioms peakBounds
end PC3461.Projection.Peak
end
