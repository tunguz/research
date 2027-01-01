import DefConvex
import DefEnergyGood
import DefMoments
import DefBase
import PerLift

/-! The derivative in opposite fields on the two covers. -/
noncomputable section
namespace Ising3D.Per

def crossField (g b : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv g s * b s ^ 2 - g s * (2 * b s * deriv b s)

private theorem cross_eq {Ω : Type} [Fintype Ω] {E S D : Ω → ℝ}
    {g b : ℝ → ℝ} (s : ℝ) (hg : DifferentiableAt ℝ g s)
    (hb : DifferentiableAt ℝ b s)
    (heq : ∀ t : ℝ, g (s+t) * b (s-t)^2 =
      ∑ σ, Real.exp (E σ + s * S σ + t * D σ)) :
    crossField g b s = ∑ σ, Real.exp (E σ + s * S σ) * D σ := by
  have dg := hg.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add s) (by simp)
  have db := hb.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_sub s) (by simp)
  have hf : HasDerivAt (fun t => g (s+t) * b (s-t)^2) (crossField g b s) 0 := by
    simpa [Function.comp_def, crossField, sub_eq_add_neg, mul_assoc] using
      dg.fun_mul (db.fun_pow 2)
  rw [show (fun t => g (s+t) * b (s-t)^2) = _ from funext heq] at hf
  refine hf.unique (HasDerivAt.fun_sum fun σ _ => ?_)
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D σ)).const_add
    (E σ + s * S σ)).exp

private theorem cross_deriv {g b : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g 0) (hb : DifferentiableAt ℝ b 0)
    (hg' : DifferentiableAt ℝ (deriv g) 0) (hb' : DifferentiableAt ℝ (deriv b) 0)
    (hgz : deriv g 0 = 0) (hbz : deriv b 0 = 0) :
    deriv (crossField g b) 0 = deriv (deriv g) 0 * b 0 ^ 2 -
      g 0 * (2 * b 0 * deriv (deriv b) 0) := by
  have e := (hg'.hasDerivAt.fun_mul (hb.hasDerivAt.fun_pow 2)).sub
    (hg.hasDerivAt.fun_mul ((hb.hasDerivAt.const_mul 2).fun_mul hb'.hasDerivAt))
  exact (show HasDerivAt (crossField g b) _ 0 from e).deriv.trans (by simp [hgz,hbz])

open private trivial_cover from PerLift

/-- Clear the two partition-function denominators, retain the linear
term by positivity, and put back the normalizations. -/
theorem lift_linear : LiftBound := by
  intro V _ _ f w h hh
  let g := bondZ (liftShift f w)
  let b := bondZ f
  have hc := good_linear (quad_moments (V := V)) (qEnergy_good f w)
    (qSum_good V 0) (qSum_good V 1) h hh.le
  have hf : crossField g b = fun s => ∑ σ : V → Quad,
      Real.exp (qEnergy f w σ + s * qSum 0 σ) * qSum 1 σ := by
    funext s
    apply cross_eq s (bond_diff _ s) (bond_diff _ s)
    intro t
    simpa only [trivial_cover] using q_partition f w s t
  dsimp only at hc
  rw [← hf, cross_deriv (bond_diff _ 0) (bond_diff _ 0)
    (bond_diff2 _ 0) (bond_diff2 _ 0) (bond_zero _) (bond_zero _)] at hc
  have hz : 0 < g 0 := bond_pos _ _
  have hz' : 0 < b 0 := bond_pos _ _
  have hp : 0 < g h := bond_pos _ _
  have hp' : 0 < b h := bond_pos _ _
  have hc0 : 0 < g 0 * b 0 ^ 2 := by positivity
  have hv : (var0 g - 2 * var0 b) * (g 0 * b 0 ^ 2) =
      deriv (deriv g) 0 * b 0 ^ 2 - g 0 * (2 * b 0 * deriv (deriv b) 0) := by
    unfold var0
    field_simp
  have ht : ((b h / b 0)^2 * (g h / g 0)) * (tot g h - 2 * tot b h) *
      (g 0 * b 0 ^ 2) = crossField g b h := by
    unfold tot crossField
    field_simp
  rw [← hv] at hc
  constructor
  · exact nonneg_of_mul_nonneg_left hc.1 hc0
  · apply (mul_le_mul_iff_left₀ hc0).mp
    rw [ht, mul_assoc h, hf]
    exact hc.2

end Ising3D.Per
