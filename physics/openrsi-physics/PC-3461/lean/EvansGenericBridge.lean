import EvansGenericWeights

/-! Identify the normalized response of the compact chart with
the actual components of the metric perturbation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Matrix Finset
noncomputable section
namespace PC3461.Evans.Symbol

theorem solution_tangent (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) (i j : Fin 4) :
    let t := p.r/(p.r+7/5)
    let L := Geometry.coframe t p.m
    let q := fun h : Fin 10 => J (z t)⁻¹ (Fin.castAdd 10 h) / t
    (solution u J τ p).field i.castSucc j.castSucc =
      (p.r+7/5) * (t * (Real.exp (u * τ) * (Lᵀ * Geometry.amplitudes p.m q * L) i j)) := by
  intro t L q
  have hr := p.hr
  have ht : 0 < t := by unfold t; positivity
  have hz : (z t)⁻¹ = p.r := by
    unfold z t
    rw [inv_div]
    rw [inv_eq_iff_eq_inv]
    field_simp
    ring
  have he := orient_tangent p q i j
  change _ = (p.r+7/5) * (Lᵀ * Geometry.amplitudes p.m q * L) i j at he
  rw [show (p.r+7/5) * (t * (Real.exp (u * τ) *
    (Lᵀ * Geometry.amplitudes p.m q * L) i j)) = Real.exp (u * τ) *
      (t * ((p.r+7/5) * (Lᵀ * Geometry.amplitudes p.m q * L) i j)) by ring,← he]
  simp only [solution,Response.field,Matrix.of_apply,Response.weigh]
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [top,Fin.append_left,Fin.append_right,Function2.v_zero,Scalar.val_zero,
    zero_mul,sum_const_zero,add_zero,q,hz,mul_sum]
  exact sum_congr rfl fun _ _ => by field_simp

#print axioms solution_tangent
end PC3461.Evans.Symbol
