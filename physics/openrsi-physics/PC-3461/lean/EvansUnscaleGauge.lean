import EvansUnscaleEnds

/-! The available spacetime gauge obstruction applies to the actual
inner response whenever its amplitude is nonzero. A nontrivial kernel of
the retained matrix alone does not guarantee this hypothesis. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans

theorem inner_seed_sum (s : Rate) (a : Amplitude) (i : Fin 10) :
    (∑ j, ((Pack.weights .inner i:ℝ)/4 * Pack.initial .inner s j (Fin.castAdd 10 i)) * a j) =
      innerSeed a i := by
  simp only [Pack.initial,Pack.initial_pair,Pack.flat_left,innerSeed,Horizon.projection]
  fin_cases i <;>
    norm_num [Pack.weights,Pack.positions,Pack.Form.eval,Pack.Form.zero,Pack.evaluate,
      Arb.mono,Horizon.seed,Horizon.spatial,Horizon.coeff,Horizon.place,
      Fin.sum_univ_succ,Pack.axis] <;> ring

theorem physicalSum_leading (s : Rate) (a : Amplitude) (i : Fin 10) :
    Tendsto (fun y => physicalSum .inner s a y (Fin.castAdd 10 i) / radialEnvelope .inner s y)
      (𝓝[>] 0) (𝓝 (innerSeed a i)) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    ((radial_start .inner s j (Fin.castAdd 10 i)).const_mul
      ((Pack.weights .inner i:ℝ)/4)).mul_const (a j)
  rw [inner_seed_sum] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp : 0 < y := hy
  have hn : 0 < radialEnvelope .inner s y := by rw [radialEnvelope]; positivity
  rw [physicalSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [physicalJet, Symbol.diagonal, Fin.append_left]
  field_simp

theorem physical_radius_limit :
    Tendsto (fun t => (z t)⁻¹) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hz : Tendsto z (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0:ℝ) < 5/7)
  exact tendsto_inv_atTop_nhdsGT_zero.comp hz

theorem physical_ingoing (s : Rate) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ingoing s t = radialEnvelope .inner s (z t)⁻¹ / t := by
  have hp : 0 < z t := mul_pos (by norm_num) (by linarith [(one_lt_inv₀ ht.1).mpr ht.2])
  let β := k s * 685 / 2184
  have hb : 685/2184 * k s = β := by unfold β; ring
  have ht' : 1 + (7/5)*z t = t⁻¹ := by rw [z]; ring
  have hs : z t^(1-β) = z t * (z t^β)⁻¹ := by
    rw [Real.rpow_sub hp,Real.rpow_one,div_eq_mul_inv]
  rw [radialEnvelope,inv_inv,hb,Real.inv_rpow hp.le,sub_eq_add_neg,Real.exp_add]
  change Real.exp (k s) * (z t ^ (-β) * Real.exp (-(k s) * z t) +
    (7/5) * (z t ^ (1-β) * Real.exp (-(k s) * z t))) = _
  rw [hs, Real.rpow_neg hp.le, neg_mul, div_eq_mul_inv _ t, ← ht']
  ring

/-- Compact chart t = y/(y+7/5). The response is Q/t, so the tensor
components in Geometry.Vector.realizes use t times this function. -/
def innerResponse (s : Rate) (a : Amplitude) : Geometry.Response :=
  fun t i => physicalSum .inner s a (z t)⁻¹ (Fin.castAdd 10 i) / t

theorem innerResponse_leading (s : Rate) (a : Amplitude) (i : Fin 10) :
    Tendsto (fun t => innerResponse s a t i / ingoing s t)
      (𝓝[>] (0:ℝ)) (𝓝 (innerSeed a i)) := by
  refine ((physicalSum_leading s a i).comp physical_radius_limit).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  rw [innerResponse, physical_ingoing s ht, div_div_div_cancel_right₀ ht.1.ne']
  rfl

theorem innerResponse_no_vector (s : Rate) {a : Amplitude} (ha : a ≠ 0)
    {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (F : Geometry.Vector δ) :
    ¬ F.realizes (w s) (innerResponse s a) :=
  Geometry.no_vector (bracket.1.trans_le s.property.1) ha (innerResponse_leading s a) hd F

#print axioms physicalSum_leading
#print axioms innerResponse_leading
#print axioms innerResponse_no_vector
end PC3461.Evans
