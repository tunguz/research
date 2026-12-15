import EvansUnscaleRegular

/-! Endpoint behaviour of the exact solutions in the physical radius.
At the horizon, every inverse power is dominated by the ingoing
exponential. At infinity, y² times the jet has the prescribed TT limit. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans

def radialEnd : Side → Filter ℝ
  | .inner => 𝓝[>] (0:ℝ)
  | .outer => atTop

theorem radial_start (b : Side) (s : Rate) (j : Fin 5) (i : Fin 20) :
    Tendsto (fun y => ((Pack.family b).col s j).y (Symbol.arg b y) i)
      (radialEnd b) (𝓝 (Pack.initial b s j i)) := by
  have he : Tendsto (Symbol.arg b) (radialEnd b) (𝓝[>] (0:ℝ)) := by
    cases b
    · exact tendsto_id
    · exact tendsto_inv_atTop_nhdsGT_zero
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  obtain ⟨K,hK⟩ := ((Pack.family b).col s j).start i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (show ∀ᶠ x in radialEnd b, _ ≤ K * Symbol.arg b x from he.eventually hK)
  simpa using (hz.comp he).const_mul K

theorem horizon_envelope (s : Rate) (n : ℕ) :
    Tendsto (fun y : ℝ => (y⁻¹)^n * radialEnvelope .inner s y) (𝓝[>] 0) (𝓝 0) := by
  have hk := k_pos s
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) _ hk).comp
    tendsto_inv_nhdsGT_zero
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hw := hz.rpow_const (p := 685/2184 * k s) (Or.inr (by positivity))
  have ht := (h.const_mul (Real.exp (k s))).mul hw
  rw [mul_zero,zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, Real.rpow_natCast, radialEnvelope, sub_eq_add_neg,
    Real.exp_add,neg_mul]
  ring

theorem horizon_factor (s : Rate) (n : ℕ) (i : Fin 20) :
    Tendsto (fun y : ℝ => (y⁻¹)^n * radialEnvelope .inner s y * Symbol.diagonal .inner s y i)
      (𝓝[>] 0) (𝓝 0) := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i =>
    simp only [Symbol.diagonal,Fin.append_left]
    simpa using (horizon_envelope s n).mul_const ((Pack.weights .inner i:ℝ)/4)
  | right i =>
    have ht := ((horizon_envelope s n).add
      ((horizon_envelope s (n+1)).mul_const (k s))).mul_const ((Pack.weights .inner i:ℝ)/4)
    rw [zero_mul,add_zero,zero_mul] at ht
    refine ht.congr' (Eventually.of_forall fun y => ?_)
    simp only [Symbol.diagonal,Fin.append_right,pow_succ]
    ring

theorem physicalJet_horizon (s : Rate) (j : Fin 5) (n : ℕ) (i : Fin 20) :
    Tendsto (fun y : ℝ => (y⁻¹)^n * physicalJet .inner s j y i) (𝓝[>] 0) (𝓝 0) := by
  have ht := (horizon_factor s n i).mul (radial_start .inner s j i)
  simpa only [physicalJet, mul_assoc,zero_mul] using! ht

theorem physicalSum_horizon (s : Rate) (a : Amplitude) (n : ℕ) (i : Fin 20) :
    Tendsto (fun y : ℝ => (y⁻¹)^n * physicalSum .inner s a y i) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (physicalJet_horizon s j n i).mul_const (a j)
  simpa only [physicalSum,Finset.mul_sum,mul_assoc,zero_mul,Finset.sum_const_zero] using! ht

theorem outer_initial_unscaled (s : Rate) (j : Fin 5) (i : Fin 20) :
    Pack.scale .outer s i * Pack.initial .outer s j i =
      Pack.flatten (Infinity.seed (w s) (basisColumn j)) i := by
  rw [Pack.initial,Pack.initialJet,Arb.outerInitial,Infinity.scale_apply]
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i =>
    rw [Pack.scale_top,Pack.flat_left,Pack.flat_left]
    fin_cases i <;> norm_num [Pack.weights] <;> ring
  | right i =>
    rw [Pack.scale_outer,Pack.flat_right,Pack.flat_right]
    fin_cases i <;> norm_num [Pack.weights] <;> ring

theorem physicalJet_infinity (s : Rate) (j : Fin 5) (i : Fin 20) :
    Tendsto (fun y : ℝ => y^2 * physicalJet .outer s j y i) atTop
      (𝓝 (Pack.flatten (Infinity.seed (w s) (basisColumn j)) i)) := by
  have ht := (radial_start .outer s j i).const_mul (Pack.scale .outer s i)
  rw [outer_initial_unscaled] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [physicalJet,radialEnvelope,← radial_diagonal_one, show
    Symbol.diagonal .outer s y i = Symbol.diagonal .outer s 1 i from rfl]
  field_simp

theorem outer_seed_sum (s : Rate) (a : Amplitude) (i : Fin 20) :
    (∑ j, Pack.flatten (Infinity.seed (w s) (basisColumn j)) i * a j) =
      Pack.flatten (Infinity.seed (w s) a) i := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i =>
    simp only [Pack.flat_left,Infinity.seed]
    fin_cases i <;> norm_num [Junction.ttLift,Fin.sum_univ_succ,basisColumn] <;> ring
  | right i =>
    simp only [Pack.flat_right,Infinity.seed,Pi.smul_apply,smul_eq_mul]
    fin_cases i <;> norm_num [Junction.ttLift,Fin.sum_univ_succ,basisColumn] <;> ring

theorem physicalSum_infinity (s : Rate) (a : Amplitude) (i : Fin 20) :
    Tendsto (fun y : ℝ => y^2 * physicalSum .outer s a y i) atTop
      (𝓝 (Pack.flatten (Infinity.seed (w s) a) i)) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (physicalJet_infinity s j i).mul_const (a j)
  rw [outer_seed_sum] at ht
  simpa only [physicalSum,Finset.mul_sum,mul_assoc] using! ht

#print axioms radial_start
#print axioms physicalSum_horizon
#print axioms physicalSum_infinity
end PC3461.Evans
