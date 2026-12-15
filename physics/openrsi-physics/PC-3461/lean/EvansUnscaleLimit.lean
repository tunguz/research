import EvansUnscaleFraction
import EvansCodazziJunction

/-! Decay of the constraint densities for every physical solution.
The normalizable limit at infinity cancels against the leading
constraint rows by the exact transverse-traceless relations. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans
open Symbol

theorem codazzi_proper : ∀ i j, properFraction (codazzi i j) := by decide +kernel

theorem codazzi_leading (u : ℝ) (a : Amplitude) (i : Fin 5) :
    (∑ j, reverseVal (codazzi i j) 0 u * Pack.flatten (Infinity.seed u a) j) = 0 := by
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [Pack.flat_left,Pack.flat_right,Infinity.seed,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,reverseVal,reverseNum,reverseDen,totalDegree,
    Fraction.zero,codazzi,Fin.castAdd,Fin.natAdd,Fin.castLE,Junction.ttLift] <;> ring

theorem codazzi_inner_decay (s : Rate) (a : Amplitude) (i : Fin 5) :
    Tendsto (fun y => (constraintMatrix y (w s) *ᵥ physicalSum .inner s a y) i)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    radial_fraction_horizon (codazzi i j) (w s) s a j
  simpa only [Finset.sum_const_zero] using! ht

theorem codazzi_outer_decay (s : Rate) (a : Amplitude) (i : Fin 5) :
    Tendsto (fun y => y^2 * (constraintMatrix y (w s) *ᵥ physicalSum .outer s a y) i)
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (radial_fraction_infinity (codazzi i j) (codazzi_proper i j) (w s)).mul
      (physicalSum_infinity s a j)
  rw [codazzi_leading] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  simp only [constraintMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem physicalSum_constraints (b : Side) (s : Rate) (a : Amplitude) (i : Fin 5) :
    Tendsto (fun y => y*(5*y+26) * (constraintMatrix y (w s) *ᵥ physicalSum b s a y) i)
      (radialEnd b) (𝓝 0) := by
  cases b with
  | inner =>
    have h : Continuous (fun y : ℝ => y*(5*y+26)) := by fun_prop
    simpa only [mul_zero] using!
      ((h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul (codazzi_inner_decay s a i))
  | outer =>
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 26).const_add 5
    have ht := h.mul (codazzi_outer_decay s a i)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    rw [← mul_assoc]
    congr 1
    field_simp

#print axioms codazzi_proper
#print axioms codazzi_leading
#print axioms physicalSum_constraints
end PC3461.Evans
