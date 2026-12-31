import Magnetization.Gaussian
import Ising.Shared.Criticality.InfraredBounds.Bound
import Ising.PaperII.Pressure.LeeYang.Model

/-!
# Flow inequality with a uniform external field

Tilting the Gibbs law by the divergence of a flow amounts to shifting the
bond variables. Gaussian domination controls the exponential moment of
this observable. Symmetrizing the tilt gives the second moment bound,
without any assumption of spin reversal at fixed field.
-/

namespace Magnetization

open Ising3D Filter Topology

/-- The second moment consequence of a subgaussian bound for a finite sum.
The weights need not have total mass one. -/
private theorem square_sum_le_of_mgf {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hK : 0 < K) (Q : ℝ)
    (hb : ∀ t : ℝ, ∑ i, Real.exp (K * t * X i) * w i ≤
      Real.exp (K * t ^ 2 * Q / 2) * ∑ i, w i) :
    K * (∑ i, X i ^ 2 * w i) ≤ Q * ∑ i, w i := by
  have hc : Continuous (fun t : ℝ => Q * Real.exp (K * t ^ 2 * Q / 2) * ∑ i, w i) := by
    fun_prop
  have ht : Tendsto (fun t : ℝ => Q * Real.exp (K * t ^ 2 * Q / 2) * ∑ i, w i)
      (𝓝[>] 0) (𝓝 (Q * ∑ i, w i)) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let u := K * t ^ 2 * Q / 2
  have hpair : 2 * (∑ i, w i) + (K * t) ^ 2 * (∑ i, X i ^ 2 * w i) ≤
      2 * (Real.exp u * ∑ i, w i) := by
    rw [two_mul (Real.exp u * _)]
    refine le_trans ?_ (add_le_add (hb t) (by simpa only [neg_sq] using hb (-t)))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc ((K * t) ^ 2), ← add_mul, ← add_mul, ← mul_pow, mul_neg, neg_mul]
    apply mul_le_mul_of_nonneg_right _ (hw i)
    have h := infra_one_add_sq_le_cosh (K * t * X i)
    rw [Real.cosh_eq] at h
    linarith
  have hexp := mul_le_mul_of_nonneg_right (infra_exp_sub_one_le u)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i)
  apply le_of_mul_le_mul_left _ (show 0 < K * t ^ 2 by positivity)
  dsimp [u] at hpair hexp ⊢
  linarith only [hpair, hexp]

/-- Evaluate the partition function for the bond field `-t g` in terms
of the actual field-dependent weights from the finite torus model. -/
private theorem tilted_partition (L : ℕ) [NeZero L] (h3 : 3 ≤ L) (K h : ℝ)
    (g : InfraSite L → Fin 3 → ℝ) (t : ℝ) :
    Real.exp (K * t ^ 2 * infraEnergy g / 2) *
        fieldZ Finset.univ (infraEdges L) K h (fun x y => -t * infraFieldOf g x y) =
      Real.exp (-K * (infraEdges L).card) *
        ∑ S : Finset (InfraSite L), Real.exp (K * t * (∑ x, spin S x * infraDiv g x)) *
          p2E_weight L K h S := by
  rw [fieldZ, Finset.powerset_univ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hpair : ∑ e ∈ infraEdges L, pairSpin S e =
      ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) := by
    rw [infraEdges_sum L h3, ← Finset.univ_product_univ, Finset.sum_product]
    rfl
  rw [p2E_weight, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  simp only [infraTerm_eq, infraLin_smul, infraQuad_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    infraLin_infraFieldOf_sum L h3, infraQuad_infraFieldOf_sum L h3, hpair]
  ring

/-- The infrared bound in flow form, valid at every uniform field `h`.
In particular this covers the positive fields used in Appendix A. -/
theorem field_flow_bound (L : ℕ) [NeZero L] (hL : 2 ∣ L) (h3 : 3 ≤ L)
    {K : ℝ} (hK : 0 < K) (h : ℝ) (g : InfraSite L → Fin 3 → ℝ) :
    K * p2E_gibbs L K h (fun S => (∑ x, spin S x * infraDiv g x) ^ 2) ≤ infraEnergy g := by
  have h0 := tilted_partition L h3 K h g 0
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul, mul_zero, zero_div,
    Real.exp_zero, one_mul] at h0
  rw [p2E_gibbs, ← mul_div_assoc, div_le_iff₀ (exAH_Z_pos L K h)]
  refine square_sum_le_of_mgf (p2E_weight L K h) (fun S => ∑ x, spin S x * infraDiv g x)
    (fun S => (Real.exp_pos _).le) hK _ ?_
  intro t
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-K * (infraEdges L).card))
  rw [← tilted_partition L h3 K h g t, mul_left_comm (Real.exp (-K * _)), ← h0]
  exact mul_le_mul_of_nonneg_left (field_gaussian L hL hK.le h _) (Real.exp_pos _).le

end Magnetization
