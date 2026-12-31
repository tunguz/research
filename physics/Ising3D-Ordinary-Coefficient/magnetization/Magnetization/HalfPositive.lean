import Magnetization.Partition

/-! Strict positivity of the partition sum and of its single-site coefficients
at strictly positive real activities, including absent interactions. -/

namespace Magnetization

variable {V : Type*} [DecidableEq V] {J : V → V → ℝ} {s : Finset V}

private theorem positive_config_terms (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    {z : V → ℂ} (hz : ∀ i ∈ s, 0 < ‖z i‖) (S : Finset V) (T : Finset V → Finset V) :
    0 < (∑ t ∈ s.powerset, (cutWeight J S (T t) : ℂ) *
      (∏ i ∈ t, (‖z i‖ : ℂ)) * 1).re := by
  simp only [mul_one, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_pos (fun t ht ↦ mul_pos ?_ ?_) s.powerset_nonempty
  · exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (hJ i j).1
  · exact Finset.prod_pos fun i hi ↦ hz i (Finset.mem_powerset.mp ht hi)

theorem configSum_pos (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    {z : V → ℂ} (hz : ∀ i ∈ s, 0 < ‖z i‖) :
    0 < (configSum J s (fun i ↦ (‖z i‖ : ℂ)) (fun _ ↦ 1)).re :=
  positive_config_terms hJ hz s id

theorem minusSum_pos (hJ : ∀ i j, 0 < J i j ∧ J i j ≤ 1)
    {z : V → ℂ} (hz : ∀ i ∈ s, 0 < ‖z i‖) (v : V) :
    0 < (minusSum J s v (fun i ↦ (‖z i‖ : ℂ)) (fun _ ↦ 1)).re :=
  positive_config_terms hJ hz (insert v s) (insert v)

end Magnetization
