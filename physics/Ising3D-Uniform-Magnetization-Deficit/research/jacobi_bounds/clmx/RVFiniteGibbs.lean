import IsingI.Wall.Basic
import NonzeroQFT.SelectionSymmetry

/-! A homogeneous or spatially varying field is an exponential tilt of
the free zero-field Gibbs law on the same box. -/

open ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Ising3D

-- The bond calculation follows the private mass identity in IsingI.Shell.Mirror.
private theorem rv_mass {N : ℕ} (Q : ↥(box N) → ℝ) (σ : BoxConfig N) :
    DSS.mass (IsingI.Wall.J (box N)) Q σ =
      weight criticalBeta .free σ * Real.exp (∑ x, Q x * DSS.sgn (σ x)) := by
  rw [DSS.mass, DSS.hamiltonian, Real.exp_add, weight_eq_exp_freeEnergyForward]
  congr 2
  rw [freeEnergyForward, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [IsingI.Wall.J, Finset.sum_mul]
  rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x.val + Pi.single i 1 ∈ box N
  · rw [Finset.sum_eq_single_of_mem (⟨_, h⟩ : ↥(box N)) (Finset.mem_univ _) ?_]
    · simp [localSpin, h, x.property, DSS.sgn]
    · intro y _ hy
      simp [show y.val ≠ x.val + Pi.single i 1 from fun he => hy (Subtype.ext he)]
  · rw [Finset.sum_eq_zero]
    · simp [localSpin, h]
    · intro y _
      have hy : y.val ≠ x.val + Pi.single i 1 := fun he => h (he ▸ y.property)
      simp [hy]

private theorem weighted_mean {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F Q : V → ℝ) (W : (V → Bool) → ℝ)
    (h : ∀ σ, DSS.mass J Q σ = W σ * Real.exp (∑ x, Q x * DSS.sgn (σ x))) :
    (∑ x, F x * DSS.mean J Q x) =
      (∑ σ : V → Bool, (∑ x, F x * DSS.sgn (σ x)) *
        Real.exp (∑ x, Q x * DSS.sgn (σ x)) * W σ) /
      ∑ σ : V → Bool, Real.exp (∑ x, Q x * DSS.sgn (σ x)) * W σ := by
  simp only [DSS.mean, DSS.average, DSS.part, h, ← mul_div_assoc, ← Finset.sum_div]
  refine congrArg₂ (· / ·) ?_ ?_
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (by ext i; simp) fun σ _ => ?_
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  · exact Finset.sum_congr (by ext i; simp) fun _ _ => mul_comm _ _

/-- A linear statistic in a finite field equals its tilted numerator
divided by the exponential moment, both taken at zero field. -/
theorem rv_gibbs (N : ℕ) (F Q : ↥(box N) → ℝ) :
    (∑ x : ↥(box N), F x * DSS.mean (IsingI.Wall.J (box N)) Q x) =
      boxExpectation N criticalBeta .free (fun σ =>
        (∑ x, F x * DSS.sgn (σ x)) * Real.exp (∑ x, Q x * DSS.sgn (σ x))) /
      boxExpectation N criticalBeta .free (fun σ =>
        Real.exp (∑ x, Q x * DSS.sgn (σ x))) := by
  have hZ : 0 < ∑ σ : BoxConfig N, weight criticalBeta .free σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold boxExpectation
  rw [div_div_div_cancel_right₀ hZ.ne']
  exact weighted_mean _ F Q (weight criticalBeta .free) (rv_mass Q)

end Ising3D
