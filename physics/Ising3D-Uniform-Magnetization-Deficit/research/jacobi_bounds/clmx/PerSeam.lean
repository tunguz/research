import PerBase

/-!
# Comparison under a relabeling and change of bonds

A spin relabeling preserves the partition function. Each altered directed
coupling contributes at most its absolute change to the log partition sum.
-/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V W : Type} [Fintype V] [Fintype W]

private theorem part_pullback (e : V ≃ W) (L : W → W → ℝ) (h : ℝ) :
    part (fun x y => L (e x) (e y)) (fun _ => h) = part L (fun _ => h) := by
  classical
  unfold part
  rw [← (e.symm.arrowCongr (Equiv.refl Bool)).sum_comp
      (mass (fun x y => L (e x) (e y)) (fun _ => h))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mass, hamiltonian, Equiv.arrowCongr_apply,
    Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply]
  have row (x : V) :
      (∑ y, L (e x) (e y) * sgn (σ (e x)) * sgn (σ (e y))) =
        ∑ y, L (e x) y * sgn (σ (e x)) * sgn (σ y) :=
    e.sum_comp (fun y => L (e x) y * sgn (σ (e x)) * sgn (σ y))
  simp_rw [row]
  rw [e.sum_comp (fun x => ∑ y, L x y * sgn (σ x) * sgn (σ y)),
      e.sum_comp (fun x => h * sgn (σ x))]

private theorem log_part_sub_le (K L : V → V → ℝ) (h : ℝ) :
    Real.log (part K (fun _ => h)) - Real.log (part L (fun _ => h)) ≤
      ∑ x, ∑ y, |K x y - L x y| := by
  let C := ∑ x, ∑ y, |K x y - L x y|
  have hsgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]
  have bound : part K (fun _ => h) ≤ Real.exp C * part L (fun _ => h) := by
    unfold part
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [mass, mass, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add]
    simp only [hamiltonian, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [← sub_mul, ← sub_mul]
    exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, hsgn, hsgn, mul_one, mul_one])
  have hlog := Real.log_le_log (part_pos _ _) bound
  rw [Real.log_mul (Real.exp_pos _).ne' (part_pos _ _).ne', Real.log_exp] at hlog
  exact sub_le_iff_le_add.mpr hlog

/-- A bound for the log partition change by the total size of coupling
perturbations after matching vertices by an equivalence. -/
theorem log_part_diff (e : V ≃ W) (J₁ : V → V → ℝ) (J₂ : W → W → ℝ) (h : ℝ) :
    |Real.log (DSS.part J₁ (fun _ => h)) - Real.log (DSS.part J₂ (fun _ => h))| ≤
      ∑ x, ∑ y, |J₁ x y - J₂ (e x) (e y)| := by
  rw [← part_pullback e J₂ h, abs_sub_le_iff]
  refine ⟨log_part_sub_le _ _ _, ?_⟩
  simp_rw [abs_sub_comm (J₁ _ _)]
  exact log_part_sub_le _ _ _

end Ising3D.Per
