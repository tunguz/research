import Magnetization.TorusCovariance

/-!
# The constant mode of the field-dependent Gibbs covariance

For any real site weights, subtracting their average removes exactly the
contribution of the uniform susceptibility to the variance. Translation
invariance identifies the mixed moment with the total spin, so no spin
reversal at the given field is needed.
-/

noncomputable section
namespace Magnetization.Fourier

open Ising3D Finset

variable {L : ℕ} [NeZero L]

/-- Connected variance of an arbitrary real linear combination of spins. -/
def spinVar (K h : ℝ) (b : InfraSite L → ℝ) : ℝ :=
  p2E_gibbs L K h (fun S => (∑ x, b x * spin S x) ^ 2) -
    (p2E_gibbs L K h (fun S => ∑ x, b x * spin S x)) ^ 2

private theorem gibbs_linear (K h : ℝ) (b : InfraSite L → ℝ)
    (F : InfraSite L → Finset (InfraSite L) → ℝ) :
    p2E_gibbs L K h (fun S => ∑ x, b x * F x S) =
      ∑ x, b x * p2E_gibbs L K h (F x) := by
  simp only [p2E_gibbs, ← mul_div_assoc, ← sum_div, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- A row of the two-point function has the same sum at every site. -/
private theorem gibbs_spin_total (K h : ℝ) (x : InfraSite L) :
    p2E_gibbs L K h (fun S => spin S x * p2E_totalSpin L S) =
      p2E_gibbs L K h (fun S => p2E_totalSpin L S ^ 2) / (L : ℝ)^3 := by
  have hv : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hr := gibbs_linear K h (fun _ : InfraSite L => (1 : ℝ))
    (fun y S => spin S x * spin S y)
  simp only [one_mul, ← mul_sum] at hr
  rw [totalSpin_square, mul_div_cancel_left₀ _ hv]
  refine hr.trans ?_
  simp_rw [field_pair_mean K h x]
  exact Equiv.sum_comp (Equiv.subLeft x)
    (fun y => p2E_gibbs L K h (fun S => spin S 0 * spin S y))

private theorem gibbs_diff_sq (K h c : ℝ) (X Y : Finset (InfraSite L) → ℝ) :
    p2E_gibbs L K h (fun S => (X S - c * Y S) ^ 2) =
      p2E_gibbs L K h (fun S => X S ^ 2) -
        2 * c * p2E_gibbs L K h (fun S => X S * Y S) +
        c ^ 2 * p2E_gibbs L K h (fun S => Y S ^ 2) := by
  simp only [p2E_gibbs, ← mul_div_assoc, ← sub_div, ← add_div, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun S _ => by ring

/-- Splitting off the constant component leaves a second moment, because
the mean of the spin observable with mean-zero coefficients vanishes. -/
theorem spinVar_split (K h : ℝ) (b : InfraSite L → ℝ) :
    spinVar K h b =
      p2E_gibbs L K h (fun S =>
        (∑ x, spin S x * (b x - (∑ y, b y) / Fintype.card (InfraSite L))) ^ 2) +
      deriv (p2E_mag L K) h / (L : ℝ)^3 * (∑ x, b x)^2 := by
  let X := fun S : Finset (InfraSite L) => ∑ x, b x * spin S x
  let c := (∑ y, b y) / (L : ℝ)^3
  have hX : p2E_gibbs L K h X = c * p2E_gibbs L K h (p2E_totalSpin L) := by
    unfold X
    rw [gibbs_linear K h b (fun x S => spin S x)]
    simp only [field_site_mean, ← sum_mul, p2E_mag, c]
    ring
  have hXT : p2E_gibbs L K h (fun S => X S * p2E_totalSpin L S) =
      c * p2E_gibbs L K h (fun S => p2E_totalSpin L S ^ 2) := by
    simp only [X, sum_mul, mul_assoc]
    rw [gibbs_linear K h b (fun x S => spin S x * p2E_totalSpin L S)]
    simp only [gibbs_spin_total, ← sum_mul, c]
    ring
  have hproj (S : Finset (InfraSite L)) :
      (∑ x, spin S x * (b x - (∑ y, b y) / Fintype.card (InfraSite L))) =
        X S - c * p2E_totalSpin L S := by
    rw [exAH_pt_card_site, Nat.cast_pow]
    simp only [X, c, p2E_totalSpin, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_comm _ ((∑ y, b y) / (L : ℝ)^3)]
    congr 1
    exact sum_congr rfl fun x _ => mul_comm _ _
  simp_rw [hproj]
  rw [gibbs_diff_sq, hXT, spinVar, hX, (p2E_hasDerivAt_mag_variance L K h).deriv]
  unfold X c
  ring

end Magnetization.Fourier
