import Magnetization.Partition

/-!
# Uniform activity and the spatially averaged spin

At a configuration with minus set `S` the total spin is `|V| - 2 |S|`.
Summing the single-site observables therefore gives the Euler derivative
formula for the magnetization, including at complex activity.
-/

noncomputable section
namespace Magnetization

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Partition polynomial evaluated at uniform activity `t`. -/
def configZ (J : V → V → ℝ) (t : ℂ) : ℂ :=
  ∑ S : Finset V, (cutWeight J Finset.univ S : ℂ) * t ^ S.card

/-- Euler derivative of the partition polynomial, evaluated at `t`. -/
def configD (J : V → V → ℝ) (t : ℂ) : ℂ :=
  ∑ S : Finset V, (S.card : ℂ) * ((cutWeight J Finset.univ S : ℂ) * t ^ S.card)

/-- Magnetization expressed through the logarithmic derivative. -/
def configM (J : V → V → ℝ) (t : ℂ) : ℂ :=
  1 - 2 / (Fintype.card V : ℂ) * (configD J t / configZ J t)

theorem configSum_Z (J : V → V → ℝ) (t : ℂ) :
    configSum J Finset.univ (fun _ ↦ t) (fun _ ↦ 1) = configZ J t := by
  simp [configSum, configZ, Finset.powerset_univ]

theorem sum_spinAt (S : Finset V) :
    (∑ o : V, spinAt o S) = (Fintype.card V : ℂ) - 2 * S.card := by
  have h (o : V) : spinAt o S = 1 - 2 * (if o ∈ S then (1 : ℂ) else 0) := by
    by_cases ho : o ∈ S <;> simp [spinAt, ho]
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

theorem sum_configSum_spin (J : V → V → ℝ) (t : ℂ) :
    (∑ o : V, configSum J Finset.univ (fun _ ↦ t) (spinAt o)) =
      (Fintype.card V : ℂ) * configZ J t - 2 * configD J t := by
  unfold configSum configZ configD
  rw [Finset.powerset_univ, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, sum_spinAt, Finset.prod_const]
  ring

/-- The real magnetization is the spatial mean of the real parts. -/
theorem configM_eq [Nonempty V] (J : V → V → ℝ) (t : ℂ) (hne : configZ J t ≠ 0) :
    (configM J t).re =
      (∑ o : V, (configSum J Finset.univ (fun _ ↦ t) (spinAt o) /
        configSum J Finset.univ (fun _ ↦ t) (fun _ ↦ 1)).re) / (Fintype.card V : ℝ) := by
  have hc : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← Complex.re_sum, ← Complex.div_natCast_re, ← Finset.sum_div,
    sum_configSum_spin, configSum_Z, configM]
  congr 1
  field_simp

end Magnetization
