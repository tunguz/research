import DefDefs

/-! Finite field derivatives for bond sums and periodic cubes. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V : Type} [Fintype V]

section Uniform
open scoped Classical
variable (K : V → V → ℝ)

private def uniformZ (h : ℝ) := part K (fun _ => h)

private theorem mass_deriv (σ : V → Bool) (h : ℝ) :
    HasDerivAt (fun t => mass K (fun _ => t) σ)
      (mass K (fun _ => h) σ * fieldEnergy (fun _ => 1) σ) h := by
  apply HasDerivAt.exp
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun x _ => (hasDerivAt_id' h).mul_const (sgn (σ x)))).const_add _

private theorem uniform_deriv (h : ℝ) :
    HasDerivAt (uniformZ K)
      (∑ σ, mass K (fun _ => h) σ * fieldEnergy (fun _ => 1) σ) h :=
  HasDerivAt.fun_sum (fun σ _ => mass_deriv K σ h)

private theorem uniform_diff2 (h : ℝ) :
    DifferentiableAt ℝ (deriv (uniformZ K)) h := by
  rw [funext (fun t => (uniform_deriv K t).deriv)]
  exact DifferentiableAt.fun_sum fun σ _ =>
    (mass_deriv K σ h).differentiableAt.mul_const _

private theorem uniform_tot (h : ℝ) :
    tot (uniformZ K) h = ∑ x, mean K (fun _ => h) x := by
  rw [tot, (uniform_deriv K h).deriv]
  simpa only [one_mul, average, uniformZ] using
    IsingI.Barrier.average_energy K (fun _ => h) (fun _ => 1)

private theorem uniform_zero : deriv (uniformZ K) 0 = 0 := by
  have he := uniform_tot K 0
  simp only [tot, show (fun _ : V => (0 : ℝ)) = 0 from rfl, mean_zero,
    Finset.sum_const_zero] at he
  exact (div_eq_zero_iff.mp he).resolve_right (part_pos K _).ne'

end Uniform

section Bonds
variable [DecidableEq V] (f : V → Fin 3 → V)

private def bondCoupling (x y : V) := ∑ i, if y = f x i then criticalBeta else 0

private theorem bond_uniform : bondZ f = uniformZ (bondCoupling f) := by
  funext h
  unfold bondZ uniformZ part
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · exact congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)
  unfold mass hamiltonian
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bondCoupling, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']

theorem bond_pos (h : ℝ) : 0 < bondZ f h := by
  rw [bond_uniform]
  exact part_pos _ _

theorem bond_diff (h : ℝ) : DifferentiableAt ℝ (bondZ f) h := by
  rw [bond_uniform]
  exact (uniform_deriv _ h).differentiableAt

theorem bond_diff2 (h : ℝ) : DifferentiableAt ℝ (deriv (bondZ f)) h := by
  rw [bond_uniform]
  exact uniform_diff2 _ h

theorem bond_zero : deriv (bondZ f) 0 = 0 := by
  rw [bond_uniform]
  exact uniform_zero _

end Bonds

theorem tot_Z (n : ℕ) [NeZero n] (h : ℝ) :
    tot (Z n) h = (n : ℝ)^3 * periodicMean h n := by
  have hn := NeZero.ne n
  rw [periodicMean, dite_eq_right hn, mul_div_cancel₀ _ (by positivity)]
  exact uniform_tot (J n) h

theorem var0_Z (n : ℕ) [NeZero n] : var0 (Z n) = (n : ℝ)^3 * chi n := by
  have hn := NeZero.ne n
  rw [chi, dite_eq_right hn, mul_div_cancel₀ _ (by positivity)]

/-- At zero field the first derivative vanishes, so the logarithmic second
derivative is the ordinary second derivative divided by the partition sum. -/
theorem chi_eq (n : ℕ) [NeZero n] : deriv (fun h => periodicMean h n) 0 = chi n := by
  have hz : uniformZ (J n) 0 ≠ 0 := (part_pos _ _).ne'
  simp only [periodicMean, chi, dite_eq_right (NeZero.ne n), ← uniform_tot, tot]
  rw [deriv_div_const, deriv_fun_div (uniform_diff2 (J n) 0)
    (uniform_deriv (J n) 0).differentiableAt hz, uniform_zero, zero_mul, sub_zero,
    sq, mul_div_mul_right _ _ hz]
  rfl

end Ising3D.Per
