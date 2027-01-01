import PerLower
import PerFree

/-!
# Sharp critical periodic pressure correction on the simple cubic lattice

The reference bulk pressure is the thermodynamic limit with free
boundaries. Throughout, N is the number of sites along one periodic side.
The asserted constants are existential, and need not be equal.
-/

noncomputable section
namespace Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- The zero-field log partition function per spin, with three directed
positive steps from each site. Side zero is a dummy value. -/
def cubicPeriodicPressure (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    Real.log (∑ σ : (Fin 3 → ZMod n) → Bool, Real.exp
      (criticalBeta * ∑ x, ∑ i : Fin 3, DSS.sgn (σ x) *
        DSS.sgn (σ (x + Pi.single i 1)))) / (n : ℝ)^3

theorem periodic_eq : cubicPeriodicPressure = Per.pressure 0 := by
  funext n
  by_cases hn : n = 0
  · simp [cubicPeriodicPressure, Per.pressure, hn]
  let _ : NeZero n := ⟨hn⟩
  simp only [cubicPeriodicPressure, Per.pressure, dite_eq_right hn, Per.pres, Per.lp,
    Per.Z_eq_bondZ, Per.bondZ, Per.forward, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.mul_sum, mul_assoc]

/-- The upper bound at critical coupling holds simultaneously for
every real reduced field, with one size threshold and one constant. -/
theorem periodic_pressure_uniform :
    ∃ (p : ℝ → ℝ) (C : ℝ), 0 < C ∧
      (∀ h, Tendsto (Per.freePressure h) atTop (𝓝 (p h))) ∧
      (∀ h, Tendsto (Per.pressure h) atTop (𝓝 (p h))) ∧
      (∀ h n, 0 < n → p h ≤ Per.pressure h n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ h, Per.pressure h n - p h ≤ C / (n : ℝ)^3 := by
  obtain ⟨ν⟩ := UniqueCFT.critical_state_nonempty
  obtain ⟨p,C,hC,hp,hs,hu⟩ := Per.uniform ν
  exact ⟨p,C,hC,fun h => Per.free_limit (hp h),hp,hs,hu⟩

/-- The zero-field pressure excess has exact order 1/N³ for all
sufficiently large integer periods, including odd ones. -/
theorem sharp_periodic_pressure :
    ∃ p c C : ℝ, 0 < c ∧ 0 < C ∧
      Tendsto (Per.freePressure 0) atTop (𝓝 p) ∧
      Tendsto cubicPeriodicPressure atTop (𝓝 p) ∧
      ∀ᶠ n : ℕ in atTop,
        c / (n : ℝ)^3 ≤ cubicPeriodicPressure n - p ∧
        cubicPeriodicPressure n - p ≤ C / (n : ℝ)^3 := by
  obtain ⟨p,C,hC,hfree,hp,hs,hu⟩ := periodic_pressure_uniform
  obtain ⟨c,hc,hl⟩ := Per.positive_gap hp hs hu
  rw [periodic_eq]
  exact ⟨p 0,c,C,hc,hC,hfree 0,hp 0,hl.and (hu.mono fun _ h => h 0)⟩

end Ising3D

#print axioms Ising3D.periodic_pressure_uniform
#print axioms Ising3D.sharp_periodic_pressure
