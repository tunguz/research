import Turns.LiftWalk
import Turns.Unit

/-!
# Independent directed turns through degrees 74 and 148

All coordinates here are entries of the 24 independent turn matrices. The
straight and reversal blocks in `Unit.blocks` are the identity and zero.
-/

noncomputable section
namespace Turns.Lift

open MvPolynomial Binary.Packed

/-- Algebraic interpolation of the actual pressure, with smooth integral
coefficient map and all unselected entries kept at the seed representatives. -/
theorem pressure74 :
    ∃ x : Fin 96 → ℂ, (∀ s, IsAlgebraic ℚ (x s)) ∧
      (∀ s, s ∉ Set.range column74 → x s = ((seed block74 s).val : ℂ)) ∧
      (∀ n ≤ 74, PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet (Unit.blocks x)) =
        algebraMap ℚ ℂ (Pressure.coeff n)) ∧
      (Matrix.of fun i j => aeval x (pderiv (column74 j) (Unit.F 36 i))).det ≠ 0 := by
  obtain ⟨A, hA, he⟩ := Pressure.exp_integral
  let Λ (n : ℕ) := PowerSeries.coeff n A
  obtain ⟨x, halg, hfixed, hroot, hdet⟩ := interpolate74
    (Unit.jacobianIdentity column74 block74) (by simp)
    (fun i => Unit.unit_seed Seed.scalar_exp Seed.scalar_exp_q (2*i.val+4) (by omega))
    Λ (Pressure.exp_mod_two A hA he)
  exact ⟨x, halg, hfixed, pressure_of_even (unitAt_zero x) (unitAt_two x) (unitAt_odd x)
    (unitAt_rec x) (pressure_expJet hA he 74) hroot, hdet⟩

/-- No nonzero complex polynomial vanishes on the image of the scaled
logarithmic coefficient map in the 73 even orders from 4 to 148. -/
theorem pressure_dominant148 (P : MvPolynomial (Fin 73) ℂ)
    (hP : ∀ x : Fin 96 → ℂ, eval (fun i : Fin 73 =>
      PowerSeries.coeff (2*i.val+4) ((1 / 4 : ℂ) • Walk.ctLogDet (Unit.blocks x))) P = 0) :
    P = 0 :=
  dominant_log (fun x i => aeval x (Unit.F 73 i)) (fun x i => logAt x (2*i.val+4))
    (dominant148 (Unit.jacobianIdentity Binary.column148 block148) (by simp))
    (fun x i => logAt_rec x i) P hP

end Turns.Lift
