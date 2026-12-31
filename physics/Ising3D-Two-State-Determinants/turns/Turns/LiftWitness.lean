import Turns.BinaryJacobian
import Turns.LiftBinary
import Turns.Seed

/-! # The two binary certificates and smooth interpolation -/

namespace Turns.Lift

open MvPolynomial Binary.Packed

theorem JacobianIdentity.det74 {F : Fin 36 → MvPolynomial (Fin 96) ℤ} {U : ℕ → ZMod 2}
    (h : JacobianIdentity F column74 block74 U) (hU : U 0 = 1) :
    (Matrix.of fun i j => aeval (seed block74) (pderiv (column74 j) (F i))).det ≠ 0 := by
  rw [h.det_eq hU]
  exact Binary.coeff_det74

theorem JacobianIdentity.det148 {F : Fin 73 → MvPolynomial (Fin 96) ℤ} {U : ℕ → ZMod 2}
    (h : JacobianIdentity F Binary.column148 block148 U) (hU : U 0 = 1) :
    (Matrix.of fun i j => aeval (seed block148) (pderiv (Binary.column148 j) (F i))).det ≠ 0 := by
  rw [h.det_eq hU]
  exact Binary.coeff_det148

/-- Coefficients of the fourth power of a candidate integral partition series. -/
def fourth (Λ : ℕ → ℤ) : ℕ → ℤ := Seed.conv (Seed.conv Λ Λ) (Seed.conv Λ Λ)

/-- The condition on the target series only uses degrees zero through 18. -/
theorem interpolate74 {F : Fin 36 → MvPolynomial (Fin 96) ℤ} {U : ℕ → ZMod 2}
    (h : JacobianIdentity F column74 block74 U) (hU : U 0 = 1)
    (hF : ∀ i : Fin 36, aeval (seed block74) (F i) =
      (Seed.conv Seed.scalarUnit Seed.scalarUnit (2*i.val+4) : ZMod 2))
    (Λ : ℕ → ℤ) (hΛ : ∀ n ≤ 18, Λ n % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0) :
    ∃ x : Fin 96 → ℂ, (∀ s, IsAlgebraic ℚ (x s)) ∧
      (∀ s, s ∉ Set.range column74 → x s = ((seed block74 s).val : ℂ)) ∧
      (∀ i, aeval x (F i) = (fourth Λ (2*i.val+4) : ℂ)) ∧
      (Matrix.of fun i j => aeval x (pderiv (column74 j) (F i))).det ≠ 0 := by
  let target (i : Fin 36) := fourth Λ (2*i.val+4)
  have ht (i : Fin 36) : aeval (seed block74) (F i) = (target i : ZMod 2) := by
    rw [hF, ZMod.intCast_eq_intCast_iff']
    exact Seed.seed74 Seed.scalar_exp Seed.scalar_exp_q hΛ _ (by omega)
  obtain ⟨y, hfixed, hroot, hdet⟩ :=
    interpolate (AlgebraicClosure ℚ) F column74 (seed block74) target ht (h.det74 hU)
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ψ := φ.restrictScalars ℤ
  refine ⟨fun s => ψ (y s), fun s => IsAlgebraic.algHom φ
    (Algebra.IsAlgebraic.isAlgebraic (y s)), ?_, ?_, ?_⟩
  · intro s hs
    exact (congrArg ψ (hfixed s hs)).trans (map_natCast ψ _)
  · intro i
    rw [← comp_aeval_apply]
    exact (congrArg ψ (hroot i)).trans (map_intCast ψ _)
  · rw [← aeval_minor] at hdet ⊢
    rw [← comp_aeval_apply]
    exact (map_ne_zero_iff ψ ψ.injective).mpr hdet

/-- Dominance of the integral coefficient map through degree 148. -/
theorem dominant148 {F : Fin 73 → MvPolynomial (Fin 96) ℤ} {U : ℕ → ZMod 2}
    (h : JacobianIdentity F Binary.column148 block148 U) (hU : U 0 = 1)
    (P : MvPolynomial (Fin 73) ℂ)
    (hP : ∀ x : Fin 96 → ℂ, eval (fun i => aeval x (F i)) P = 0) : P = 0 :=
  dominant ℂ F Binary.column148 (seed block148) (h.det148 hU) P hP

end Turns.Lift
