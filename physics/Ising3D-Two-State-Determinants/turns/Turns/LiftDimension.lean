import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Turns.LiftRank

/-! # Local dimension at the algebraic interpolation point -/

noncomputable section
namespace Turns.Lift

open Binary.Packed MvPolynomial

theorem nullity74 (x : Fin 96 → ℂ) (hr : (pressureJacobian 36 x).rank = 36) :
    Module.finrank ℂ (LinearMap.ker (pressureJacobian 36 x).mulVecLin) = 60 := by
  have h := (pressureJacobian 36 x).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hr, Module.finrank_pi, Fintype.card_fin] at h
  exact Nat.add_left_cancel (show 36 + _ = 36 + 60 from h)

/-- At the same algebraic solution, the tangent space of the matching equations
has complex dimension 60. -/
theorem pressure74_nullity :
    ∃ x : Fin 96 → ℂ, (∀ s, IsAlgebraic ℚ (x s)) ∧
      (∀ s, s ∉ Set.range column74 → x s = ((seed block74 s).val : ℂ)) ∧
      (∀ n ≤ 74, PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet (Unit.blocks x)) =
        algebraMap ℚ ℂ (Pressure.coeff n)) ∧
      (pressureJacobian 36 x).rank = 36 ∧
      Module.finrank ℂ (LinearMap.ker (pressureJacobian 36 x).mulVecLin) = 60 := by
  obtain ⟨x, ha, hf, hp, hr⟩ := pressure74_smooth
  exact ⟨x, ha, hf, hp, hr, nullity74 x hr⟩

/-- The formal partial derivatives give the strict differential of a polynomial. -/
theorem poly_strict {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℂ)
    (x : σ → ℂ) :
    HasStrictFDerivAt (fun y => eval y f)
      (∑ s, eval x (pderiv s f) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s)
      x := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, pderiv_C, map_zero]
    convert! hasStrictFDerivAt_const (𝕜 := ℂ) c x using 1
    ext v
    simp
  | add f g hf hg =>
    simp only [map_add]
    convert! hf.add hg using 1
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    simp only [pderiv_mul, map_add, map_mul, eval_X]
    have hi := hasStrictFDerivAt_apply (𝕜 := ℂ) i x
    convert! hi.mul hf using 1
    · ext y
      simp [mul_comm]
    · ext v
      simp only [sum_apply, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp [pderiv_X, Pi.single_apply, apply_ite, ite_mul]

/-- All nontrivial coordinates of the pressure jet through degree 74. -/
def jet74 (x : Fin 96 → ℂ) (i : Fin 36) : ℂ := logAt x (2*i.val+4)

def target74 (i : Fin 36) : ℂ := algebraMap ℚ ℂ (Pressure.coeff (2*i.val+4))

theorem jet74_eq_iff (x : Fin 96 → ℂ) :
    jet74 x = target74 ↔ ∀ n ≤ 74, logAt x n = algebraMap ℚ ℂ (Pressure.coeff n) := by
  constructor
  · intro h n hn
    by_cases hz : n = 0
    · subst n
      rw [logAt, PowerSeries.coeff_smul, Walk.ct_zero, smul_zero, Pressure.coeff_zero, map_zero]
    by_cases ht : n = 2
    · subst n
      rw [logAt_two, Pressure.coeff_two, map_zero]
    by_cases ho : n % 2 = 1
    · rw [logAt_odd _ _ ho, show n = 2*(n/2)+1 by omega, Pressure.coeff_odd, map_zero]
    let i : Fin 36 := ⟨n / 2 - 2, by omega⟩
    rw [show n = 2*i.val+4 by dsimp [i]; omega]
    exact congrFun h i
  · exact fun h => funext fun i => h (2*i.val+4) (by omega)

theorem strict_jet74 (x : Fin 96 → ℂ) :
    HasStrictFDerivAt jet74 ((pressureJacobian 36 x).mulVecLin.toContinuousLinearMap) x := by
  let p (i : Fin 36) := Binary.Gauge.pressure ℂ (2*i.val+3)
  let D (i : Fin 36) := ∑ j : Fin 96, eval x (pderiv j (p i)) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 96 => ℂ) j
  have hD : (pressureJacobian 36 x).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi D := by
    ext v i
    change (pressureJacobian 36 x).mulVec v i = D i v
    simp only [D, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rfl
  have hj : jet74 = fun y i => eval y (p i) := by
    funext y i
    exact (pressure_eval y (2*i.val+3)).symm
  rw [hD, hj]
  exact hasStrictFDerivAt_pi.mpr fun i => poly_strict (p i) x

/-- In a neighborhood of the algebraic point, the pressure jet and a kernel
coordinate form a chart. The matching set is the slice with first coordinate
`target74`. The inverse along this slice is strictly complex differentiable at
the center with derivative equal to the inclusion of the kernel. -/
theorem pressure74_local :
    ∃ x : Fin 96 → ℂ, (∀ s, IsAlgebraic ℚ (x s)) ∧
      (∀ s, s ∉ Set.range column74 → x s = ((seed block74 s).val : ℂ)) ∧
      (∀ n ≤ 74, logAt x n = algebraMap ℚ ℂ (Pressure.coeff n)) ∧
      (pressureJacobian 36 x).rank = 36 ∧
      Module.finrank ℂ (LinearMap.ker (pressureJacobian 36 x).mulVecLin) = 60 ∧
      ∃ chart : OpenPartialHomeomorph (Fin 96 → ℂ)
          ((Fin 36 → ℂ) × LinearMap.ker (pressureJacobian 36 x).mulVecLin),
        x ∈ chart.source ∧ chart x = (target74, 0) ∧
        (∀ y, (chart y).1 = jet74 y) ∧
        HasStrictFDerivAt (fun v => chart.symm (target74, v))
          (LinearMap.ker (pressureJacobian 36 x).mulVecLin).subtypeL 0 := by
  obtain ⟨x, ha, hf, hp, hr, hk⟩ := pressure74_nullity
  have hx := (jet74_eq_iff x).mpr hp
  have hs : (pressureJacobian 36 x).mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin, hr]
  have h := strict_jet74 x
  refine ⟨x, ha, hf, hp, hr, hk, h.implicitToOpenPartialHomeomorph _ _ hs,
    h.mem_implicitToOpenPartialHomeomorph_source hs, ?_, fun y => rfl, ?_⟩
  · rw [← hx]
    exact h.implicitToOpenPartialHomeomorph_self hs
  · rw [← hx]
    exact h.to_implicitFunction hs

end Turns.Lift
