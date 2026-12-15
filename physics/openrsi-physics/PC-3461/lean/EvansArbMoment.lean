import EvansArb
import EvansHorizonJet

/- Match the separate first-order horizon calculation with the literal
sparse coefficient at degree one in the scaled variable. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Arb

theorem w_over_k (s : Rate) : w s / k s = 130 / 399 * Real.sqrt 57 := by
  have he : Real.sqrt (2793 / 16900) = 7/130 * Real.sqrt 57 := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  rw [div_eq_iff (k_pos s).ne', k, he]
  have h : (Real.sqrt 57)^2 = 57 := Real.sq_sqrt (by norm_num)
  linear_combination -w s / 57 * h

private theorem slot_eq (x : Horizon.Jet) :
    (fun i => slot i x) = ![x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.1 9,
      x.2 0,x.2 1,x.2 2,x.2 3,x.2 4,x.2 5,x.2 6,x.2 7,x.2 8,x.2 9] := by
  funext i
  fin_cases i <;> rfl

private theorem C0eq (s : Rate) (x : Horizon.Jet) :
    C .inner s 0 x = (innerDen 0 : ℝ)⁻¹ •
      ((fun i : Fin 10 => eval s (inner0 (Fin.castAdd 10 i)) x),
      (fun i : Fin 10 => eval s (inner0 (Fin.natAdd 10 i)) x)) := rfl

private theorem scale_eq (s : Rate) (x : Horizon.Jet) :
    (radius • Horizon.conj (Horizon.cl (Horizon.M₁ (k s.val)))) x =
      radius • Horizon.scale (fun i => (Horizon.weights i)⁻¹)
        (Horizon.M₁ (k s.val) (Horizon.scale Horizon.weights x)) := rfl

theorem C_zero (s : Rate) :
    C .inner s 0 = radius • Horizon.conj (Horizon.cl (Horizon.M₁ (k s.val))) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [C0eq, scale_eq]
  have hs (i : Fin 20) : slot i x = _ := congrFun (slot_eq x) i
  ext i <;> fin_cases i <;>
    norm_num [innerDen, inner0, eval, mono, hs, Horizon.M₁_eq, Horizon.lower,
      Horizon.scale_apply, Horizon.weights, radius, w_over_k] <;> ring

#print axioms w_over_k
#print axioms C_zero
end PC3461.Evans.Arb
