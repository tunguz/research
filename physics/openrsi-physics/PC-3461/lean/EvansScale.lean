import EvansHorizonFlow

/- The same diagonal preconditioning on both blocks of the horizon jet. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Horizon

def weights : Ten := ![1, 2, 1/2, 1/2, 4, 1, 1, 1/4, 1/4, 1/4]

def scale (d : Ten) : Jet →L[ℝ] Jet := cl {
  toFun := fun z => ((fun i => d i * z.1 i), (fun i => d i * z.2 i))
  map_add' := by intros; ext <;> simp [mul_add]
  map_smul' := by intros; ext <;> simp [mul_left_comm]
}

def conj (B : Jet →L[ℝ] Jet) : Jet →L[ℝ] Jet :=
  (scale (fun i => (weights i)⁻¹)).comp (B.comp (scale weights))

def scaledEnvelope : ℝ :=
  ‖conj (cl P)‖ + ‖conj (cl (Z-P))‖ + ‖conj (nil 0)‖ +
  ‖conj (nil 1)‖ + ‖conj (nil 2)‖ + ‖conj (nil 3)‖

theorem scale_apply (d : Ten) (z : Jet) :
    scale d z = ((fun i => d i * z.1 i), (fun i => d i * z.2 i)) := rfl

theorem weights_ne (i : Fin 10) : weights i ≠ 0 := by
  fin_cases i <;> norm_num [weights]

theorem scale_inv (z : Jet) : scale weights (scale (fun i => (weights i)⁻¹) z) = z := by
  ext i <;> simp [scale_apply, weights_ne]

theorem inv_scale (z : Jet) : scale (fun i => (weights i)⁻¹) (scale weights z) = z := by
  ext i <;> simp [scale_apply, weights_ne]

#print axioms scale_inv
#print axioms inv_scale
end PC3461.Evans.Horizon
