import Turns.CubeRays
import Turns.Walk

/-! Rotation of displacement vectors in the walk model. -/

namespace Turns.Cube

open Walk (Site step rev)

lemma rotate_rev (g : G) (u : Ray) : rotate g (rev u) = rev (rotate g u) := by
  by_cases h : coeff g u.1 = 1 <;> simp [rev, rotate, h]

private def rotateSite (g : G) (x : Site) : Site :=
  fun j => (coeff g ((axes g).symm j) : ℤ) * x ((axes g).symm j)

private lemma rotateSite_apply (g : G) (x : Site) (i : Fin 3) :
    rotateSite g x (axes g i) = (coeff g i : ℤ) * x i := by simp [rotateSite]

private lemma rotateSite_one (x : Site) : rotateSite 1 x = x := by
  funext i
  simp [rotateSite]
  rfl

private lemma rotateSite_mul (g h : G) (x : Site) :
    rotateSite (g * h) x = rotateSite g (rotateSite h x) := by
  funext j
  obtain ⟨i,rfl⟩ := (axes (g * h)).surjective j
  rw [rotateSite_apply, map_mul, Equiv.Perm.mul_apply, rotateSite_apply,
      rotateSite_apply, coeff_mul, Units.val_mul, mul_assoc]

/-- Signed permutation of lattice coordinates induced by a proper rotation. -/
def sitePerm (g : G) : Site ≃+ Site where
  toFun := rotateSite g
  invFun := rotateSite g⁻¹
  left_inv x := by rw [← rotateSite_mul, inv_mul_cancel, rotateSite_one]
  right_inv x := by rw [← rotateSite_mul, mul_inv_cancel, rotateSite_one]
  map_add' x y := by
    funext i
    simp only [rotateSite, Pi.add_apply, mul_add]

lemma sitePerm_apply (g : G) (x : Site) (i : Fin 3) :
    sitePerm g x (axes g i) = (coeff g i : ℤ) * x i :=
  rotateSite_apply g x i

lemma sitePerm_mul (g h : G) (x : Site) :
    sitePerm (g * h) x = sitePerm g (sitePerm h x) :=
  rotateSite_mul g h x

/-- A rotated walk step is the image of the lattice displacement. -/
lemma step_rayPerm (g : G) (u : Ray) : step (rayPerm g u) = sitePerm g (step u) := by
  funext j
  obtain ⟨i,rfl⟩ := (axes g).surjective j
  rw [sitePerm_apply, rayPerm_apply]
  by_cases h : i = u.1
  · subst i
    rcases Int.units_eq_one_or (coeff g u.1) with e | e <;>
      cases b : u.2 <;> simp [step, rotate, b, e]
  · simp [step, h]

end Turns.Cube
