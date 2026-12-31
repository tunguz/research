import Turns.ReversalProjectionMomentsSpecialize

/-!
# Leading polynomial of the projected determinant

The specialization at V = 0 is performed only on the polynomial star.
The full Laurent ring contains V⁻¹, so it would be incorrect to evaluate
the original quotient there.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole

open PowerSeries Input.Formula
variable {R U : Type*} [CommRing R] [CommRing U]

def diag (M y v : R) := 1 - M*y*(1-v)
def axisFactor (M B y v : R) := diag (M-B) y v

def star (M B y : R) (v : Fin 3 → R) : R :=
  let f j := axisFactor M B y (v j)
  let h j := diag M y (v j)
  f 0*f 1*f 2 + (h 0-f 0)*f 1*f 2 + (h 1-f 1)*f 2*f 0 + (h 2-f 2)*f 0*f 1

variable (D : Input R) (φ : Phases R →+* U) (y : U)
variable (ha : scalar φ D.a₀ = 0) (hr : scalar φ D.ρ = 0) (hl : scalar φ D.ℓ = 0)

include ha hr in
theorem base_H (j : Fin 3) : H D φ y 0 j = diag (scalar φ D.M) y (φ (V j)) := by
  simp only [H, L, Input.w, map_sub, map_mul, scalar_const, map_add, map_one, hr, ha, diag]
  ring

include ha hr hl in
theorem base_F (j : Fin 3) :
    F D φ y 0 j = axisFactor (scalar φ D.M) (scalar φ D.B) y (φ (V j)) := by
  simp only [F, L, Input.w, map_sub, map_mul, scalar_const, map_add, map_one,
    hr, ha, hl, diag, axisFactor]
  ring

include ha hr hl in
theorem base :
    value D φ y 0 = star (scalar φ D.M) (scalar φ D.B) y (fun j => φ (V j)) := by
  simp only [value, delta, pairTerm, mul_zero, zero_mul, sub_zero, base_H D φ y ha hr,
    base_F D φ y ha hr hl, star]

def starMatrix (M B y : R) (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j k => if j = k then diag M y (v j) else -B*y*(1-v j)

theorem det (M B y : R) (v : Fin 3 → R) : (starMatrix M B y v).det = star M B y v := by
  simp [starMatrix, Matrix.det_fin_three, star, axisFactor, diag]
  ring

def point (R : Type*) [CommRing R] (m : ℕ) (j : Fin 3) : R :=
  if j.val < m then 0 else 1

def denominator (M B y : R) (m : ℕ) : R :=
  if m = 0 then 1 else (1-(M-B)*y)^(m-1) * (1-(M+↑(m-1)*B)*y)

theorem star_point (M B y : R) (m : ℕ) (hm : m ≤ 3) :
    star M B y (point R m) = denominator M B y m := by
  have he : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases he with rfl|rfl|rfl|rfl <;>
    norm_num [star, point, denominator, diag, axisFactor] <;> ring

theorem det_point (M B y : R) (m : ℕ) (hm : m ≤ 3) :
    (starMatrix M B y (point R m)).det = denominator M B y m := by
  rw [det, star_point _ _ _ _ hm]

end Turns.Reversal.ProjectionMoments.Pole
