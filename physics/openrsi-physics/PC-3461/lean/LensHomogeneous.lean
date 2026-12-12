import Comparison

/- Deck actions on the homogeneous cover in complex coordinates
(z₁, conjugate z₂). We allow every unitary change of coordinates. -/
open Matrix
set_option autoImplicit false
noncomputable section
namespace PC3461.LensHomogeneous

variable {ℓ : ℕ} [NeZero ℓ]
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def deck (q : (ZMod ℓ)ˣ) (t : ZMod ℓ) : Mat :=
  !![ZMod.stdAddChar t, 0; 0, ZMod.stdAddChar (-(t * (q : ZMod ℓ)))]

private theorem pair {a b : ℂ} {x y : ZMod ℓ} (ha : a*b ≠ 0)
    (h : a * ZMod.stdAddChar x = ZMod.stdAddChar y * a) : x = y := by
  exact ZMod.injective_stdAddChar
    (mul_left_cancel₀ (left_ne_zero_of_mul ha) (h.trans (mul_comm _ _)))

/-- A nonsingular complex intertwiner already forces the two possibilities.
Neither distinct eigenvalues nor a chosen ordering is assumed. -/
theorem necessary {q r j : (ZMod ℓ)ˣ} {M : Mat} (hn : M.det ≠ 0)
    (h : M * deck q 1 = deck r j * M) : r = q ∨ r = q⁻¹ := by
  have e (i k : Fin 2) := congrFun (congrFun h i) k
  rw [Matrix.det_fin_two] at hn
  by_cases hp : M 0 0 * M 1 1 = 0
  · right
    have hx : M 0 1 * M 1 0 ≠ 0 := by
      intro hz
      exact hn (by rw [hp, hz, sub_self])
    have h1 : -(1 * (q : ZMod ℓ)) = j := by
      apply pair hx
      simpa [deck, Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
    have h2 : (1 : ZMod ℓ) = -(j * (r : ZMod ℓ)) := by
      apply pair (show M 1 0 * M 0 1 ≠ 0 by rwa [mul_comm])
      simpa [deck, Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
    rw [← h1, one_mul, neg_mul, neg_neg] at h2
    apply Units.ext
    apply (q.mul_right_inj).mp
    rw [q.mul_inv]
    exact h2.symm
  · left
    have h1 : (1 : ZMod ℓ) = j := by
      apply pair hp
      simpa [deck, Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
    have h2 : -(1 * (q : ZMod ℓ)) = -((j : ZMod ℓ) * (r : ZMod ℓ)) := by
      apply pair (show M 1 1 * M 0 0 ≠ 0 by rwa [mul_comm])
      simpa [deck, Matrix.mul_apply, Fin.sum_univ_two] using e 1 1
    exact Units.ext (by simpa [← h1] using h2.symm)

/-- The full unitary orbit of the cyclic deck action, allowing any
automorphism t ↦ t*j of the acting group. -/
theorem conjugate_iff (q r : (ZMod ℓ)ˣ) :
    (∃ (M : Mat) (j : (ZMod ℓ)ˣ), Mᴴ * M = 1 ∧ M * Mᴴ = 1 ∧
      ∀ t : ZMod ℓ, M * deck q t = deck r (t * (j : ZMod ℓ)) * M) ↔
      r = q ∨ r = q⁻¹ := by
  constructor
  · rintro ⟨M,j,hu,_,h⟩
    have nd : M.det ≠ 0 := by
      intro hz
      have he := congrArg Matrix.det hu
      rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at he
      exact zero_ne_one he
    exact necessary (j := j) nd (by simpa using h 1)
  · rintro (rfl|rfl)
    · exact ⟨1,1, by simp, by simp, fun t => by simp⟩
    let S : Mat := !![0,1;1,0]
    have hu : Sᴴ = S := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    have hs : S*S = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨S,-q,by rw [hu,hs],by rw [hu,hs],?_⟩
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, deck, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

#print axioms necessary
#print axioms conjugate_iff
end PC3461.LensHomogeneous
end
