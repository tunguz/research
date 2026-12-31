import Turns.Identity
noncomputable section
namespace Turns.Walk
open Matrix
variable {R : Type*} [CommRing R]

@[simp] theorem rev_rev (u : Ray) : rev (rev u) = u := by simp [rev]
@[simp] theorem rev_ne (u : Ray) : rev u ≠ u := by
  rcases u with ⟨i,b⟩
  cases b <;> simp [rev]

theorem backtrack (u v : Ray) :
    -step v + (-step u + 0) = 0 ↔ rev u = v := by
  revert u v
  decide +kernel

theorem walks_one (T : Blocks R) (i j : State) (p : Site) :
    walks T 1 i j p = if -step i.1 + p = 0 then T i.1 j.1 i.2 j.2 else 0 := by
  rw [walks]
  simp only [walks, ite_and, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

omit [CommRing R] in
@[simp] theorem rule_rev (A C : Mat R) (B : Blocks R) (u : Ray) :
    rule A C B u (rev u) = C := by simp [rule, Ne.symm (rev_ne u)]

theorem return_two (T : Blocks R) (u : Ray) (a : Fin 2) :
    walks T 2 (u,a) (u,a) 0 = (T u (rev u) * T (rev u) u) a a := by
  rw [walks, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [walks_one, backtrack, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (rev u)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

theorem moment_two (A C : Mat R) (B : Blocks R) :
    moment (rule A C B) 2 = 6 * (C ^ 2).trace := by
  rw [moment_walks, Fintype.sum_prod_type]
  simp only [return_two, rule_rev]
  have he (u : Ray) : rule A C B (rev u) u = C := by
    simpa only [rev_rev] using rule_rev A C B (rev u)
  simp [he, pow_two, Matrix.trace, Ray, mul_add]

variable {μ : ℂ} {T : Blocks ℂ}

theorem IsingIdentity.order (h : IsingIdentity μ T) (n : ℕ) :
    -μ * moment T (n+1) = ((n:ℂ) + 1) * (Pressure.coeff (n+1) : ℂ) := by
  simpa using (identity_iff μ T).mp h n

theorem IsingIdentity.four (h : IsingIdentity μ T) : -μ * moment T 4 = 12 := by
  have e := h.order 3
  norm_num [Pressure.coeff_four] at e
  simpa only [neg_mul] using e

theorem IsingIdentity.nonzero (h : IsingIdentity μ T) : μ ≠ 0 := by
  intro he
  have := h.four
  rw [he] at this
  norm_num at this

theorem IsingIdentity.reversal {A C : Mat ℂ} {B : Blocks ℂ}
    (h : IsingIdentity μ (rule A C B)) : (C ^ 2).trace = 0 := by
  have e := h.order 1
  simpa [Pressure.coeff_two, moment_two, h.nonzero] using e

theorem IsingIdentity.scalar_reversal {A : Mat ℂ} {B : Blocks ℂ} {c : ℂ}
    (h : IsingIdentity μ (rule A (c • 1) B)) : c = 0 := by
  have e := h.reversal
  simp [Matrix.trace, pow_two] at e
  exact e

end Turns.Walk
