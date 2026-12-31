import Turns.CycleScale

/-! # Exchanging the straight labels by a simultaneous change of basis -/

namespace Turns.CycleScale

open Walk CyclicDescent

variable {R : Type*} [CommRing R]

omit [CommRing R] in
def swap (p : Fin 7 → R) : Fin 7 → R :=
  ![p 1, p 0, p 3, p 2, p 5, p 4, p 6]

private def exchange : (Mat R)ˣ :=
  ⟨!![0,1;1,0], !![0,1;1,0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem swap_gauge (p : Fin 7 → R) :
    gauge (fun _ => exchange) (model p) = model (swap p) := by
  funext u v
  change !![0,1;1,0] * model p u v * !![0,1;1,0] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [model, rule, cyclicTurns] <;>
    split_ifs <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_moment (p : Fin 7 → R) (n : ℕ) :
    moment (model (swap p)) n = moment (model p) n := by
  rw [← swap_gauge, moment_gauge]

end Turns.CycleScale
