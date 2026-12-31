import Turns.CycleTransformDefs
import Turns.WalkSpecialization

/-! Reduction of the cyclic expansion to finite precision commutes with
coefficient maps, including maps to rings with nilpotents. -/
noncomputable section
namespace Turns.CycleSeries
open CyclicAlgebra PowerSeries

variable {R T : Type*} [CommRing R] [CommRing T]

theorem lift_eq (a : R) : lift R a = C (AddMonoidAlgebra.single 0 a) := by
  rfl

section Map
variable (f : R →+* T)
local notation "π" => PowerSeries.map (AddMonoidAlgebra.mapRingHom Walk.Site f)

theorem map_rule (δ a b u v c d : R) :
    Walk.mapBlocks f (rule δ a b u v c d) = rule (f δ) (f a) (f b) (f u) (f v) (f c) (f d) := by
  funext i j
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [rule, Walk.mapBlocks, Walk.rule, Walk.cyclicTurns, Matrix.map_apply] <;>
    split_ifs <;> simp

theorem map_lift (a : R) : π (lift R a) = lift T (f a) := by
  simp [lift_eq, AddMonoidAlgebra.mapRingHom_single]

theorem map_phase (r : Walk.Ray) : π (phase R r) = phase T r := by
  simp [phase, AddMonoidAlgebra.mapRingHom_single]

theorem map_rayRun (a : R) (r : Walk.Ray) : π (rayRun a r) = rayRun (f a) r := by
  rw [rayRun, rayRun, map_mul, map_phase]
  congr 1
  apply left_inv_eq_right_inv _ (mul_invOfUnit _ 1 (by simp [phase]))
  have h := congrArg π (invOfUnit_mul (1 - phase R r * lift R a) 1 (by simp [phase]))
  rw [map_mul, map_sub, map_one, map_mul, map_phase, map_lift] at h
  exact h

theorem map_g (δ h : R) (j : Label) : π (g δ h j) = g (f δ) (f h) j := by
  cases j <;> simp [g, runs, map_rayRun, map_lift]

theorem map_diff_g (δ h : R) (j : Label) :
    π (d⁄dX (g δ h j)) = d⁄dX (g (f δ) (f h) j) := by
  rw [← map_g]
  apply PowerSeries.ext
  intro n
  simp [coeff_derivative]

private theorem map_diag (v : Label → S R) :
    (π).mapMatrix (Matrix.diagonal v) = Matrix.diagonal (fun i => π (v i)) := by
  ext i j : 1
  by_cases hh : i = j <;> simp [hh]

theorem map_pointed (δ h : R) (A : Full R) (n : ℕ) :
    π (pointed δ h A n) = pointed (f δ) (f h) (f.mapMatrix A) n := by
  have hB : (π).mapMatrix ((lift R).mapMatrix A) = (lift T).mapMatrix (f.mapMatrix A) := by
    ext i j : 1
    exact map_lift f (A i j)
  have ht (B : Full (S R)) : π B.trace = ((π).mapMatrix B).trace := by
    simp [Matrix.trace]
  simp only [pointed, ht, map_mul, map_pow, map_diag, map_diff_g, map_g, hB]

end Map

theorem nilpotent (δ h : R) (A : Full R) (N : ℕ) (J : Ideal R) (hJ : J^N = ⊥)
    (hA : ∀ i j, A i j ∈ J) :
    (Matrix.diagonal (g δ h) * (lift R).mapMatrix A)^N = 0 := by
  let I := Ideal.map (lift R) J
  let B := Matrix.diagonal (g δ h) * (lift R).mapMatrix A
  have hI : I^N = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  have hn (k : ℕ) (i j : Label) : (B^k) i j ∈ I^k := by
    induction k generalizing i j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      apply Ideal.sum_mem
      intro l _
      apply Ideal.mul_mem_mul (ih i l)
      unfold B
      rw [Matrix.diagonal_mul]
      exact I.mul_mem_left _ (Ideal.mem_map_of_mem _ (hA l j))
  ext i j : 1
  have hx := hn N i j
  rw [hI] at hx
  exact hx

end Turns.CycleSeries
