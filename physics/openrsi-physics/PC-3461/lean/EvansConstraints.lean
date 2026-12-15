import EvansJunction

/-!
# Kerr–AdS₅ radial constraints

Explicit data at y = 1. The first four rows use the linearized Codazzi
equations and row five is 2 N² times the Gauss constraint variation.
See research/exterior/kerr_evans/check_lean_junction.py for an independent
symbolic transcription test outside Lean.
-/

open Matrix
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace PC3461.Evans.Junction

/-- Constraint coefficients on Q. -/
def constraintValues (w : ℝ) : Matrix Five Ten ℝ :=
  !![6859*w/76880, 1076141*w/9826752, 15/31, 0, 24354585*w/337999324,
      2211125/5451602, 0, -73*w/744, 0, 0;
     596011*w/1922000, 56639*w/148800, 798/155, 0, 86184*w/255905,
      4655/3302, 0, 1596*w/775, 0, 0;
     3703537/4305280, 57456/51181, -31369*w/12400, -798/155, -418950/2725801,
      -689472*w/255905, -4655/3302, 0, 0, 0;
     596011*w/7688000, 56639*w/595200, 798/155, -94107*w/49600, 21546*w/255905,
      4655/3302, -517104*w/255905, 399*w/775, 0, 0;
     443760523/929940480, 16651866/84499831, -94107*w/67270, 0,
      44837861515/1116073767848 - 1026*w^2/33635, 0, -15/31,
      -94107*w^2/168175 - 4531/4464, -60/31, 0]

/-- Ordered input (Q, dQ/du). -/
def fullConstraints (w : ℝ) : Matrix Five (Fin 20) ℝ :=
  Matrix.of fun i ↦ Fin.append (constraintValues w i) (constraints w i)

theorem fullConstraints_split (w : ℝ) (v : Fin 20 → ℝ) :
    (fullConstraints w).mulVec v =
    (constraintValues w).mulVec (fun i : Fin 10 ↦ v (Fin.castAdd 10 i)) +
    (constraints w).mulVec (fun i : Fin 10 ↦ v (Fin.natAdd 10 i)) := by
  funext i
  simp only [mulVec, dotProduct, Pi.add_apply]
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [fullConstraints, of_apply, Fin.append, Fin.addCases_left, Fin.addCases_right]

theorem constraints_of_Q_zero (w : ℝ) {v : Fin 20 → ℝ}
    (h : (fullConstraints w).mulVec v = 0)
    (hq : ∀ i : Fin 10, v (Fin.castAdd 10 i) = 0) :
    (constraints w).mulVec (fun i : Fin 10 ↦ v (Fin.natAdd 10 i)) = 0 := by
  have eq : (fun i : Fin 10 ↦ v (Fin.castAdd 10 i)) = 0 := funext hq
  rw [fullConstraints_split, eq, mulVec_zero, zero_add] at h
  exact h

/-- All five gauge columns solve all five constraints for every real frequency. -/
theorem fullConstraints_gauge (w : ℝ) : fullConstraints w * gauge w = 0 := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [fullConstraints, of_apply, Fin.append, Fin.addCases_left, Fin.addCases_right]
  fin_cases i <;> fin_cases j <;>
    simp [gauge, constraintValues, constraints, Fin.sum_univ_succ, Fin.castAdd, Fin.natAdd] <;> ring

#print axioms fullConstraints_split
#print axioms constraints_of_Q_zero
#print axioms fullConstraints_gauge
end PC3461.Evans.Junction
end
