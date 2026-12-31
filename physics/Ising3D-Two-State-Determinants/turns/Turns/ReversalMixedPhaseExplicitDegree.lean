import Turns.ReversalProjectionRows
import Turns.ReversalMixedPhaseExplicitTensorDefs

/-!
# Separating the active parameter from the total grading

A second representation marks the simultaneous powers of p, E and q alone.
It is mapped back to the grading of the original logarithm by the substitution
η ↦ η t. Every extracted coefficient remains a finite sum, and the original
phase support bound then applies at η-order one.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.Projection.Jet Turns.RepeatDegree Pole.Explicit
variable {R : Type*} [CommRing R]

def scalar (R : Type*) [CommRing R] : R⟦X⟧ →+* A R⟦X⟧ :=
  C.comp (PowerSeries.map C)

def convertPhases (R : Type*) [CommRing R] : Phases (A R) →+* First (A R⟦X⟧) :=
  (Pole.lift _).comp (pm (PowerSeries.map (scalar R)))

def eta (R : Type*) [CommRing R] : Phases (A R⟦X⟧) := const (C (C X))

open Finset

def foldDegree (R : Type*) [CommRing R] : R⟦X⟧⟦X⟧ →+* R⟦X⟧ where
  toFun f := mk fun n => ∑ i ∈ antidiagonal n, coeff i.2 (coeff i.1 f)
  map_zero' := by ext n; simp
  map_one' := by
    ext1 n
    rw [coeff_mk,sum_eq_single (0,n)]
    · simp
    · rintro ⟨i,j⟩ h hne
      have hi : i ≠ 0 := by
        rw [HasAntidiagonal.mem_antidiagonal] at h
        rintro rfl
        exact hne (by simpa using h)
      simp [coeff_one,hi]
    · simp
  map_add' f g := by ext1 n; simp [sum_add_distrib]
  map_mul' f g := by
    ext1 n
    rw [coeff_mk, coeff_mul]
    simp only [coeff_mul,map_sum,coeff_mk,sum_mul]
    simp only [mul_sum]
    simp only [sum_sigma']
    apply sum_bij' (fun x _ => ⟨(x.2.1.1+x.2.2.1,x.2.1.2+x.2.2.2),⟨(x.2.1.1,x.2.2.1),(x.2.1.2,x.2.2.2)⟩⟩)
      (fun x _ => ⟨(x.2.1.1+x.2.2.1,x.2.1.2+x.2.2.2),⟨(x.2.1.1,x.2.2.1),(x.2.1.2,x.2.2.2)⟩⟩)
    all_goals
      rintro ⟨⟨i,j⟩,⟨⟨a,b⟩,⟨c,d⟩⟩⟩ h
      simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
      simp [mem_sigma,HasAntidiagonal.mem_antidiagonal,h.2.1,h.2.2]
    all_goals omega

theorem fold_coeff (f : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (foldDegree R f) = ∑ i ∈ antidiagonal n, coeff i.2 (coeff i.1 f) := by
  rw [show foldDegree R f = mk (fun n => ∑ i ∈ antidiagonal n, coeff i.2 (coeff i.1 f)) from rfl,
    coeff_mk]

theorem fold_C (f : R⟦X⟧) : foldDegree R (C f) = f := by
  ext1 n
  rw [fold_coeff,sum_eq_single (0,n)]
  · simp
  · rintro ⟨i,j⟩ h hne
    have hi : i ≠ 0 := by
      rw [HasAntidiagonal.mem_antidiagonal] at h
      rintro rfl
      exact hne (by simpa using h)
    simp [coeff_C,hi]
  · simp

theorem fold_X : foldDegree R X = X := by
  ext1 n
  rw [fold_coeff,sum_eq_single (n,0)]
  · simp only [coeff_X]
    split <;> simp
  · rintro ⟨i,j⟩ h hne
    have hj : j ≠ 0 := by
      rw [HasAntidiagonal.mem_antidiagonal] at h
      rintro rfl
      exact hne (by simpa using h)
    simp only [coeff_X]
    split <;> simp [coeff_one,hj]
  · simp

def gradeHom (R : Type*) [CommRing R] : First (A R) →+* First (A R⟦X⟧) :=
  ((foldDegree _).comp (rescale (C (eta R)))).comp (PowerSeries.map (convertPhases R))

theorem rescale_const (a b : R) : (rescale a) (C b) = C b := by
  ext1 n
  rw [coeff_rescale,coeff_C]
  split <;> simp_all

theorem gradeHom_C (p : Phases (A R)) :
    gradeHom R (C p) = convertPhases R p := by
  rw [gradeHom,RingHom.comp_apply,RingHom.comp_apply,map_C,rescale_const,fold_C]

theorem gradeHom_X : gradeHom R X = C (eta R) * X := by
  simp [gradeHom, rescale_X, fold_C,fold_X]

theorem gradeHom_two (F : First (A R)) :
    coeff 2 (gradeHom R F) = coeff 2 (convertPhases R (coeff 0 F)) +
      eta R * coeff 1 (convertPhases R (coeff 1 F)) +
      eta R^2 * coeff 0 (convertPhases R (coeff 2 F)) := by
  simp only [gradeHom,RingHom.comp_apply,fold_coeff,coeff_rescale,coeff_map]
  rw [show HasAntidiagonal.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide]
  simp only [sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ))),sum_singleton,
    ← map_pow C, coeff_C_mul,pow_zero,pow_one,one_mul,add_assoc]

end Turns.ReversalMixed.Phase.Explicit
