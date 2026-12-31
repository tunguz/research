import Turns.ReversalRepeatDegreeTranspose

/-!
# Diagonal specialization of formal variables

The coefficient of each total degree is a finite sum. Multiplicativity
reindexes the four degrees in the Cauchy product before any evaluation.
-/

noncomputable section
namespace Turns.ReversalMixed.CandidateFactors
open PowerSeries Finset

variable (R : Type*) [CommRing R]

private def total (F : R⟦X⟧⟦X⟧) : R⟦X⟧ :=
  mk fun n => ∑ i ∈ antidiagonal n, coeff i.1 (coeff i.2 F)

private theorem total_C (f : R⟦X⟧) : total R (C f) = f := by
  ext1 n
  rw [total, coeff_mk, sum_eq_single_of_mem (n,0) (by simp)]
  · simp
  · rintro ⟨i,j⟩ hij hne
    have h : j ≠ 0 := by
      simp only [mem_antidiagonal, ne_eq, Prod.mk.injEq] at *
      omega
    simp [coeff_C, h]

private theorem total_mul (F G : R⟦X⟧⟦X⟧) :
    total R (F * G) = total R F * total R G := by
  ext1 n
  simp only [total, coeff_mk, coeff_mul, map_sum, sum_mul]
  simp only [mul_sum, sum_sigma']
  refine sum_nbij'
    (fun ⟨_,⟨⟨i,j⟩,⟨r,s⟩⟩⟩ => ⟨(r+i,s+j),⟨(r,i),(s,j)⟩⟩)
    (fun ⟨_,⟨⟨r,i⟩,⟨s,j⟩⟩⟩ => ⟨(r+s,i+j),⟨(i,j),(r,s)⟩⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    rintro ⟨⟨a,b⟩,⟨⟨i,j⟩,⟨r,s⟩⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
  · simp only [mem_sigma, mem_antidiagonal, and_true]; omega
  · simp only [mem_sigma, mem_antidiagonal, and_true]; omega
  · subst a b; rfl
  · subst a b; rfl

/-- Set the inner and outer variables equal. -/
def diag : R⟦X⟧⟦X⟧ →+* R⟦X⟧ where
  toFun := total R
  map_zero' := by simpa using total_C R 0
  map_one' := by simpa using total_C R 1
  map_add' F G := by
    ext1 n
    simp only [total,coeff_mk,map_add,sum_add_distrib]
  map_mul' := total_mul R

theorem diag_coeff (F : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (diag R F) = ∑ i ∈ antidiagonal n, coeff i.1 (coeff i.2 F) :=
  coeff_mk n (fun t => ∑ i ∈ antidiagonal t, coeff i.1 (coeff i.2 F))

theorem diag_C (f : R⟦X⟧) : diag R (C f) = f := total_C R f

theorem diag_X : diag R X = X := by
  ext1 n
  rw [diag_coeff, coeff_X]
  by_cases hn : n = 1
  · subst n
    rw [sum_eq_single_of_mem (0,1) (by simp)]
    · simp
    · rintro ⟨i,j⟩ hij hne
      have h : j ≠ 1 := by
        simp only [mem_antidiagonal, ne_eq, Prod.mk.injEq] at *
        omega
      simp [coeff_X, h]
  · rw [ite_eq_right hn]
    refine sum_eq_zero ?_
    rintro ⟨i,j⟩ hij
    simp only [mem_antidiagonal] at hij
    by_cases hj : j = 1
    · simp [coeff_X, hj, coeff_one, show i ≠ 0 by omega]
    · simp [coeff_X, hj]

/-- Switch the innermost two variables and retain the external grading. -/
def perm : R⟦X⟧⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧⟦X⟧ := PowerSeries.map (RepeatDegree.transpose R)

theorem perm_coeff (F : R⟦X⟧⟦X⟧⟦X⟧) (m n k : ℕ) :
    coeff k (coeff n (coeff m (perm R F))) = coeff n (coeff k (coeff m F)) := by
  rw [perm,coeff_map,RepeatDegree.coeff_transpose]

end Turns.ReversalMixed.CandidateFactors
