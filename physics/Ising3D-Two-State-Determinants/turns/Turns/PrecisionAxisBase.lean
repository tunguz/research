import Turns.CycleBothGenerate
import Turns.CycleTraceAxisSeries

/-!
# Coefficient and projection identities for the ray phases

The variable of `phase` counts bonds. Constant terms are extracted at
even degrees, so the projected series uses the squared variable.
-/

noncomputable section

namespace Turns.CycleBoth

open PowerSeries
open Walk (Ray Laurent step)
open Leading (axisDiagonal)

variable {R : Type*} [CommRing R]

theorem phase_rescale (s : Ray) (g : R⟦X⟧) :
    phase s g = rescale (AddMonoidAlgebra.single (step s) 1)
      (PowerSeries.map (algebraMap R (Laurent R)) g) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_phase, coeff_rescale, coeff_map, AddMonoidAlgebra.single_pow]
  change _ = _ * AddMonoidAlgebra.single 0 (coeff n g)
  rw [AddMonoidAlgebra.single_mul_single, one_pow, add_zero, one_mul]

theorem ct_neg (f : (Laurent R)⟦X⟧) : ct (-f) = -ct f := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_ct, map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

theorem ct_sub (f g : (Laurent R)⟦X⟧) : ct (f - g) = ct f - ct g := by
  rw [sub_eq_add_neg, ct_add, ct_neg, sub_eq_add_neg]

theorem ct_one : ct (1 : (Laurent R)⟦X⟧) = 1 := by
  refine PowerSeries.ext fun n => ?_
  by_cases hn : n = 0 <;> simp [coeff_ct, coeff_one, AddMonoidAlgebra.one_def, hn]

theorem ct_sum {ι : Type*} (s : Finset ι) (g : ι → (Laurent R)⟦X⟧) :
    ct (∑ i ∈ s, g i) = ∑ i ∈ s, ct (g i) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_ct, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']

/-- Independent choices of a series on each of the three positive rays
and each of the three negative rays. -/
theorem ct_phases (v w : Fin 3 → R⟦X⟧) :
    ct (∏ i, phase (i,true) (v i) * phase (i,false) (w i)) =
      ∏ i, axisDiagonal R (v i) (w i) := by
  have h := phase_axes (fun p : Ray => if p.2 then v p.1 else w p.1)
  rw [Fintype.prod_prod_type] at h
  simpa only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, axisDiagonal] using h

private theorem diagonal_one : axisDiagonal R 1 1 = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [axisDiagonal, coeff_mk, coeff_one]
  split <;> simp

theorem ct_pair (j : Fin 3) (v w : R⟦X⟧) :
    ct (phase (j,true) v * phase (j,false) w) = axisDiagonal R v w := by
  have h := ct_phases (fun i => if i = j then v else 1)
    (fun i => if i = j then w else 1)
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => by simp [hi, phase_one]), Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => by simp [hi, diagonal_one])] at h
  simpa using h

end Turns.CycleBoth
