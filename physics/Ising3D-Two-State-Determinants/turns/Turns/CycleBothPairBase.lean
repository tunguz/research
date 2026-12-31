import Turns.DecayRuns
import Turns.WalkTrace

/-! # Attach the signed displacement to a straight run

The formal variable counts individual steps. Extracting the constant
Laurent coefficient at length 2n gives a series in the squared variable.
-/

noncomputable section

namespace Turns.CycleBoth
open PowerSeries
open Walk (Laurent Site Ray step)

variable {R : Type*} [CommRing R]

def phase (s : Ray) (g : R⟦X⟧) : (Laurent R)⟦X⟧ :=
  mk fun n => AddMonoidAlgebra.single (n • step s) (coeff n g)

def ct (g : (Laurent R)⟦X⟧) : R⟦X⟧ :=
  mk fun n => (coeff (2 * n) g).coeff 0

theorem coeff_phase (s : Ray) (g : R⟦X⟧) (n : ℕ) :
    coeff n (phase s g) = AddMonoidAlgebra.single (n • step s) (coeff n g) :=
  coeff_mk _ _

theorem coeff_ct (g : (Laurent R)⟦X⟧) (n : ℕ) :
    coeff n (ct g) = (coeff (2 * n) g).coeff 0 :=
  coeff_mk _ _

theorem phase_one (s : Ray) : phase s (1 : R⟦X⟧) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_phase, coeff_one, coeff_one]
  split_ifs with h
  · subst n
    simp [AddMonoidAlgebra.one_def]
  · simp

theorem phase_mul (s : Ray) (f g : R⟦X⟧) :
    phase s (f*g) = phase s f * phase s g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_phase, coeff_mul, coeff_mul]
  ext v
  rw [Walk.coeff_at_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hv : n • step s = v
  · rw [ite_eq_left hv]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_phase, coeff_phase, AddMonoidAlgebra.single_mul_single, ← add_smul,
      Finset.mem_antidiagonal.mp hi, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left hv]
  · rw [ite_eq_right hv]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_phase, coeff_phase, AddMonoidAlgebra.single_mul_single, ← add_smul,
      Finset.mem_antidiagonal.mp hi, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hv]

def phaseRingHom (s : Ray) : R⟦X⟧ →+* (Laurent R)⟦X⟧ where
  toFun := phase s
  map_one' := phase_one s
  map_mul' := phase_mul s
  map_zero' := by
    apply PowerSeries.ext
    simp [coeff_phase]
  map_add' f g := by
    apply PowerSeries.ext
    simp [coeff_phase, AddMonoidAlgebra.single_add]

@[simp] theorem phaseRingHom_apply (s : Ray) (f : R⟦X⟧) :
    phaseRingHom s f = phase s f := rfl

theorem phase_X (s : Ray) :
    phase s (X : R⟦X⟧) = X * C (AddMonoidAlgebra.single (step s) 1) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_phase, coeff_mul_C, coeff_X, coeff_X]
  split <;> simp_all

theorem phase_C (s : Ray) (a : R) :
    phase s (C a) = C (AddMonoidAlgebra.single 0 a) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_phase, coeff_C, coeff_C]
  split <;> simp_all

end Turns.CycleBoth
