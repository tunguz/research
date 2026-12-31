import Turns.PrecisionAxisBase
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The one-axis identity in the original bond variable

The rescalings substitute t z and t / z. The coefficient statement includes
all odd bond degrees alongside the diagonal formula in the squared variable.
-/

noncomputable section
namespace Turns.CycleBoth

open PowerSeries Leading
open Walk (Laurent step)

variable {R : Type*} [CommRing R]

theorem pair_odd (j : Fin 3) (v w : R⟦X⟧) {n : ℕ} (hn : ¬ 2 ∣ n) :
    (coeff n (phase (j,true) v * phase (j,false) w)).coeff 0 = 0 := by
  rw [coeff_mul, Walk.coeff_at_sum]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  change (coeff a (phase (j,true) v) * coeff b (phase (j,false) w)).coeff 0 = _
  rw [coeff_phase, coeff_phase, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine ite_eq_right fun h => ?_
  have h' := congrFun h j
  simp [step] at h'
  rw [Finset.mem_antidiagonal] at hab
  dsimp at hab
  omega

theorem ct_pair_original (j : Fin 3) (v w : R⟦X⟧) :
    mk (fun n => (coeff n (phase (j,true) v * phase (j,false) w)).coeff 0) =
      expand 2 two_ne_zero (axisDiagonal R v w) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mk]
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [coeff_expand_mul, ← coeff_ct, ct_pair]
  · rw [coeff_expand_of_not_dvd _ _ _ hn, pair_odd j v w hn]

theorem ct_pair_rescale (j : Fin 3) (v w : R⟦X⟧) :
    mk (fun n => (coeff n (
      rescale (AddMonoidAlgebra.single (step (j,true)) 1) (PowerSeries.map (algebraMap R (Laurent R)) v) *
      rescale (AddMonoidAlgebra.single (step (j,false)) 1) (PowerSeries.map (algebraMap R (Laurent R)) w)
    )).coeff 0) = expand 2 two_ne_zero (axisDiagonal R v w) := by
  simp only [← phase_rescale]
  exact ct_pair_original j v w

end Turns.CycleBoth
