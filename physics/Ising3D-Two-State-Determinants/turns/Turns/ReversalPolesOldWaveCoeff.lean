import Turns.ReversalPolesOldWaveSplit
import Turns.ReversalPolesRead

/-! # The wave coefficient at the passive exponents -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet ProjectionMoments

theorem wave_coeff {K : Type*} [CommRing K] {m : ℕ} {u : Index} {e : Exponents}
    (hv : Valid m u) (he : passive m e) :
    (wave K u).coeff e =
      if e = pitch u then ((∏ j : Fin 3, central (u (wi j)) : ℕ) : MvPolynomial (Fin 5) K)
      else 0 := by
  apply wave_split hv
  intro j hj
  fin_cases j
  · exact he.1 (by change m ≤ 0 at hj; omega)
  · exact he.2.1 (by change m ≤ 1 at hj; omega)
  · exact he.2.2 (by change m ≤ 2 at hj; omega)

theorem wave_coeff_C {K : Type*} [CommRing K] {m : ℕ} {u : Index} {e : Exponents}
    (hv : Valid m u) (he : passive m e) :
    (wave K u).coeff e = MvPolynomial.C
      (if e = pitch u then ∏ j : Fin 3, (central (u (wi j)) : K) else 0) := by
  rw [wave_coeff hv he]
  split <;> simp

theorem pitch_passive {m : ℕ} {u : Index} (hv : Valid m u) : passive m (pitch u) := by
  have h (j : Fin 3) (hj : m ≤ j.val) : (u (vi j) : ℤ) - u (zi j) = 0 := by
    have hh := hv j
    rw [ite_eq_right (not_lt.mpr hj)] at hh
    simp [hh]
  exact ⟨fun hm => h 0 (by change m ≤ 0;omega),
    fun hm => h 1 (by change m ≤ 1;omega), fun hm => h 2 (by change m ≤ 2;omega)⟩

end Turns.Reversal.Straight.Flux
