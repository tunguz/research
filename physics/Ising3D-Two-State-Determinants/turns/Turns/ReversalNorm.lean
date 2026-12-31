import Turns.ReversalNormPressure

/-!
# Exclusion of the seven isolated norm rows at both scales

At unit scale both signs of the rational exponent are allowed. Taking
powers in positive characteristic only after the equality has been
integrated in characteristic zero avoids dividing any residue by three.
-/
namespace Turns.ReversalNorm
open PowerSeries

/-- A unit rescaling preserves zeros and the relations obtained by
eliminating its eighteenth power using the first output coordinate.
Together these two tests refute all 63 pairs of rows. -/
private theorem separation (j : Fin 7) (r : Fin 9) :
    ¬ ((∀ k : Fin 4, 3 ∣ normRow j k ↔ 3 ∣ powered r.val (18*(k.val+1))) ∧
       (∀ k : Fin 4, normRow j k * powered r.val 18 ^ (k.val+1) ≡
         powered r.val (18*(k.val+1)) * normRow j 0 ^ (k.val+1) [MOD 3])) := by
  revert j r
  decide +kernel

variable {F : Type*} [Field F] [CharP F 3]
  {j : Fin 7} {N : PowerSeries F}

theorem IsolatedNorm.ne_one (h : IsolatedNorm j N) : N ≠ 1 := by
  have hc : ∀ i : Fin 7, ∃ k : Fin 4, ¬ 3 ∣ normRow i k := by decide +kernel
  obtain ⟨k,hk⟩ := hc j
  intro ho
  have he := (h.2 k).symm
  rw [ho, coeff_one, ite_eq_right (by omega)] at he
  exact hk ((CharP.cast_eq_zero_iff F 3 _).mp he)

theorem IsolatedNorm.no_power (h : IsolatedNorm j N) {s : F} (hs : s ≠ 0)
    (r : Fin 9) : ¬ Same N ((Euler.scaledUnit s) ^ (3 * r.val)) := by
  intro hp
  have he (k : Fin 4) : (normRow j k : F) =
      s ^ (18*(k.val+1)) * (powered r.val (18*(k.val+1)) : F) :=
    (h.2 k).symm.trans ((hp.coeffs _ (by omega)).trans (pressure_power _ _ _ (by omega)))
  apply separation j r
  constructor
  · intro k
    rw [← CharP.cast_eq_zero_iff F, ← CharP.cast_eq_zero_iff F, he k]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hs))
  intro k
  apply (CharP.natCast_eq_natCast F 3).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, he k, he 0]
  simp only [Fin.val_zero, zero_add, mul_one, pow_mul, mul_pow]
  ring

/-- Unit-scale obstruction for any rational exponent. -/
theorem IsolatedNorm.unit (h : IsolatedNorm j N) (hN : constantCoeff N = 1)
    {s : F} (hs : s ≠ 0) {a b : ℕ} (hb : b ≠ 0)
    (he : (Euler.scaledUnit s) ^ a = N ^ b ∨ (Euler.scaledUnit s) ^ a * N ^ b = 1) :
    False := by
  have ho : (7 : ℕ∞) ≤ (N - 1).order := by
    apply nat_le_order _ 7
    intro n hn
    rw [map_sub, sub_eq_zero, coeff_one]
    by_cases hz : n = 0
    · rw [hz, coeff_zero_eq_constantCoeff, hN, ite_eq_left rfl]
    rw [h.1 n (by omega) (by omega), ite_eq_right hz]
  have hl : (Euler.scaledUnit s - 1).order = 6 :=
    Euler.order_rescale_sub_one (d := 6) hs (Euler.pressureUnit_order F)
  obtain ⟨r,hr⟩ := reduction (Euler.scaledUnit_one s) hl ho hb he
  exact h.no_power hs r hr

/-- The scale alternatives include the original scale and every nontrivial
valuation scale, with no bound on ramification. -/
theorem exclude {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {s : R} {V A : PowerSeries R} (hm : Euler.PressureRows s V) (ρ : R →+* F)
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    (hs : (∃ e : ℕ, (3 : R) ∣ s ^ e) ∨ ρ s ≠ 0)
    (hn : IsolatedNorm j (PowerSeries.map ρ A)) : False := by
  rcases hs with ⟨e,he⟩ | hs
  · exact hn.ne_one (hm.pole_reduction ρ hA hv he)
  obtain ⟨a,b,_,hb,h⟩ := hm
  have h₁ := Euler.powers_of_logDerivative (Euler.scaledUnit_derivative s) hv
    (Euler.scaledUnit_one s) hA h
  apply hn.unit _ hs (a := a) hb
  · rcases h₁ with h₁ | h₁
    · left
      simpa only [map_pow, Euler.map_scaledUnit] using! congrArg (PowerSeries.map ρ) h₁
    · right
      simpa only [map_mul, map_pow, Euler.map_scaledUnit, map_one] using!
        congrArg (PowerSeries.map ρ) h₁
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hA, map_one]

end Turns.ReversalNorm
