import Turns.ReversalMixedElim
import Turns.ReversalMixedWalk
import Turns.PressureTransfer

/-!
# Eliminating the second scale on the mixed branches

The fifth powers of the third and fourth equations can be compared
directly with the seventh equation. This eliminates the second scale
even if the ratio to the normalization has a pole. We need no
discreteness or ramification bound.
-/

namespace Turns.ReversalMixed

def used (n : ℕ) : Prop := n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7

instance (n : ℕ) : Decidable (used n) := by unfold used; infer_instance

variable {R k F : Type*} [CommRing R] [Field k] [CharP k 3] [Field F]

private lemma two_ne : (2 : k) ≠ 0 := by
  simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)

private theorem constants :
    (Pressure.z 6 : k) = 2 ∧ (Pressure.z 8 : k) = 2 ∧ (Pressure.z 10 : k) = 0 ∧
    (Pressure.z 14 : k) = 2 := by
  have h6 : Pressure.z 6 = 11 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_six]; norm_num
  have h8 : Pressure.z 8 = 125 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_eight]; norm_num
  have h10 : Pressure.z 10 = 1650 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_ten]; norm_num
  have h14 : Pressure.z 14 = 372365 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_fourteen]; norm_num
  have hc : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  rw [h6, h8, h10, h14]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 3*hc
  · linear_combination 41*hc
  · linear_combination 550*hc
  · linear_combination 124121*hc

/-- Five integral rows with a common geometric scale in a larger
field force the scaled coordinates to reduce to zero. -/
theorem rows_reduce (φ : R →+* k) (ι : R →+* F) (hi : Function.Injective ι)
    (W : ℕ → R) (t : F) (K r l : k)
    (hw : ∀ n, used n → φ (W n) = 2*A n K r l)
    (he : ∀ n, used n → ι (W n) =
      ι (W 2) * (Pressure.z (2*n) : F) * t^(n-2)) :
    K = 0 ∧ r = 0 ∧ l = 0 := by
  obtain ⟨hz3,hz4,hz5,hz7⟩ := constants (k := k)
  have h3 := he 3 (by decide)
  by_cases h : φ (W 2) = 0
  · have third : (W 3)^5 * (Pressure.z 14 : R) =
        (W 2)^4 * (Pressure.z 6 : R)^5 * W 7 := by
      apply hi
      simp only [map_mul, map_pow, map_intCast, h3, he 7 (by decide)]
      norm_num
      ring
    have fourth : (W 4)^5 * (Pressure.z 14 : R)^2 =
        (W 2)^3 * (Pressure.z 8 : R)^5 * W 7^2 := by
      apply hi
      simp only [map_mul, map_pow, map_intCast, he 4 (by decide), he 7 (by decide)]
      norm_num
      ring
    have hthird := congrArg φ third
    have hfourth := congrArg φ fourth
    simp [h,hz7,hw 3 (by decide),hw 4 (by decide),two_ne] at hthird hfourth
    rw [hw 2 (by decide)] at h
    exact zero_of_first_three _ _ _ ((mul_eq_zero.mp h).resolve_left two_ne) hthird hfourth
  have hn : φ (W 2) * (Pressure.z 6 : k) ≠ 0 :=
    mul_ne_zero h (hz3.symm ▸ two_ne)
  let δ := φ (W 3) / (φ (W 2) * (Pressure.z 6 : k))
  have hs (n : ℕ) (hu : used n) :
      A n K r l = (Pressure.z (2*n) : k) * A 2 K r l * δ^(n-2) := by
    have e : W n * (W 2 * (Pressure.z 6 : R))^(n-2) =
        W 2 * (Pressure.z (2*n) : R) * W 3^(n-2) := by
      apply hi
      rw [map_mul, map_pow, map_mul, map_intCast, map_mul, map_mul, map_intCast,
        map_pow, he n hu, h3]
      change ι (W 2) * (Pressure.z (2*n) : F) * t^(n-2) *
        (ι (W 2) * (Pressure.z 6 : F))^(n-2) =
        ι (W 2) * (Pressure.z (2*n) : F) * (ι (W 2) * (Pressure.z 6 : F) * t^1)^(n-2)
      rw [pow_one, mul_pow (ι (W 2) * _) t]
      ring
    have e' := congrArg φ e
    simp only [map_mul, map_pow, map_intCast] at e'
    apply mul_left_cancel₀ (two_ne (k := k))
    rw [← hw n hu, show 2 * (_ * A 2 K r l * δ^(n-2)) =
        (2*A 2 K r l) * (Pressure.z (2*n) : k) * δ^(n-2) by ring, ← hw 2 (by decide)]
    dsimp [δ]
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hn)]
    exact e'
  apply scaled_rows K r l δ
  · simpa only [show 2*3=6 by rfl, hz3, show 3-2=1 by rfl, pow_one] using hs 3 (by decide)
  · simpa only [show 2*4=8 by rfl, hz4] using hs 4 (by decide)
  · simpa only [show 2*5=10 by rfl, hz5, zero_mul] using hs 5 (by decide)
  · simpa only [show 2*7=14 by rfl, hz7] using hs 7 (by decide)

end Turns.ReversalMixed
