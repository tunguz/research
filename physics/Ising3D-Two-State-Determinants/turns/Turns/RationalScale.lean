import Turns.WalkSpecialization
import Turns.Pressure

/-!
# Integral models for pressure matches

One integer clears the denominators of the multiplier and the entire block
array. Each length-`n` walk acquires exactly `n` factors of this integer.
-/

namespace Turns.Rational

open NumberField Walk
open scoped nonZeroDivisors

/-- The moment is homogeneous of degree `n` in all the block entries. -/
theorem moment_scale {R : Type*} [CommRing R] (d : R) (T : Blocks R) (n : ℕ) :
    moment (mapBlocks (d * ·) T) n = d ^ n * moment T n := by
  have h (k : ℕ) (i j : State) (x : Site) :
      walks (mapBlocks (d * ·) T) k i j x = d ^ k * walks T k i j x := by
    induction k generalizing i x with
    | zero => simp [walks]
    | succ k ih =>
      rw [walks, walks, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [ih, pow_succ]
      simp only [mapBlocks, Matrix.map_apply]
      ac_rfl
  rw [moment_walks, moment_walks, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h n i i 0

variable {K : Type*} [Field K] [NumberField K]

private theorem clear_denominators {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ (D : ℤ) (y : ι → 𝓞 K), D ≠ 0 ∧ ∀ i, (y i : K) = D * x i := by
  obtain ⟨⟨_, D, hD, rfl⟩, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  have hy (i : ι) : ∃ y : 𝓞 K, (y : K) = D * x i := by
    obtain ⟨y, hy⟩ := hs i
    change (y : K) = (D : 𝓞 K) • x i at hy
    exact ⟨y, by rwa [Algebra.smul_def, map_intCast] at hy⟩
  choose y hy using hy
  exact ⟨D, y, mem_nonZeroDivisors_iff_ne_zero.mp hD, hy⟩

/-- Clear all denominators in the infinitely many equations simultaneously.
The extra factor of `D` on the right accounts for the multiplier. -/
theorem integral_model {l : K} {T : Blocks K} (h : Matches Pressure.coeff l T) :
    ∃ (D : ℤ) (θ : 𝓞 K) (Y : Blocks (𝓞 K)), D ≠ 0 ∧ (θ : K) = D * l ∧
      ∀ n : ℕ, 0 < n → -θ * moment Y n = (D : 𝓞 K) ^ (n + 1) * (Pressure.V n : 𝓞 K) := by
  let x : Option (State × State) → K
    | none => l
    | some (i, j) => T i.1 j.1 i.2 j.2
  obtain ⟨D, y, hD, hy⟩ := clear_denominators x
  let Y : Blocks (𝓞 K) := fun u v => Matrix.of fun i j => y (some ((u, i), (v, j)))
  have hY : mapBlocks (algebraMap (𝓞 K) K) Y = mapBlocks ((D : K) * ·) T := by
    funext u v
    ext i j
    exact hy (some ((u, i), (v, j)))
  have hl : algebraMap (𝓞 K) K (y none) = D * l := hy none
  refine ⟨D, y none, Y, hD, hl, ?_⟩
  intro n hn
  have hm : -l * moment T n = (Pressure.V n : K) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [h k, ← map_intCast (algebraMap ℚ K), Pressure.V_cast, Nat.cast_succ]
  apply RingOfIntegers.coe_injective
  rw [map_mul, map_neg, hl, map_moment, hY, moment_scale, map_mul, map_pow,
    map_intCast, map_intCast, ← hm, pow_succ]
  ring

end Turns.Rational
