import Turns.CycleScaleRing
import Turns.Frontier
import Turns.RationalScale

/-!
# From a number-field cyclic solution to scaled moments at three

The simultaneous embeddings and the normalization use a single scale in
all degrees. The equal nonzero off-diagonal entries in the symmetric cyclic
model let us work directly with the seven entries, with no square-root
extension for the turn product. Either sign of the square root of -1 is
allowed, so that no exchange of the original labels is required.
-/

noncomputable section
namespace Turns.CycleScale
open Walk CyclicDescent

/-- Integral coordinates, using the reciprocal of a largest entry at a pole. -/
theorem normalize_aux {α L R Γ : Type*} [Fintype α] [Nonempty α] [Field L] [CommRing R]
    [Algebra R L] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}
    (hv : v.Integers R) (x : α → L) :
    ∃ (s : R) (p : α → R), s ≠ 0 ∧
      (s = 1 ∨ (¬ IsUnit s ∧ ∃ j, IsUnit (p j))) ∧
      ∀ j, algebraMap R L (p j) = algebraMap R L s * x j := by
  let f := algebraMap R L
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => v (x j)) Finset.univ_nonempty
  by_cases h : v (x i) ≤ 1
  · choose p hp using fun j => hv.exists_of_le_one ((hmax j (Finset.mem_univ j)).trans h)
    refine ⟨1, p, ?_, Or.inl rfl, fun j => ?_⟩
    · have := hv.nontrivial_iff.mpr inferInstance
      exact one_ne_zero
    · rw [map_one, one_mul, hp]
  have hi' : 1 < v (x i) := lt_of_not_ge h
  have hx : x i ≠ 0 := v.ne_zero_iff.mp (zero_lt_one.trans hi').ne'
  have hinv : v ((x i)⁻¹) < 1 := by
    rw [Valuation.map_inv]
    exact inv_lt_one_of_one_lt₀ hi'
  obtain ⟨s, hs⟩ := hv.exists_of_le_one hinv.le
  have hs' : s ≠ 0 := by
    intro hs0
    rw [hs0, map_zero] at hs
    exact inv_ne_zero hx hs.symm
  have hnu : ¬ IsUnit s := by
    intro hu
    have hone := hv.one_of_isUnit hu
    rw [hs] at hone
    exact hinv.ne hone
  have ht (j : α) : v (f s * x j) ≤ 1 := by
    rw [show f s = (x i)⁻¹ from hs, mul_comm, ← div_eq_mul_inv, Valuation.map_div]
    exact (div_le_one₀ (zero_lt_one.trans hi')).mpr (hmax j (Finset.mem_univ _))
  choose p hp using fun j => hv.exists_of_le_one (ht j)
  have he : p i = 1 := by
    apply hv.hom_inj
    rw [hp, map_one, show f s = (x i)⁻¹ from hs, inv_mul_cancel₀ hx]
  have hunit : IsUnit (p i) := by rw [he]; exact isUnit_one
  exact ⟨s, p, hs', Or.inr ⟨hnu, i, hunit⟩, hp⟩

theorem normalize {α : Type*} [Fintype α] [Nonempty α] (x : α → F) :
    ∃ (s : O) (p : α → O), s ≠ 0 ∧
      (s = 1 ∨ (¬ IsUnit s ∧ ∃ j, IsUnit (p j))) ∧
      ∀ j, ι (p j) = ι s * x j :=
  normalize_aux (PadicComplexInt.integers 3) x

theorem imag_unit : ∃ i : O, i ^ 2 = -1 := by
  obtain ⟨i, hi'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) zero_lt_two
  have hv : Valued.v i ≤ 1 := by
    by_contra! hn
    have ht := one_lt_pow₀ hn (by decide : 2 ≠ 0)
    rw [← Valuation.map_pow, hi', Valuation.map_neg, Valuation.map_one] at ht
    exact (lt_irrefl _ ht)
  refine ⟨⟨i, hv⟩, hi ?_⟩
  rw [map_pow, map_neg, map_one]
  exact hi'

theorem orient {a b : O} (h : a ^ 2 + b ^ 2 = 0) :
    ∃ i : O, i ^ 2 = -1 ∧ b = i * a := by
  obtain ⟨i, hi⟩ := imag_unit
  have he : b ^ 2 = (i * a) ^ 2 := by
    rw [mul_pow, hi]
    linear_combination h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with he | he
  · exact ⟨i, hi, he⟩
  · exact ⟨-i, by rwa [neg_sq], by rw [neg_mul, he]⟩

theorem model_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin 7 → R) :
    mapBlocks φ (model p) = model (φ ∘ p) := by
  funext u v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [model, mapBlocks, rule, cyclicTurns, Matrix.map_apply] <;>
    split_ifs <;> simp

theorem model_scale {R : Type*} [CommRing R] (d : R) (p : Fin 7 → R) :
    mapBlocks (d * ·) (model p) = model (fun j => d * p j) := by
  funext u v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [model, mapBlocks, rule, cyclicTurns, Matrix.map_apply] <;>
    split_ifs <;> simp

theorem scale_match {q : ℚ} (hq : q ≠ 0) {x : Fin 7 → F}
    (hm : Matches Pressure.coeff (algebraMap ℚ F q) (model x))
    {s : O} {p : Fin 7 → O} (he : ∀ j, ι (p j) = ι s * x j) (n : ℕ) (hn : 0 < n) :
    ι (moment (model p) n) = 6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n := by
  have hf : -algebraMap ℚ F q * moment (model x) n = (Pressure.V n : F) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm j, ← map_intCast (algebraMap ℚ F), Pressure.V_cast, Nat.cast_succ]
  rw [Pressure.V, Int.cast_mul, Int.cast_ofNat] at hf
  have ht : ι ∘ p = fun j => ι s * x j := funext he
  rw [map_moment, model_map, ht, ← model_scale, Rational.moment_scale,
    map_div₀, map_neg, map_ofNat]
  have hq' : algebraMap ℚ F q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hq
  field_simp
  linear_combination -(ι s ^ n) * hf

theorem scaled_reversal {q : ℚ} {s : O} {p : Fin 7 → O}
    (hm : ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
      6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n) :
    p 2 ^ 2 + p 3 ^ 2 = 0 := by
  have hz : Pressure.z 2 = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_two]
    norm_num
  have he := hm 2 (by decide)
  rw [hz, Int.cast_zero, mul_zero, zero_mul] at he
  have h' := (map_eq_zero_iff _ hi).mp he
  rw [model, moment_two] at h'
  have ht := (mul_eq_zero.mp h').resolve_left (by norm_num)
  simpa [Matrix.trace, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using ht

theorem normalized {q : ℚ} (hq : q ≠ 0) (h : CyclicOver q) :
    ∃ (s : O) (p : Fin 7 → O) (i : O), s ≠ 0 ∧
      (s = 1 ∨ (¬ IsUnit s ∧ ∃ j, IsUnit (p j))) ∧ p 6 ≠ 0 ∧ i ^ 2 = -1 ∧
      p 3 = i * p 2 ∧ ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
        6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n := by
  obtain ⟨K, _, p, hp, hm⟩ := h
  let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] F).comp K.val
  have hm' := hm.map φ
  rw [φ.commutes, show mapBlocks φ (model p) = model (φ ∘ p) from model_map φ.toRingHom p] at hm'
  obtain ⟨s, y, hs, hs', he⟩ := normalize (φ ∘ p)
  have hy : y 6 ≠ 0 := by
    rw [← map_ne_zero_iff _ hi, he, Function.comp_apply]
    exact mul_ne_zero ((map_ne_zero_iff _ hi).mpr hs) ((map_ne_zero_iff _ φ.injective).mpr hp)
  have ht := scale_match hq hm' he
  obtain ⟨i, hi', hrev⟩ := orient (scaled_reversal ht)
  exact ⟨s, y, i, hs, hs', hy, hi', hrev, ht⟩

end Turns.CycleScale
