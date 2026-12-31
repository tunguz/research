import Turns.Matches
import Turns.Specialization
import Turns.WalkTrace

/-!
# Number field models for exact walk matches

The recurrence for walks makes every moment a polynomial in the block entries.
Representing equal entries by the same variable and rational entries by constants
preserves the common straight and reversal blocks and allows a prescribed rational
multiplier. The specialization is simultaneous over all positive degrees.
-/

noncomputable section

namespace Turns.Walk

open MvPolynomial

section Maps

variable {R S : Type*}

/-- Apply a function to every entry of every block. -/
def mapBlocks (φ : R → S) (T : Blocks R) : Blocks S :=
  fun u v => (T u v).map φ

theorem map_rule (φ : R → S) (A C : Mat R) (B : Blocks R) :
    mapBlocks φ (rule A C B) = rule (A.map φ) (C.map φ) (mapBlocks φ B) := by
  funext u v
  simp only [rule, mapBlocks]
  split_ifs <;> rfl

variable [CommRing R] [CommRing S] {G : Type*} [FunLike G R S] [RingHomClass G R S]

theorem map_walks (φ : G) (T : Blocks R) (n : ℕ) (i j : State) (d : Site) :
    φ (walks T n i j d) = walks (mapBlocks φ T) n i j d := by
  induction n generalizing i d with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, walks, map_sum]
    simp only [map_mul, ih, mapBlocks, Matrix.map_apply]

theorem map_moment (φ : G) (T : Blocks R) (n : ℕ) :
    φ (moment T n) = moment (mapBlocks φ T) n := by
  simp only [moment_walks, map_sum, map_walks]

/-- Transport all moment equations along a rational algebra homomorphism. -/
theorem Matches.map [Algebra ℚ R] [Algebra ℚ S] {f : ℕ → ℚ} {l : R} {T : Blocks R}
    (h : Matches f l T) (φ : R →ₐ[ℚ] S) : Matches f (φ l) (mapBlocks φ T) := by
  intro n
  simpa only [map_mul, map_neg, map_moment, AlgHom.commutes] using congrArg φ (h n)

end Maps

section Polynomial

variable {σ : Type*} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Polynomial equations for the entire sequence of walk moments. -/
def matchEquation (f : ℕ → ℚ) (l : MvPolynomial σ ℚ)
    (T : Blocks (MvPolynomial σ ℚ)) (n : ℕ) : MvPolynomial σ ℚ :=
  -l * moment T (n + 1) - C (((n : ℚ) + 1) * f (n + 1))

theorem matches_iff_aeval (f : ℕ → ℚ) (l : MvPolynomial σ ℚ)
    (T : Blocks (MvPolynomial σ ℚ)) (x : σ → R) :
    Matches f (aeval x l) (mapBlocks (aeval x) T) ↔
      ∀ n, aeval x (matchEquation f l T n) = 0 := by
  simp only [Matches, matchEquation, map_sub, map_mul, map_neg, map_moment,
    aeval_C, sub_eq_zero]

/-- Any polynomially parametrized family over the rationals admits specialization
in one number field. There is no bound on the degrees of the moments. -/
theorem exists_numberField_of_polynomial_match [Finite σ] {F : Type*} [Field F] [CharZero F]
    {f : ℕ → ℚ} (l : MvPolynomial σ ℚ) (T : Blocks (MvPolynomial σ ℚ)) (x : σ → F)
    (h : Matches f (aeval x l) (mapBlocks (aeval x) T)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : σ → K, Matches f (aeval y l) (mapBlocks (aeval y) T) := by
  obtain ⟨K, hK, y, hy⟩ := Specialization.exists_numberField_of_rat
    (matchEquation f l T) x ((matches_iff_aeval f l T x).mp h)
  exact ⟨K, hK, y, (matches_iff_aeval f l T y).mpr hy⟩

end Polynomial

section Entries

variable {F : Type*} [Field F] [CharZero F]

open scoped Classical in
/-- Assign constants to rational entries and a variable to each other entry of `s`.
Values outside `s` that are irrational do not occur in the equations. -/
private def entry (s : Set F) (a : F) : MvPolynomial s ℚ :=
  if hq : ∃ q : ℚ, algebraMap ℚ F q = a then C hq.choose
  else if ha : a ∈ s then X ⟨a, ha⟩ else 0

private theorem entry_rat (s : Set F) (q : ℚ) :
    entry s (algebraMap ℚ F q) = C q := by
  have h : ∃ r : ℚ, algebraMap ℚ F r = algebraMap ℚ F q := ⟨q, rfl⟩
  rw [entry, dite_eq_left h, (algebraMap ℚ F).injective h.choose_spec]

private theorem aeval_entry (s : Set F) (a : F) (ha : a ∈ s) :
    aeval (fun b : s => b.val) (entry s a) = a := by
  by_cases hq : ∃ q : ℚ, algebraMap ℚ F q = a
  · rw [entry, dite_eq_left hq, aeval_C, hq.choose_spec]
  · rw [entry, dite_eq_right hq, dite_eq_left ha, aeval_X]

/-- Specialize arbitrary blocks, preserving all rational entries and equalities
between entries. The function `φ` denotes a simultaneous choice of replacements,
without any assertion that it is a field homomorphism. -/
theorem Matches.specialize {f : ℕ → ℚ} {l : F} {T : Blocks F} (h : Matches f l T) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ φ : F → K, (∀ q : ℚ, φ (algebraMap ℚ F q) = algebraMap ℚ K q) ∧
        Matches f (φ l) (mapBlocks φ T) := by
  let z : Option (State × State) → F
    | none => l
    | some (i, j) => T i.1 j.1 i.2 j.2
  let s := Set.range z
  let x : s → F := Subtype.val
  have hl : aeval x (entry s l) = l := aeval_entry s l ⟨none, rfl⟩
  have hT : mapBlocks (aeval x) (mapBlocks (entry s) T) = T := by
    funext u v
    ext i j
    exact aeval_entry s _ ⟨some ((u, i), (v, j)), rfl⟩
  obtain ⟨K, hK, y, hy⟩ := exists_numberField_of_polynomial_match (f := f)
    (entry s l) (mapBlocks (entry s) T) x (by rwa [hl, hT])
  refine ⟨K, hK, fun a => aeval y (entry s a), ?_, hy⟩
  intro q
  simp only [entry_rat, aeval_C]

variable {f : ℕ → ℚ} {l : F} {A C : Mat F} {B : Blocks F}

/-- A match with a common straight block, a common reversal block and arbitrary
directional turns over a characteristic-zero field (in particular `ℂ`) gives a
match of the same form over one number field. -/
theorem Matches.numberField (h : Matches f l (rule A C B)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (l' : K) (A' C' : Mat K) (B' : Blocks K), Matches f l' (rule A' C' B') := by
  obtain ⟨K, hK, φ, _, hφ⟩ := h.specialize
  rw [map_rule] at hφ
  exact ⟨K, hK, φ l, A.map φ, C.map φ, mapBlocks φ B, hφ⟩

/-- A prescribed rational multiplier can be kept unchanged. -/
theorem Matches.numberField_fixed {q : ℚ} (h : Matches f (algebraMap ℚ F q) (rule A C B)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (A' C' : Mat K) (B' : Blocks K), Matches f (algebraMap ℚ K q) (rule A' C' B') := by
  obtain ⟨K, hK, φ, hr, hφ⟩ := h.specialize
  rw [hr, map_rule] at hφ
  exact ⟨K, hK, A.map φ, C.map φ, mapBlocks φ B, hφ⟩

/-- The interpolation subfamily retains the identity straight block, zero
reversals and multiplier `1/4` under simultaneous specialization. -/
theorem Matches.numberField_quarter (h : Matches f ((1 : F) / 4) (rule 1 0 B)) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ B' : Blocks K, Matches f ((1 : K) / 4) (rule 1 0 B') := by
  obtain ⟨K, hK, φ, hr, hφ⟩ := h.specialize
  have h0 : φ 0 = 0 := by simpa using hr 0
  have h1 : φ 1 = 1 := by simpa using hr 1
  have h4 : φ (1 / 4) = 1 / 4 := by simpa using hr (1 / 4)
  rw [h4, map_rule, Matrix.map_one φ h0 h1, Matrix.map_zero φ h0] at hφ
  exact ⟨K, hK, mapBlocks φ B, hφ⟩

end Entries

/-- Complex and number field realizability are equivalent for the all-orders
problem with a common straight block and a common reversal block. -/
theorem exists_complex_iff_numberField (f : ℕ → ℚ) :
    (∃ (l : ℂ) (A C : Mat ℂ) (B : Blocks ℂ), Matches f l (rule A C B)) ↔
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
        ∃ (l : K) (A C : Mat K) (B : Blocks K), Matches f l (rule A C B) := by
  constructor
  · rintro ⟨l, A, C, B, h⟩
    exact h.numberField
  · rintro ⟨K, _, l, A, C, B, h⟩
    let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).comp K.val
    have hφ := h.map φ
    rw [map_rule] at hφ
    exact ⟨φ l, A.map φ, C.map φ, mapBlocks φ B, hφ⟩

end Turns.Walk
