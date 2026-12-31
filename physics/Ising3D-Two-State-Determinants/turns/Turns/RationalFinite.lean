import Turns.RationalComplex
import Turns.RationalCutoff

/-!
# A finite set of rational candidates

The multiplier coordinate satisfies a product of rational linear factors
in the universal quotient by the moment equations. Otherwise some prime
quotient avoids every such factor, and its fraction field contradicts
rationality. Noetherianity makes both the factors and all remaining
equations consequences of a finite prefix. This gives no numerical bound
on that prefix.
-/

noncomputable section

namespace Turns.Rational

open Walk MvPolynomial

section Certificate

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Every pressure match in a commutative rational algebra satisfies a
product of rational linear factors. The list permits repeated factors
because the algebra need not be reduced. -/
theorem annihilator {l : A} {T : Blocks A} (h : Matches Pressure.coeff l T) :
    ∃ qs : List ℚ, (qs.map fun q => l - algebraMap ℚ A q).prod = 0 := by
  let f := fun q : ℚ => l - algebraMap ℚ A q
  let S : Submonoid A :=
    { carrier := {x | ∃ qs : List ℚ, (qs.map f).prod = x}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨xs, rfl⟩ ⟨ys, rfl⟩
        exact ⟨xs ++ ys, by rw [List.map_append, List.prod_append]⟩ }
  change (0 : A) ∈ S
  by_contra hz
  have hd : Disjoint (↑(⊥ : Ideal A) : Set A) (↑S) := by
    rw [Set.disjoint_left]
    intro x hx
    rw [show x = 0 from hx]
    exact hz
  obtain ⟨P, _, _, hP⟩ := Ideal.exists_le_prime_disjoint ⊥ S hd
  let K := FractionRing (A ⧸ P)
  let g := (algebraMap (A ⧸ P) K).comp (Ideal.Quotient.mk P)
  have : CharZero K := charZero_of_injective_ringHom (g.comp (algebraMap ℚ A)).injective
  obtain ⟨q, hq⟩ := multiplier (h.map g.toRatAlgHom)
  have hf : g (f q) = 0 := by
    change g.toRatAlgHom (l - algebraMap ℚ A q) = 0
    rw [map_sub, AlgHom.commutes, hq, sub_self]
  refine (Set.disjoint_left.mp hP) ?_ (show f q ∈ S from ⟨[q], by simp⟩)
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) K)).mp hf)

end Certificate

abbrev Slot := Option (State × State)
abbrev Poly := MvPolynomial Slot ℚ

/-- All directed blocks are independent, including the straight and reverse blocks. -/
def variableBlocks : Blocks Poly := fun u v => Matrix.of fun i j => X (some ((u, i), (v, j)))

/-- Universal equations indexed from degree one. -/
def equation (n : ℕ) : Poly := matchEquation Pressure.coeff (X none) variableBlocks n

/-- A finite algebraic certificate exists in the original polynomial ring.
The empty product would certify that no solution exists. -/
theorem certificate :
    ∃ (N : ℕ) (qs : List ℚ),
      (qs.map fun q => (X none : Poly) - C q).prod ∈ Ideal.span (equation '' Set.Iio N) ∧
      ∀ n, equation n ∈ Ideal.span (equation '' Set.Iio N) := by
  obtain ⟨N, hN⟩ := finite_cutoff equation
  let I := Ideal.span (equation '' Set.Iio N)
  let φ := Ideal.Quotient.mkₐ ℚ I
  have h : Matches Pressure.coeff (φ (X none)) (mapBlocks φ variableBlocks) := by
    intro n
    have hn : φ (equation n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hN n)
    rw [equation, matchEquation, map_sub, map_mul, map_neg, map_moment, ← algebraMap_eq,
      AlgHom.commutes, sub_eq_zero] at hn
    exact hn
  obtain ⟨qs, hqs⟩ := annihilator h
  refine ⟨N, qs, ?_, hN⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  simpa only [map_list_prod, List.map_map, Function.comp_def, map_sub, ← algebraMap_eq,
    AlgHom.commutes] using hqs

universe u

/-- A single finite prefix already forces exact matching and restricts the
multiplier to one finite set of rationals, simultaneously over all fields
of characteristic zero. The blocks need not have a common straight or
reversal value. -/
theorem finite_candidates :
    ∃ (N : ℕ) (s : Finset ℚ), ∀ {F : Type u} [Field F] [CharZero F] (l : F) (T : Blocks F),
      (∀ n : ℕ, n < N → -l * moment T (n + 1) =
        algebraMap ℚ F (((n : ℚ) + 1) * Pressure.coeff (n + 1))) →
      Matches Pressure.coeff l T ∧ ∃ q ∈ s, algebraMap ℚ F q = l := by
  obtain ⟨N, qs, hqs, hN⟩ := certificate
  refine ⟨N, qs.toFinset, ?_⟩
  intro F _ _ l T h
  let x : Slot → F
    | none => l
    | some (u, v) => T u.1 v.1 u.2 v.2
  have hY : mapBlocks (aeval x) variableBlocks = T := by
    funext u v
    ext a b
    exact aeval_X x (some ((u, a), (v, b)))
  have hn (n : ℕ) : equation n ∈ RingHom.ker (aeval x) ↔
      -l * moment T (n + 1) = algebraMap ℚ F (((n : ℚ) + 1) * Pressure.coeff (n + 1)) := by
    rw [RingHom.mem_ker, equation, matchEquation, map_sub, map_mul, map_neg, map_moment,
      aeval_X, aeval_C, hY, sub_eq_zero]
  have hker : Ideal.span (equation '' Set.Iio N) ≤ RingHom.ker (aeval x) := by
    rw [Ideal.span_le]
    rintro _ ⟨n, ha, rfl⟩
    exact (hn n).mpr (h n ha)
  refine ⟨fun n => (hn n).mp (hker (hN n)), ?_⟩
  have hprod := RingHom.mem_ker.mp (hker hqs)
  simp only [map_list_prod, List.map_map, Function.comp_def, map_sub, aeval_X, aeval_C,
    List.prod_eq_zero_iff, List.mem_map, sub_eq_zero] at hprod
  obtain ⟨q, hmem, he⟩ := hprod
  exact ⟨q, List.mem_toFinset.mpr hmem, he.symm⟩

/-- Across all complex block arrays, only finitely many different scalars
can multiply the log determinant to give the cubic pressure. -/
theorem finite_identity_multipliers :
    {l : ℂ | ∃ T : Blocks ℂ, IsingIdentity l T}.Finite := by
  obtain ⟨N, s, h⟩ := finite_candidates.{0}
  refine (s.finite_toSet.image (algebraMap ℚ ℂ)).subset ?_
  rintro l ⟨T, hT⟩
  exact (h l T (fun n _ => (identity_iff l T).mp hT n)).2

end Turns.Rational
