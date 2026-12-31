import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A single coefficient ring for all ramification indices

Fix the integers in the completed algebraic closure of the 3-adic field.
An element in its maximal ideal has some power divisible by three. The
exponent depends on the element. The argument needs no discrete value group.
-/

noncomputable section
namespace Turns.CycleScale
open IsLocalRing

abbrev F := ℂ_[3]
abbrev O := ↥(𝓞_ℂ_[3])
abbrev k := ResidueField O
abbrev ι : O →+* F := algebraMap O F
abbrev ρ : O →+* k := residue O

theorem hi : Function.Injective ι := (PadicComplexInt.integers 3).hom_inj

theorem rho_unit (x : O) : ρ x ≠ 0 ↔ IsUnit x := residue_ne_zero_iff_isUnit _

theorem rho_zero (x : O) : ρ x = 0 ↔ ¬ IsUnit x := by
  rw [← rho_unit, not_not]

theorem val_small {x : O} (hx : ¬ IsUnit x) : Valued.v (ι x) < 1 :=
  lt_of_le_of_ne ((PadicComplexInt.integers 3).map_le_one x)
    (mt (PadicComplexInt.integers 3).isUnit_iff_valuation_eq_one.mpr hx)

theorem val_three : Valued.v (ι 3) < 1 := by
  rw [map_ofNat]
  have h := PadicComplex.valuation_p 3
  norm_num at h
  rw [h]
  norm_num

instance residue_three : CharP k 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr
  rw [← map_natCast ρ]
  apply (rho_zero _).mpr
  rw [(PadicComplexInt.integers 3).isUnit_iff_valuation_eq_one]
  exact val_three.ne

theorem hun (n : ℕ) (hn : ¬ 3 ∣ n) : IsUnit (n : O) := by
  rw [← rho_unit, map_natCast]
  exact mt (CharP.cast_eq_zero_iff k 3 n).mp hn

theorem pow_dvd {x : O} (hx : ¬ IsUnit x) : ∃ e : ℕ, (3 : O) ∣ x ^ e := by
  have hpos : 0 < Valued.v (ι 3) :=
    (PadicComplexInt.integers 3).valuation_pos_iff_ne_zero.mpr (by norm_num)
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hpos (val_small hx)
  refine ⟨e, (PadicComplexInt.integers 3).dvd_of_le ?_⟩
  rw [map_pow, Valuation.map_pow]
  exact he.le

theorem split (s : O) : (∃ e : ℕ, (3 : O) ∣ s ^ e) ∨ ρ s ≠ 0 := by
  by_cases hs : IsUnit s
  · exact Or.inr ((rho_unit _).mpr hs)
  · exact Or.inl (pow_dvd hs)

instance separated : IsHausdorff (Ideal.span {(3 : O)}) O := by
  apply isHausdorff_iff.mpr
  intro x hx
  by_contra h
  have hpos : 0 < Valued.v (ι x) :=
    (PadicComplexInt.integers 3).valuation_pos_iff_ne_zero.mpr h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos val_three
  have he : Ideal.Quotient.mk (Ideal.span {(3 : O)} ^ n) x =
      Ideal.Quotient.mk (Ideal.span {(3 : O)} ^ n) 0 := by
    simpa using! hx n
  rw [Ideal.Quotient.eq, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at he
  have hle := (PadicComplexInt.integers 3).le_of_dvd he
  rw [map_pow, Valuation.map_pow] at hle
  exact hn.not_ge hle

end Turns.CycleScale
