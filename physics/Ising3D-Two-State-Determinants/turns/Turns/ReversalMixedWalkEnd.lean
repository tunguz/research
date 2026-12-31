import Turns.ReversalMixedScale
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# From the finite leading-form check to the mixed-branch contradiction

This reduction treats the field scale as completely arbitrary and permits
arbitrarily large ramification. Its only finite input is the evaluation of
the five scaled walk rows.
-/
namespace Turns.ReversalMixed

variable {R k F : Type*} [CommRing R] [Field k] [CharP k 3] [Field F]

section
variable (φ : R →+* k)

/-- The required finite input, stated over the coefficient ring and a
residue field of characteristic three. -/
def WalkForms : Prop :=
  ∀ (χ K r l : R), φ χ = 0 → ∀ (j : Bool) (n : ℕ), used n →
    ∃ w : R, Walks.row j n (χ*K) (χ*r) (χ*l) = (χ*r)^n * χ^n * w ∧
      φ w = 2*A n (φ K) (φ r) (φ l)

omit [CharP k 3] in
/-- At least one normalized coordinate is literally one. -/
theorem normalize [PreValuationRing R] (a b c : R)
    (ha : φ a = 0) (hb : φ b = 0) (hc : φ c = 0) :
    ∃ χ x y z : R, φ χ = 0 ∧ a = χ*x ∧ b = χ*y ∧ c = χ*z ∧
      (x = 1 ∨ y = 1 ∨ z = 1) := by
  obtain ⟨u,h|h⟩ := PreValuationRing.cond a b
  · obtain ⟨v,g|g⟩ := PreValuationRing.cond a c
    · exact ⟨a,1,u,v,ha,(mul_one _).symm,h.symm,g.symm,.inl rfl⟩
    · exact ⟨c,v,v*u,1,hc,g.symm,by rw [← mul_assoc, g, h],(mul_one _).symm,.inr (.inr rfl)⟩
  · obtain ⟨v,g|g⟩ := PreValuationRing.cond b c
    · exact ⟨b,u,1,v,hb,h.symm,(mul_one _).symm,g.symm,.inr (.inl rfl)⟩
    · exact ⟨c,v*u,v,1,hc,by rw [← mul_assoc,g,h],g.symm,(mul_one _).symm,.inr (.inr rfl)⟩

end

/-- The scale absorbs any common multiplication of the matrices.
For the doubled recurrence in the paper it is 4ρy. -/
def RowFit (ι : R →+* F) (j : Bool) (K r l : R) : Prop :=
  ∃ y : F, ∀ n : ℕ, used n → ι (Walks.row j n K r l) =
    ι (Walks.row j 2 K r l) * (Pressure.z (2*n) : F) * y^(n-2)

theorem no_rows [PreValuationRing R] (φ : R →+* k) (ι : R →+* F) (hi : Function.Injective ι)
    (hf : WalkForms φ) (j : Bool) (K r l : R) (hr : r ≠ 0)
    (hK : φ K = 0) (hr₀ : φ r = 0) (hl : φ l = 0) : ¬ RowFit ι j K r l := by
  classical
  rintro ⟨y, h⟩
  obtain ⟨χ, x, b, c, hχ, rfl,rfl,rfl, h1⟩ := normalize φ K r l hK hr₀ hl
  have he (n : ℕ) : ∃ w : R, used n →
      Walks.row j n (χ*x) (χ*b) (χ*c) = (χ*b)^n * χ^n * w ∧ φ w = 2*A n (φ x) (φ b) (φ c) := by
    by_cases hu : used n
    · obtain ⟨w, hw⟩ := hf χ x b c hχ j n hu
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose W hw using he
  let d := ι (χ*b) * ι χ
  have hd : d ≠ 0 := mul_ne_zero ((map_ne_zero_iff ι hi).mpr hr)
    ((map_ne_zero_iff ι hi).mpr (left_ne_zero_of_mul hr))
  have hs (n : ℕ) (hu : used n) :
      ι (Walks.row j n (χ*x) (χ*b) (χ*c)) = d^n * ι (W n) := by
    rw [(hw n hu).1, map_mul, map_mul, map_pow, map_pow, ← mul_pow]
  have hgeo (n : ℕ) (hu : used n) :
      ι (W n) = ι (W 2) * (Pressure.z (2*n) : F) * (y/d)^(n-2) := by
    have he' := h n hu
    rw [hs n hu, hs 2 (by decide)] at he'
    apply mul_left_cancel₀ (pow_ne_zero n hd)
    rw [he', div_pow, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hd)]
    have hn : d^2 * d^(n-2) = d^n := by
      rw [← pow_add, Nat.add_sub_of_le (by unfold used at hu; omega : 2 ≤ n)]
    linear_combination (ι (W 2) * (Pressure.z (2*n) : F) * y^(n-2)) * hn
  obtain ⟨hx, hb, hc⟩ := rows_reduce φ ι hi W (y/d) (φ x) (φ b) (φ c)
    (fun n hu => (hw n hu).2) hgeo
  rcases h1 with rfl | rfl | rfl
  · exact one_ne_zero ((map_one φ).symm.trans hx)
  · exact one_ne_zero ((map_one φ).symm.trans hb)
  · exact one_ne_zero ((map_one φ).symm.trans hc)

end Turns.ReversalMixed
