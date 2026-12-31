import Turns.CycleRowBridge
import Turns.CycleRowDivided
import Turns.CycleRowOrbitCube
import Turns.CycleRowInput
import Turns.CycleResiduePack9

/-!
# Recovering the divided eighteenth row from a sixth-order trace

An orbit congruence modulo nine compares the eighteenth row to a
Frobenius lift of a sixth-order trace including two twists. The resulting
calculation uses the integral trace until after the factor of three
has been cancelled. The comparison also gives the ordinary sixth row.
-/

noncomputable section
namespace Turns.CycleRow.ModNine
open MvPolynomial (X)

def red9 : ZPoly →+* Poly := MvPolynomial.map (Int.castRingHom (ZMod 9))

theorem kernel9 (p : ZPoly) : 9 ∣ p ↔ red9 p = 0 := by
  have h (i : ℤ) : Int.castRingHom (ZMod 9) i = 0 ↔ 9 ∣ i := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd i 9
  simpa only [map_ofNat, red9] using
    MvPolynomial.C_dvd_iff_map_hom_eq_zero _ _ h p

theorem kernel3 (p : ZPoly) : 3 ∣ p ↔ reduce p = 0 := by
  have h (i : ℤ) : Int.castRingHom (ZMod 3) i = 0 ↔ 3 ∣ i := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd i 3
  simpa only [map_ofNat, reduce] using
    MvPolynomial.C_dvd_iff_map_hom_eq_zero _ _ h p

theorem lift_cube (p : ZPoly) : reduce (polynomialLift p) = reduce p ^ 3 := by
  have h := (kernel3 _).mp (polynomialLift_congruent p)
  rw [map_sub, map_pow, sub_eq_zero] at h
  exact h.symm

def base : ZPoly := X .d + (X .x ^ 2 - X .y ^ 2 - X .c * (X .x + X .y))

def twisted (R : Type*) [CommRing R] (z : Residue.Var → R) :=
  rooted z 6 + lineRooted z 6 1 + lineRooted z 6 2

theorem red9_twisted : red9 (twisted ZPoly X) = twisted Poly X := by
  simp only [twisted, map_add, map_rooted, map_lineRooted]
  rw [show red9 ∘ (X : Residue.Var → ZPoly) = (X : Residue.Var → Poly) by
    funext j; simp [red9]]

/-- The integral witness B reduces to the proposed cube root. -/
theorem divided_of_nine {B U : ZPoly}
    (ho : 9 ∣ T 18 - polynomialLift (twisted ZPoly X))
    (hc : red9 (twisted ZPoly X - base ^ 3 - 3 * B) = 0)
    (hU : 3 * U = T 18 - T 6 ^ 3) :
    reduce base ^ 3 = reduce (T 6) ∧ reduce B ^ 3 = reduce U := by
  have hp : 9 ∣ T 18 - polynomialLift base ^ 3 - 3 * polynomialLift B := by
    have ht := map_dvd polynomialLift ((kernel9 _).mpr hc)
    rw [map_ofNat, map_sub, map_sub, map_pow, map_mul, map_ofNat] at ht
    convert dvd_add ho ht using 1
    ring
  have hs : 3 ∣ T 6 - polynomialLift base := by
    obtain ⟨x,hx⟩ := hp
    have he : 3 ∣ T 6 ^ 3 - polynomialLift base ^ 3 := by
      refine ⟨polynomialLift B + 3*x - U, ?_⟩
      linear_combination hx + hU
    have h := (kernel3 _).mp he
    rw [map_sub, map_pow, map_pow, sub_eq_zero] at h
    rw [kernel3, map_sub, sub_eq_zero]
    exact frobenius_inj Residue.Poly 3 h
  have h6 := (kernel3 _).mp hs
  rw [map_sub, sub_eq_zero, lift_cube] at h6
  refine ⟨h6.symm, ?_⟩
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hs
  have hd : 3 ∣ U - polynomialLift B := by
    refine ⟨x - y * (polynomialLift base ^ 2 + 3 * polynomialLift base * y + 3 * y ^ 2), ?_⟩
    apply mul_left_cancel₀ (by norm_num : (3 : ZPoly) ≠ 0)
    rw [sub_eq_iff_eq_add.mp hy] at hU
    linear_combination hU + hx
  have he := (kernel3 _).mp hd
  rw [map_sub, sub_eq_zero, lift_cube] at he
  exact he.symm

/-- Reuse the same natural coefficients for the input in both moduli. -/
theorem coded_lift {B j : ℕ} {P : Polynomial ℕ} {p : Residue.Poly}
    (h : CycleRow.Coded B j P p) :
    ∃ b : ZPoly, reduce b = p ∧ Coded B j P (red9 b) := by
  induction h with
  | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact Coded.zero⟩
  | atom v e he =>
    refine ⟨(v : ZPoly) * (X .a ^ e.a * X .b ^ e.b * X .x ^ e.x *
      X .y ^ e.y * X .c ^ e.c * X .d ^ e.d), ?_, ?_⟩
    · simp [reduce, CycleFinite.term]
    · simpa [red9, term] using (Coded.atom (B := B) v e he)
  | add _ _ h₁ h₂ =>
    obtain ⟨u,hu,hu'⟩ := h₁
    obtain ⟨v,hv,hv'⟩ := h₂
    exact ⟨u+v, by rw [map_add, hu, hv], by rw [map_add]; exact Coded.add hu' hv'⟩

theorem valid_lift (B w : ℕ) :
    ∃ p : ZPoly, reduce p = CycleFinite.rows 18 ∧
      Valid B w 6 (packRow B w 18).1 (packRow B w 18).2 (red9 p) := by
  obtain ⟨P,hP,he,hm⟩ := packRow_valid B w 18 (by decide)
  obtain ⟨p,hp,hp'⟩ := coded_lift hP
  exact ⟨p,hp,P,hp',he,hm⟩

end Turns.CycleRow.ModNine
