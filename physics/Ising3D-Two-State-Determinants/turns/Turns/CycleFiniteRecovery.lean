import Turns.CycleFiniteEncoding

/-!
# Multiplication and recovery of homogeneous residue polynomials

The omitted exponent is fixed by the total weight. At weight at most
24, the four base-25 digits are each less than 25. Thus reconstruction
is exact on the whole homogeneous piece, including repeated monomials.
-/

namespace Turns.CycleFinite
open Residue
noncomputable section

theorem code_decode (j k : ℕ) : code (decode j k) = k := by
  simp only [code, decode]
  omega

theorem decode_code (e : Exp) (j : ℕ) (he : weight e = j) (hj : j ≤ 24) :
    decode j (code e) = e := by
  unfold weight at he
  have hd₁ : code e / 25 = e.x + 25*e.y + 625*e.c + 15625*e.d := by unfold code; omega
  have hd₂ : code e / 625 = e.y + 25*e.c + 625*e.d := by unfold code; omega
  have hd₃ : code e / 15625 = e.c + 25*e.d := by unfold code; omega
  have hd₄ : code e / 390625 = e.d := by unfold code; omega
  have hm₁ : code e % 25 = e.b := by unfold code; omega
  have hm₂ : code e / 25 % 25 = e.x := by rw [hd₁]; omega
  have hm₃ : code e / 625 % 25 = e.y := by rw [hd₂]; omega
  have hm₄ : code e / 15625 % 25 = e.c := by rw [hd₃]; omega
  have ha : j - (e.b + e.x + e.y + e.c + 2*e.d) = e.a := by omega
  simp only [decode, hm₁, hm₂, hm₃, hm₄, hd₄, ha]

private def product (e f : Exp) : Exp :=
  ⟨e.a + f.a, e.b + f.b, e.x + f.x, e.y + f.y, e.c + f.c, e.d + f.d⟩

private theorem term_product (e f : Exp) : term (product e f) = term e * term f := by
  simp only [term, product, pow_add]
  ac_rfl

theorem Encoded.mul {i j : ℕ} {P Q p q} (hp : Encoded i P p) (hq : Encoded j Q q) :
    Encoded (i+j) (P*Q) (p*q) := by
  induction hp with
  | zero => simpa only [zero_mul] using (Encoded.zero (j := i+j))
  | add _ _ h₁ h₂ =>
    rw [add_mul, add_mul]
    exact Encoded.add h₁ h₂
  | atom v e he =>
    induction hq with
    | zero => simp only [mul_zero]; exact Encoded.zero
    | add _ _ h₁ h₂ =>
      rw [mul_add, mul_add]
      exact Encoded.add h₁ h₂
    | atom w f hf =>
      have hw : weight (product e f) = i+j := by
        simp only [weight, product] at *
        omega
      have hc : code (product e f) = code e + code f := by
        simp only [code, product]
        omega
      have ht := Encoded.atom (v*w) _ hw
      rw [hc, Nat.cast_mul, term_product, mul_mul_mul_comm] at ht
      rw [Polynomial.monomial_mul_monomial]
      exact ht

def reconstruct (j : ℕ) : Polynomial ℕ →ₗ[ℕ] Poly :=
  Polynomial.lsum fun k => (LinearMap.id : ℕ →ₗ[ℕ] ℕ).smulRight (term (decode j k))

theorem Encoded.recover {j : ℕ} {P p} (hp : Encoded j P p) (hj : j ≤ 24) :
    reconstruct j P = p := by
  induction hp with
  | zero => rw [map_zero]
  | atom v e he =>
    rw [reconstruct, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, nsmul_eq_mul, decode_code e j he hj]
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]

theorem Encoded.vanish {j : ℕ} {P p} (hp : Encoded j P p) (hj : j ≤ 24)
    (h : ∃ Q, P = 3 * Q) : p = 0 := by
  obtain ⟨Q, he⟩ := h
  have h₃ : ((3 : ℕ) : Poly) = 0 := by
    rw [← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly), CharP.cast_eq_zero, map_zero]
  have hs : P = (3 : ℕ) • Q := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using he
  rw [← hp.recover hj, hs, LinearMap.map_smul, nsmul_eq_mul, h₃, zero_mul]

end
end Turns.CycleFinite
