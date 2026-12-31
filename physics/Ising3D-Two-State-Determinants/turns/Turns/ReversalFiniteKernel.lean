import Turns.ReversalFinitePack
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! # Packing homogeneous weight-32 ternary convolutions

Three light variables and five heavy ones occur in the uniform elimination.
The dropped variable r has weight one. A product of complementary weights
determines its exponent from the remaining seven. Two additive indices
encode the latter, one for the outer collection and one for the packed
integer product. -/

namespace Turns.Reversal.Conv

abbrev Poly := MvPolynomial (Fin 8) (ZMod 3)
abbrev Row := Polynomial ℕ

def outer (k : ℕ) := 2*(k%17 + k/17%17 + k/289%17 + k/4913)
def light (i : ℕ) := i%33 + i/33%33 + 2*(i/1089)
def deg (k i : ℕ) := outer k + light i

open MvPolynomial in
noncomputable def mono (w k i : ℕ) : Poly :=
  X 0 ^ (k%17) * X 1 ^ (k/17%17) * X 2 ^ (k/289%17) *
  X 3 ^ (i%33) * X 4 ^ (i/33%33) * X 5 ^ (i/1089) *
  X 6 ^ (w - deg k i) * X 7 ^ (k/4913)

private theorem no_carry (k l b : ℕ) (h : k%b+l%b < b) :
    (k+l)%b = k%b+l%b ∧ (k+l)/b = k/b+l/b := by
  have p : 0 < b := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt h, Nat.add_div p, ite_eq_right (by omega), Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem mono_mul {w v k l i j : ℕ} (hw : w+v=32)
    (hi : deg k i ≤ w) (hj : deg l j ≤ v) :
    mono 32 (k+l) (i+j) = mono w k i * mono v l j := by
  have h₁ : outer k + outer l ≤ 32 := by unfold deg at hi hj; omega
  have h₂ : light i + light j ≤ 32 := by unfold deg at hi hj; omega
  have hb (a b c d f g h j : ℕ) (he : 2*(a+b+c+d) + 2*(f+g+h+j) ≤ 32) :
      a+f<17 ∧ b+g<17 ∧ c+h<17 := by omega
  have hl (a b c f g h : ℕ) (he : a+b+2*c + (f+g+2*h) ≤ 32) :
      a+f<33 ∧ b+g<33 := by omega
  unfold outer at h₁
  unfold light at h₂
  have hm := hb _ _ _ _ _ _ _ _ h₁
  have hn := hl _ _ _ _ _ _ h₂
  obtain ⟨a,ap⟩ := no_carry k l 17 hm.1
  obtain ⟨b,bp⟩ := no_carry (k/17) (l/17) 17 hm.2.1
  obtain ⟨c,d⟩ := no_carry (k/289) (l/289) 17 hm.2.2
  obtain ⟨e,ep⟩ := no_carry i j 33 hn.1
  obtain ⟨f,g⟩ := no_carry (i/33) (j/33) 33 hn.2
  rw [← ap] at b bp
  rw [← ep] at f g
  simp only [Nat.div_div_eq_div_mul, show 17*17 = 289 by decide, show 33*33 = 1089 by decide] at bp g
  rw [← bp] at c d
  simp only [Nat.div_div_eq_div_mul, show 289*17 = 4913 by decide] at d
  have h : 32 - deg (k+l) (i+j) = (w - deg k i) + (v - deg l j) := by
    have he : deg (k+l) (i+j) = deg k i + deg l j := by
      simp only [deg, outer, light, a,b,c,d,e,f,g, Nat.mul_add]
      ac_rfl
    rw [he]
    clear hm hn h₁ h₂ a ap b bp c d e ep f g hb hl
    omega
  simp only [mono, h, a,b,c,d,e,f,g,pow_add]
  ac_rfl

open Polynomial

noncomputable def decode (w k : ℕ) : Row →+ Poly where
  toFun p := p.sum fun i c => (c : Poly) * mono w k i
  map_zero' := by simp
  map_add' a b := by
    rw [sum_add_index] <;> simp [add_mul]

theorem decode_monomial (w k i c : ℕ) :
    decode w k (monomial i c) = (c : Poly) * mono w k i := by
  exact sum_monomial_index c (fun i c => (c : Poly) * mono w k i) (by simp)

theorem decode_mul {w v k l : ℕ} (hw : w + v = 32) (P Q : Row)
    (hp : ∀ i, P.coeff i ≠ 0 → deg k i ≤ w)
    (hq : ∀ i, Q.coeff i ≠ 0 → deg l i ≤ v) :
    decode 32 (k+l) (P*Q) = decode w k P * decode v l Q := by
  conv_lhs =>
    rw [← sum_monomial_eq P, ← sum_monomial_eq Q, sum_def, sum_def]
  change _ = (P.sum fun i c => (c : Poly) * mono w k i) *
    (Q.sum fun i c => (c : Poly) * mono v l i)
  rw [sum_def, sum_def, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [monomial_mul_monomial, decode_monomial, Nat.cast_mul,
    mono_mul hw (hp i (mem_support_iff.mp hi)) (hq j (mem_support_iff.mp hj))]
  ac_rfl

theorem decode_three (w k : ℕ) (p : Row) : decode w k (3 * p) = 0 := by
  have h : (3 : Poly) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (MvPolynomial.C : ZMod 3 →+* Poly) (show (3 : ZMod 3) = 0 by decide)
  rw [show (3 : Row) * p = p + p + p by rw [← two_mul, ← add_one_mul]; norm_num,
    map_add, map_add, ← two_mul, ← add_one_mul, show (2 : Poly)+1 = 3 by norm_num, h, zero_mul]

end Turns.Reversal.Conv
