import Turns.CycleRowPack

/-!
# Characteristic-nine packed comparison for the divided trace row

Check the polynomial of lane digits and the polynomial of its exact
quotient by three using the same carry test. Both steps have a bound
on the mass of the coefficients, so the two factors of three arise
coefficientwise.
-/

namespace Turns.CycleRow.ModNine
open CycleFinite (Exp weight coeff_le_eval_one three_dvd_of_mask)
open MvPolynomial (X)

abbrev Poly := MvPolynomial Residue.Var (ZMod 9)

def maskCheck (w n u : ℕ) : Bool :=
  CycleFinite.maskCheck w n u && CycleFinite.maskCheck w n (u / 3)

noncomputable section

def term (e : Exp) : Poly :=
  X .a ^ e.a * X .b ^ e.b * X .x ^ e.x * X .y ^ e.y * X .c ^ e.c * X .d ^ e.d

private def unpack (B j k : ℕ) : Exp :=
  let b := k % B
  let x := k / B % B
  let y := k / B / B % B
  let c := k / B / B / B % B
  let d := k / B / B / B / B
  ⟨j - (b+x+y+c+2*d), b, x, y, c, d⟩

private theorem unpack_idx (e : Exp) (j B : ℕ) (he : weight e = j) (hj : j < B) :
    unpack B j (idx B e) = e := by
  unfold weight at he
  have hB : 0 < B := by omega
  have hb : e.b < B := by omega
  have hx : e.x < B := by omega
  have hy : e.y < B := by omega
  have hc : e.c < B := by omega
  have ha : j - (e.b + e.x + e.y + e.c + 2*e.d) = e.a := by omega
  simp only [unpack, idx, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hc,
    Nat.zero_add, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hc, ha]

inductive Coded (B j : ℕ) : Polynomial ℕ → Poly → Prop
  | zero : Coded B j 0 0
  | atom (v : ℕ) (e : Exp) (h : weight e = j) :
      Coded B j (Polynomial.monomial (idx B e) v) ((v : Poly) * term e)
  | add {P Q p q} : Coded B j P p → Coded B j Q q → Coded B j (P+Q) (p+q)

private def product (e f : Exp) : Exp :=
  ⟨e.a + f.a, e.b + f.b, e.x + f.x, e.y + f.y, e.c + f.c, e.d + f.d⟩

private theorem term_product (e f : Exp) : term (product e f) = term e * term f := by
  simp only [term, product, pow_add]
  ac_rfl

theorem Coded.mul {B i j : ℕ} {P Q p q} (hp : Coded B i P p) (hq : Coded B j Q q) :
    Coded B (i+j) (P*Q) (p*q) := by
  induction hp with
  | zero => simpa only [zero_mul] using (Coded.zero (B := B) (j := i+j))
  | add _ _ h₁ h₂ =>
    rw [add_mul, add_mul]
    exact Coded.add h₁ h₂
  | atom v e he =>
    induction hq with
    | zero => simp only [mul_zero]; exact Coded.zero
    | add _ _ h₁ h₂ =>
      rw [mul_add, mul_add]
      exact Coded.add h₁ h₂
    | atom w f hf =>
      have hw : weight (product e f) = i+j := by
        simp only [weight, product] at *
        omega
      have hc : idx B (product e f) = idx B e + idx B f := by
        simp only [idx, product, mul_add]
        ac_rfl
      have ht := Coded.atom (B := B) (v*w) _ hw
      rw [hc, Nat.cast_mul, term_product, mul_mul_mul_comm] at ht
      rw [Polynomial.monomial_mul_monomial]
      exact ht

private def recover (B j : ℕ) : Polynomial ℕ →ₗ[ℕ] Poly :=
  Polynomial.lsum fun k => (LinearMap.id : ℕ →ₗ[ℕ] ℕ).smulRight (term (unpack B j k))

private theorem Coded.recover_eq {B j : ℕ} {P p} (hp : Coded B j P p) (hj : j < B) :
    recover B j P = p := by
  induction hp with
  | zero => rw [map_zero]
  | atom v e he =>
    rw [recover, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, nsmul_eq_mul, unpack_idx e j B he hj]
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]

/-- The first number is evaluation at the lane base. The second is a
coefficient mass bound, computed by evaluation at one. -/
def Valid (B w j value mass : ℕ) (f : Poly) : Prop :=
  ∃ P : Polynomial ℕ, Coded B j P f ∧ P.eval (2^w) = value ∧ P.eval 1 = mass

theorem Valid.zero (B w j : ℕ) : Valid B w j 0 0 0 :=
  ⟨0, Coded.zero, Polynomial.eval_zero, Polynomial.eval_zero⟩

theorem Valid.atom (B w v : ℕ) (e : Exp) :
    Valid B w (weight e) (v <<< (w * idx B e)) v ((v : Poly) * term e) := by
  refine ⟨_, Coded.atom v e rfl, ?_, ?_⟩
  · simp only [Polynomial.eval_monomial, Nat.shiftLeft_eq, pow_mul]
  · simp

variable {B w j k u v a b n : ℕ} {p q : Poly}

theorem Valid.add (hp : Valid B w j u a p) (hq : Valid B w j v b q) :
    Valid B w j (u+v) (a+b) (p+q) := by
  obtain ⟨P,hp,ep,mp⟩ := hp
  obtain ⟨Q,hq,eq,mq⟩ := hq
  exact ⟨P+Q,hp.add hq,by rw [Polynomial.eval_add,ep,eq],
    by rw [Polynomial.eval_add,mp,mq]⟩

theorem Valid.mul (hp : Valid B w j u a p) (hq : Valid B w k v b q) :
    Valid B w (j+k) (u*v) (a*b) (p*q) := by
  obtain ⟨P,hp,ep,mp⟩ := hp
  obtain ⟨Q,hq,eq,mq⟩ := hq
  exact ⟨P*Q,hp.mul hq,by rw [Polynomial.eval_mul,ep,eq],
    by rw [Polynomial.eval_mul,mp,mq]⟩

theorem Valid.vanish (hp : Valid B w j u a p) (hj : j < B) (hw : 1 < w)
    (ha : a < 2^w) (hm : maskCheck w n u = true) : p = 0 := by
  obtain ⟨P,hP,he,hmass⟩ := hp
  rw [← hmass] at ha
  rw [← he] at hm
  rw [maskCheck, Bool.and_eq_true] at hm
  obtain ⟨hm₁,hm₂⟩ := hm
  obtain ⟨Q,hQ⟩ := three_dvd_of_mask hw
    (fun i => lt_of_le_of_lt (coeff_le_eval_one _ i) ha) hm₁
  have heq (x : ℕ) : P.eval x = 3 * Q.eval x := by
    rw [hQ, ← show (Polynomial.C (3 : ℕ) : Polynomial ℕ) = 3 by simp,
      Polynomial.eval_mul, Polynomial.eval_C]
  rw [heq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hm₂
  rw [heq] at ha
  have ha' : Q.eval 1 < 2 ^ w := by omega
  obtain ⟨L,hL⟩ := three_dvd_of_mask hw
    (fun i => lt_of_le_of_lt (coeff_le_eval_one _ i) ha') hm₂
  have h₉ : ((9 : ℕ) : Poly) = 0 := by
    rw [← map_natCast (MvPolynomial.C : ZMod 9 →+* Poly), CharP.cast_eq_zero, map_zero]
  have hs : P = (9 : ℕ) • L := by
    rw [hQ, hL, ← mul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  rw [← hP.recover_eq hj, hs, LinearMap.map_smul, nsmul_eq_mul, h₉, zero_mul]

end
end Turns.CycleRow.ModNine
