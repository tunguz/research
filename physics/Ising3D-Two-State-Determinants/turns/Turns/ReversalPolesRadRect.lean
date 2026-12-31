import Turns.ReversalPolesRadFast
import Mathlib.Data.Nat.ModEq

/-!
# Recovering a cofactor from an integer and its support mask

The cofactor is existential. Any nonnegative integer passing these tests
represents a polynomial of the stated support and mass. In particular, we
need no trust in the algorithm that supplied or compressed its digits.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad.Fast
open _root_.Turns.Reversal.Poles.Rad.Kronecker Polynomial

private def tile (s n x : ℕ) : ℕ :=
  Nat.rec x (fun _ r => x ||| (r <<< s)) n

private theorem tile_support {s n x p : ℕ} (h : (tile s n x).testBit p = true) :
    ∃ i ≤ n, ∃ j, p = s*i + j ∧ x.testBit j = true := by
  induction n generalizing p with
  | zero => exact ⟨0,le_rfl,p,by simp,h⟩
  | succ n ih =>
    change (x ||| (tile s n x <<< s)).testBit p = true at h
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hp,h⟩
    · exact ⟨0,Nat.zero_le _,p,by simp,h⟩
    obtain ⟨i,hi,j,hj,hx⟩ := ih h
    exact ⟨i+1,Nat.succ_le_succ hi,j,by rw [Nat.mul_succ]; omega,hx⟩

def rectMask (B : Exp) (w : ℕ) (b : Exp) : ℕ :=
  let u := w*(B.1+1)
  let v := u*(B.2.1+1)
  let r := v*(B.2.2.1+1)
  let s := r*(B.2.2.2.1+1)
  tile s b.2.2.2.2 (tile r b.2.2.2.1 (tile v b.2.2.1 (tile u b.2.1 (tile w b.1 3))))

private theorem rect_support {B b : Exp} {w p : ℕ} (h : (rectMask B w b).testBit p = true) :
    ∃ e ≤ b, ∃ j < 2, p = w*index B e + j := by
  unfold rectMask at h
  obtain ⟨u, hu, p₁, rfl, h1⟩ := tile_support h
  obtain ⟨v, hv, p₂, rfl, h2⟩ := tile_support h1
  obtain ⟨r, hr, p₃, rfl, h3⟩ := tile_support h2
  obtain ⟨s, hs, p₄, rfl, h4⟩ := tile_support h3
  obtain ⟨a, ha, j, rfl, h5⟩ := tile_support h4
  have hj : j < 2 := by
    by_contra! h'
    have hlt : 3 < 2^j := lt_of_lt_of_le (show 3 < (2:ℕ)^2 by decide)
      (Nat.pow_le_pow_right (by decide) h')
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hlt).symm.trans h5)
  refine ⟨(a,s,r,v,u), ⟨ha,hs,hr,hv,hu⟩, j, hj, ?_⟩
  simp only [index]
  ring

private theorem digit_support {B b : Exp} {w x : ℕ} (hw : 2 ≤ w)
    (hm : x &&& rectMask B w b = x) (i : ℕ) :
    let d := x / (2^w)^i % 2^w
    d < 4 ∧ (d ≠ 0 → ∃ e ≤ b, index B e = i) := by
  let d := x / (2^w)^i % 2^w
  have hd (j : ℕ) (hj : d.testBit j = true) :
      j < 2 ∧ ∃ e ≤ b, index B e = i := by
    simp only [d,← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hh := congrArg (fun n : ℕ => n.testBit (w*i+j)) hm
    simp only [Nat.testBit_and, hj.2, Bool.true_and] at hh
    obtain ⟨e,he,t,ht,eq⟩ := rect_support hh
    have ht' : t < w := by omega
    have hm' := congrArg (· % w) eq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj.1, Nat.mod_eq_of_lt ht'] at hm'
    have hm'' := congrArg (· / w) eq
    simp only [Nat.mul_add_div (show 0 < w by omega), Nat.div_eq_of_lt hj.1,
      Nat.div_eq_of_lt ht', add_zero] at hm''
    exact ⟨by omega, e, he, hm''.symm⟩
  constructor
  · have he : d = d % 2^2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow d 2 j]
      cases h : d.testBit j with
      | false => simp
      | true => simp [(hd j h).1]
    exact he.trans_lt (Nat.mod_lt _ (by decide))
  · intro hne
    by_contra hn
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : d.testBit j = true
    · exact False.elim (hn (hd j h).2)
    · simpa [d] using h

def support (B : Exp) (w n : ℕ) (s : Summary) : Bool :=
  Nat.ble 2 w && Nat.blt (3 * 2^n) (2^w - 1) &&
  Nat.beq (s.bits >>> (w * 2^n)) 0 &&
  Nat.beq (s.bits &&& rectMask B w s.bounds) s.bits &&
  Nat.ble (s.bits % (2^w - 1)) s.mass

private theorem digits {z x n : ℕ} (hz : 0 < z) (hx : x < z^n)
    {B b : Exp} {k : ℕ} (h : ∀ i < n, x / z^i % z < 4 ∧
      (x / z^i % z ≠ 0 → ∃ e ≤ b, index B e = k+i)) :
    ∃ u : Chain, (poly B u).eval z = x * z^k ∧ (poly B u).eval 1 ≤ 3*n ∧ Covers b u := by
  induction n generalizing k x with
  | zero =>
    have he : x = 0 := by simpa using hx
    exact ⟨[],by simp [poly,he],by simp [poly],by simp [Covers]⟩
  | succ n ih =>
    have hd : x / z < z^n := (Nat.div_lt_iff_lt_mul hz).mpr (by rwa [← pow_succ])
    have hs (i : ℕ) (hi : i < n) : x / z / z^i % z < 4 ∧
        (x / z / z^i % z ≠ 0 → ∃ e ≤ b, index B e = k+1+i) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show k+1+i = k+(i+1) by omega]
      exact h _ (Nat.succ_lt_succ hi)
    obtain ⟨u,he,hm,hv⟩ := ih hd hs
    have h₀ := h 0 (Nat.succ_pos _)
    simp only [pow_zero,Nat.div_one,add_zero] at h₀
    have hh : x%z*z^k + (x/z)*z^(k+1) = x*z^k := by
      conv => rhs; lhs; rw [← Nat.mod_add_div x z]
      ring
    by_cases hk : x%z = 0
    · exact ⟨u,he.trans (by simpa [hk] using hh),by omega,hv⟩
    obtain ⟨e,he',hek⟩ := h₀.2 hk
    refine ⟨(e,x%z)::u, ?_, ?_, ?_⟩
    · change (monomial (index B e) (x%z) + poly B u).eval z = _
      rw [eval_add, eval_monomial, he, hek]
      exact hh
    · change (monomial (index B e) (x%z) + poly B u).eval 1 ≤ _
      rw [eval_add, eval_monomial, one_pow, mul_one]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact he'
      · exact hv _ ht

private theorem eval_mod {z : ℕ} (hz : 1 ≤ z) (B : Exp) (u : Chain) :
    (poly B u).eval z ≡ (poly B u).eval 1 [MOD z-1] := by
  have h : z ≡ 1 [MOD z-1] := by
    change z % (z-1) = 1 % (z-1)
    exact (congrArg (· % (z-1)) (show z = 1 + (z-1) * 1 by omega)).trans
      (Nat.add_mul_mod_self_left _ _ _)
  induction u with
  | nil => simp [poly,Nat.ModEq]
  | cons t u ih =>
    change (monomial (index B t.1) t.2 + poly B u).eval z ≡
      (monomial (index B t.1) t.2 + poly B u).eval 1 [MOD z-1]
    rw [eval_add, eval_add, eval_monomial, eval_monomial]
    exact ((Nat.ModEq.refl t.2).mul (h.pow _)).add ih

theorem witness {B : Exp} {w n : ℕ} {s : Summary} (h : support B w n s = true) :
    ∃ u : Chain, Correct B w s u := by
  simp only [support, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
    Nat.shiftRight_eq_div_pow] at h
  obtain ⟨⟨⟨⟨hw,hb⟩,hd⟩,hm⟩,hs⟩ := h
  have hx : s.bits < (2^w)^(2^n) := by
    rw [← pow_mul, ← Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    exact hd
  have ht (i : ℕ) (_ : i < 2^n) : s.bits / (2^w)^i % 2^w < 4 ∧
      (s.bits / (2^w)^i % 2^w ≠ 0 → ∃ e ≤ s.bounds, index B e = 0+i) := by
    rw [zero_add]
    exact digit_support hw hm i
  obtain ⟨u,he,hu,hv⟩ := digits (Nat.two_pow_pos _) hx ht
  rw [pow_zero,mul_one] at he
  refine ⟨u,he,?_,hv⟩
  have hr := (eval_mod (Nat.two_pow_pos w) B u).symm
  unfold Nat.ModEq at hr
  rw [he, Nat.mod_eq_of_lt (lt_of_le_of_lt hu hb)] at hr
  exact hr.le.trans hs

end Turns.Reversal.Poles.Rad.Fast
