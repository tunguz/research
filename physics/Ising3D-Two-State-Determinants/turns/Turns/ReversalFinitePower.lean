import Turns.ReversalFiniteTarget

/-! # Sparse shifts for the eliminated order-six coordinate

Compute a short expansion using the ternary digits of the exponent.
Frobenius triples all exponents and fixes the ground-field coefficients.
-/

namespace Turns.Reversal.Conv
open MvPolynomial

abbrev Shift := ℕ × ℕ × ℕ × ℕ

noncomputable def denote (t : Shift) : Poly :=
  (t.2.2.2 : Poly) * X 3 ^ (2*t.1) * X 2 ^ t.2.1 * X 7 ^ t.2.2.1

private def triple (t : Shift) : Shift :=
  (3*t.1, 3*t.2.1, 3*t.2.2.1, t.2.2.2)

private def combine (u v : Shift) : Shift :=
  (u.1+v.1, u.2.1+v.2.1, u.2.2.1+v.2.2.1, (u.2.2.2*v.2.2.2)%3)

private def digit (c r : ℕ) : List Shift :=
  if r = 0 then [(0,0,0,1)]
  else if r = 1 then
    [(1,0,0,1), (0,1,0,1)] ++ (if c = 0 then [] else [(0,0,1,c)])
  else
    [(2,0,0,1), (1,1,0,2), (0,2,0,1)] ++
      (if c = 0 then [] else [(1,0,1,(2*c)%3),(0,1,1,(2*c)%3),(0,0,2,(c*c)%3)])

private def expansion (c : ℕ) : ℕ → ℕ → List Shift
  | 0, _ => [(0,0,0,1)]
  | n+1, i =>
    if i = 0 then [(0,0,0,1)] else
    (expansion c n (i/3)).flatMap fun u => (digit c (i%3)).map (combine (triple u))

def terms (q : ℤ) (i : ℕ) : List Shift := expansion ((-q)%3).toNat i i

private theorem digit_degree (c r : ℕ) (hr : r < 3) (t : Shift) (ht : t ∈ digit c r) :
    t.1 + t.2.1 + t.2.2.1 = r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> by_cases hc : c = 0 <;>
    simp [digit,hc] at ht <;> rcases ht with (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

private theorem expansion_degree (c n i : ℕ) (hi : i ≤ n) (t : Shift)
    (ht : t ∈ expansion c n i) : t.1 + t.2.1 + t.2.2.1 = i := by
  induction n generalizing t i with
  | zero =>
    have : i = 0 := by omega
    simp only [expansion, List.mem_singleton] at ht
    subst i t
    rfl
  | succ n ih =>
    rw [expansion] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst t i
      rfl
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have h₁ := ih (i/3) (by omega) u hu
    have h₂ := digit_degree c _ (Nat.mod_lt i (by decide : 0 < 3)) v hv
    simp only [combine, triple]
    omega

theorem terms_degree (q : ℤ) {i : ℕ} {t : Shift} (ht : t ∈ terms q i) :
    t.1 + t.2.1 + t.2.2.1 = i :=
  expansion_degree _ _ _ le_rfl t ht

private theorem cast_mod3 (n : ℕ) : ((n%3 : ℕ) : Poly) = (n : Poly) := by
  have h := congrArg (fun k : ℕ => (k : Poly)) (Nat.mod_add_div n 3)
  have h₃ : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  simpa [h₃] using h

private theorem cast_cube (n : ℕ) : (n : Poly)^3 = (n : Poly) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_pow_char _ _ 3,ih,one_pow]

private theorem denote_triple (t : Shift) : denote (triple t) = denote t ^ 3 := by
  simp only [denote, triple, mul_pow, cast_cube, ← pow_mul]
  ring

private theorem denote_combine (u v : Shift) : denote (combine u v) = denote u * denote v := by
  simp only [denote, combine, cast_mod3, Nat.cast_mul, mul_add, pow_add]
  ring

private theorem digit_value (c r : ℕ) (hr : r < 3) :
    ((digit c r).map denote).sum = (X 3^2 + X 2 + (c : Poly) * X 7)^r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> by_cases hc : c = 0 <;>
    simp [digit, hc, denote, cast_mod3] <;> ring

private theorem combine_sum (u : Shift) (l : List Shift) :
    ((l.map (combine u)).map denote).sum = denote u * (l.map denote).sum := by
  induction l with
  | nil => simp
  | cons v l ih => rw [List.map_cons,List.map_cons,List.sum_cons,denote_combine,
      ih,List.map_cons,List.sum_cons,mul_add]

private theorem expand_sum (a b : List Shift) :
    ((a.flatMap fun u => b.map (combine (triple u))).map denote).sum =
      (a.map denote).sum ^ 3 * (b.map denote).sum := by
  induction a with
  | nil => simp
  | cons u a ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, combine_sum, denote_triple,
      ih, List.map_cons, List.sum_cons, add_pow_char _ _ 3, add_mul]

private theorem expansion_value (c n i : ℕ) (hi : i ≤ n) :
    ((expansion c n i).map denote).sum = (X 3^2 + X 2 + (c : Poly) * X 7)^i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    simp [expansion,this,denote]
  | succ n ih =>
    rw [expansion]
    split
    · subst i
      simp [denote]
    rw [expand_sum, ih _ (by omega), digit_value _ _ (Nat.mod_lt i (by decide : 0 < 3)),
      ← pow_mul, ← pow_add, show i/3*3 + i%3 = i by omega]

theorem terms_value (q : ℤ) (i : ℕ) :
    ((terms q i).map denote).sum = (Poles.substitute q 7) ^ i := by
  have hq : (((-q % 3).toNat : ℕ) : Poly) = - C (q : ZMod 3) := by
    have h₃ : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -q%3), Int.emod_def,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h₃, zero_mul, sub_zero, Int.cast_neg, map_intCast]
  rw [terms, expansion_value _ _ _ le_rfl, hq, neg_mul, ← sub_eq_add_neg]
  rfl

end Turns.Reversal.Conv
