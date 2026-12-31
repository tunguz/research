import Mathlib.Algebra.Order.Ring.Abs
import Turns.ReversalMixedWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Signed Kronecker substitution with three variables. -/
namespace Turns.ReversalMixed.Walks
open Finset

def base : ℤ := 2^192
def code (a b c : ℕ) := a + 15*b + 225*c

variable {R : Type*} [CommRing R]

def ev (x y z : R) (i : ℕ) := x^(i%15) * y^(i/15%15) * z^(i/225)

/-- An expression with bounded sum of absolute coefficients, specialized at
the evaluation point and also at the integer packing point. The net available
degrees can become negative on short words, forcing zero. -/
inductive Good (x y z : R) : ℤ → ℤ → ℤ → R → Prop where
  | zero (d C : ℤ) (h : 0 ≤ C) : Good x y z d C 0 0
  | mono {d C : ℤ} (a b c : ℕ) (t : ℤ) (ha : a ≤ d) (hb : b ≤ d) (hc : 2*(c:ℤ) ≤ d)
      (ht : |t| ≤ C) :
      Good x y z d C (t * base^(code a b c)) ((t : R) * (x^a * y^b * z^c))
  | add {d C D p q : ℤ} {u v : R} : Good x y z d C p u → Good x y z d D q v →
      Good x y z d (C+D) (p+q) (u+v)

namespace Good
variable {x y z u v : R} {C D d e p q : ℤ}

lemma nonneg (h : Good x y z d C p u) : 0 ≤ C := by
  induction h with
  | zero _ h => exact h
  | mono _ _ _ _ _ _ _ h => exact (abs_nonneg _).trans h
  | add _ _ ih jh => exact add_nonneg ih jh

lemma weaken (h : Good x y z d C p u) (hd : d ≤ e) (hc : C ≤ D) : Good x y z e D p u := by
  have hh : Good x y z e C p u := by
    clear hc
    induction h with
    | zero _ h => exact .zero _ _ h
    | mono _ _ _ _ ha hb hC ht => exact .mono _ _ _ _ (ha.trans hd) (hb.trans hd) (hC.trans hd) ht
    | add _ _ ih jh => exact .add ih jh
  simpa using hh.add (.zero e (D-C) (sub_nonneg.mpr hc))

lemma neg (h : Good x y z d C p u) : Good x y z d C (-p) (-u) := by
  induction h with
  | zero _ h => simp only [neg_zero]; exact .zero _ _ h
  | mono a b c t ha hb hc ht =>
    simpa only [neg_mul, Int.cast_neg] using
      (Good.mono (x := x) (y := y) (z := z) a b c (-t) ha hb hc (by rwa [abs_neg] : |-t| ≤ _))
  | add _ _ ih jh => simpa only [neg_add] using ih.add jh

lemma sub (h : Good x y z d C p u) (k : Good x y z d D q v) :
    Good x y z d (C+D) (p-q) (u-v) := by simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Good x y z d C p u) (k : Good x y z e D q v) :
    Good x y z (d+e) (C*D) (p*q) (u*v) := by
  induction h with
  | zero _ h => rw [zero_mul, zero_mul]; exact .zero _ _ (mul_nonneg h k.nonneg)
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | @mono C a b c t ha hb hc ht =>
    induction k with
    | zero _ h =>
      rw [mul_zero, mul_zero]
      exact .zero _ _ (mul_nonneg ((abs_nonneg _).trans ht) h)
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | @mono D i j l w hi hj hl hw =>
      convert (Good.mono (x := x) (y := y) (z := z) (d := d+e) (C := C*D)
        (a+i) (b+j) (c+l) (t*w) (by omega) (by omega) (by omega)
        (by rw [abs_mul]; exact mul_le_mul ht hw (abs_nonneg _) ((abs_nonneg _).trans ht))) using 1
      · rw [show code (a+i) (b+j) (c+l) = code a b c + code i j l by unfold code; omega, pow_add]
        ring
      · simp only [Int.cast_mul, pow_add]
        ring

private def coeff (a : ℤ) (i : ℕ) := fun j : ℕ => if j = i then a else 0

lemma expansion (h : Good x y z d C p u) (hd : d ≤ 14) :
    ∃ f : ℕ → ℤ, (∀ i, |f i| ≤ C) ∧
      p = ∑ i ∈ range 1800, f i * base^i ∧
      u = ∑ i ∈ range 1800, (f i : R) * ev x y z i := by
  induction h with
  | zero _ h => exact ⟨fun _ => 0, by simp [h]⟩
  | mono a b c t ha hb hc ht =>
    have h0 := (abs_nonneg _).trans ht
    have H : code a b c ∈ range 1800 := by rw [mem_range]; unfold code; omega
    have E : ev x y z (code a b c) = x^a * y^b * z^c := by
      unfold ev code
      congr 2 <;> first | omega | congr 1; omega
    refine ⟨coeff t (code a b c), ?_, ?_, ?_⟩
    · intro i
      unfold coeff
      split <;> simp [h0, ht]
    · simp [coeff, ite_mul, H]
    · simp [coeff, apply_ite, ite_mul, H, E]
  | add _ _ ih jh =>
    obtain ⟨f,hf,hp,hu⟩ := ih
    obtain ⟨g,hg,hq,hv⟩ := jh
    refine ⟨f+g, fun i => (abs_add_le _ _).trans (add_le_add (hf i) (hg i)), ?_, ?_⟩ <;>
      simp [hp,hu,hq,hv,add_mul, sum_add_distrib]

private lemma extract (f : ℕ → ℤ) (m : ℕ) (hf : ∀ i, |f i| < base)
    (he : ∑ i ∈ range m, f i * base^i = 0) : ∀ i < m, f i = 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ'] at he
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one] at he
    have h : base ∣ f 0 := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have h0 : f 0 = 0 := by
      by_contra hne
      have := Int.le_of_dvd (abs_pos.mpr hne) (show base ∣ |f 0| by
                                               rcases abs_choice (f 0) with h1|h1
                                               · rwa [h1]
                                               · rwa [h1,dvd_neg])
      exact (not_le.mpr (hf 0)) this
    rw [h0, add_zero] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf (i+1))
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rintro (_|i) hi
    · exact h0
    · exact hh i (by omega)

theorem exact_zero (h : Good x y z d C p u) (hd : d ≤ 14) (hc : C < base)
    (he : p = 0) : u = 0 := by
  obtain ⟨f,hf,hp,hu⟩ := h.expansion hd
  have hz := extract f 1800 (fun i => (hf i).trans_lt hc) (hp.symm.trans he)
  rw [hu]
  apply sum_eq_zero
  intro i hi
  simp [hz _ (mem_range.mp hi)]

end Good
end Turns.ReversalMixed.Walks
