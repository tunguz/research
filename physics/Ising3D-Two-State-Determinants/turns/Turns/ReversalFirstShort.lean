import Turns.ReversalFirstBound
import Turns.ReversalSharedHom

/-!
# Smaller radix for the first few shared-eigenvalue tables

Use a product ring to carry a second specialization alongside the
polynomial. This reuses the same transition bounds as the full-range
argument. The number of bits and the stride are checked for each selected order.
-/
noncomputable section
namespace Turns.Reversal.Shared.Packing.Short
open Finset
open Ux (Mon)

def radix (w : ℕ) : ℤ := 2^w
def idx (q a e d l : ℕ) := a + q*e + q^2*d + q^3*l

variable {R : Type*} [CommRing R] {q w : ℕ}

def value (q : ℕ) (x r b j : R) (i : ℕ) :=
  x^(i%q) * r^(i/q%q) * b^(i/q/q%q) * j^(i/q/q/q)

theorem idx_lt {a e k l : ℕ} (ha : a < q) (he : e < q) (hk : k < q) (hl : l < q) :
    idx q a e k l < q^4 := by
  have hb (n m : ℕ) (hn : n < q) (hm : m < q^2) : n + q*m < q^3 := by
    calc
      _ < q*(m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ q*q^2 := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  have hk' : k + q*l < q^2 := by
    calc
      _ < q*(l+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ q*q := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  calc
    _ = a + q*(e+q*(k+q*l)) := by unfold idx; ring
    _ < q*((e+q*(k+q*l))+1) := by rw [Nat.mul_add q _ 1, Nat.mul_one]; omega
    _ ≤ q*q^3 := Nat.mul_le_mul_left _ (hb e _ he hk')
    _ = _ := by ring

theorem value_idx (x r b j : R) {a e k l : ℕ} (ha : a < q) (he : e < q) (hk : k < q) :
    value q x r b j (idx q a e k l) = x^a * r^e * b^k * j^l := by
  have hq : 0 < q := by omega
  rw [value, show idx q a e k l = a + q*(e+q*(k+q*l)) by unfold idx; ring]
  simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt he, Nat.div_eq_of_lt hk,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hk, zero_add]

variable {x r b j u : ℤ × R} {d C p : ℤ}

private def coeff (a : ℤ) (i : ℕ) := fun j : ℕ => if j = i then a else 0

lemma expansion (h : Good x r b j d C p u) (hd : d < q)
    (hx : x.1 = radix w) (hr : r.1 = radix w ^ q)
    (hb : b.1 = radix w ^ (q^2)) (hj : j.1 = radix w ^ (q^3)) :
    ∃ f : ℕ → ℤ, (∀ i, |f i| ≤ C) ∧
      u.1 = ∑ i ∈ range (q^4), f i * radix w ^i ∧
      u.2 = ∑ i ∈ range (q^4), (f i : R) * value q x.2 r.2 b.2 j.2 i := by
  induction h with
  | zero _ h => exact ⟨fun _ => 0, by simp [h]⟩
  | mono a e k l t ha he hk hl ht =>
    have h0 := (abs_nonneg _).trans ht
    have H : idx q a e k l ∈ range (q^4) := by
      rw [mem_range]
      exact idx_lt (by omega) (by omega) (by omega) (by omega)
    have E := value_idx x.2 r.2 b.2 j.2 (a:=a) (e:=e) (k:=k) (l:=l) (q:=q)
      (by omega) (by omega) (by omega)
    refine ⟨coeff t (idx q a e k l), ?_, ?_, ?_⟩
    · intro i
      unfold coeff
      split <;> simp [h0, ht]
    · simp [coeff, ite_mul, H, hx, hr, hb, hj]
      rw [idx, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
      exact Or.inl rfl
    · simp [coeff, apply_ite, ite_mul, H, E]
  | add _ _ ih jh =>
    obtain ⟨f,hf,hp,hu⟩ := ih
    obtain ⟨g,hg,hq₂,hv⟩ := jh
    refine ⟨f+g, fun i => (abs_add_le _ _).trans (add_le_add (hf i) (hg i)), ?_, ?_⟩ <;>
      simp [hp,hu,hq₂,hv,add_mul, sum_add_distrib]

private lemma extract {w : ℕ} (f : ℕ → ℤ) (m : ℕ) (hf : ∀ i, |f i| < radix w)
    (he : ∑ i ∈ range m, f i * radix w ^i = 0) : ∀ i < m, f i = 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ'] at he
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one] at he
    have h : radix w ∣ f 0 := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have h0 : f 0 = 0 := by
      by_contra hne
      have := Int.le_of_dvd (abs_pos.mpr hne) (show radix w ∣ |f 0| by
                                               rcases abs_choice (f 0) with h1|h1
                                               · rwa [h1]
                                               · rwa [h1,dvd_neg])
      exact (not_le.mpr (hf 0)) this
    rw [h0, add_zero] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf (i+1))
      ((mul_eq_zero.mp he).resolve_right (by unfold radix; positivity))
    rintro (_|i) hi
    · exact h0
    · exact hh i (by omega)

theorem exact_zero (h : Good x r b j d C p u) (hd : d < q) (hc : C < radix w)
    (hx : x.1 = radix w) (hr : r.1 = radix w ^ q)
    (hb : b.1 = radix w ^ (q^2)) (hj : j.1 = radix w ^ (q^3))
    (he : u.1 = 0) : u.2 = 0 := by
  obtain ⟨f,hf,hp,hu⟩ := expansion h hd hx hr hb hj
  have hz := extract f (q^4) (fun i => (hf i).trans_lt hc) (hp.symm.trans he)
  rw [hu]
  apply sum_eq_zero
  intro i hi
  simp [hz _ (mem_range.mp hi)]


end Turns.Reversal.Shared.Packing.Short
