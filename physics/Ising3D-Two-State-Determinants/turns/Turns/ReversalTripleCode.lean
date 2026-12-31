import Turns.ReversalTripleRun
import Mathlib.Algebra.Order.Ring.Int

/-!
# Rigorous Kronecker substitution for the repeated-root residual moment calculation

Coefficient digits have 72 bits. The index i encodes x, U, V exponents by
i = a + 14 b + 196 c. On the support a + b + 2c ≤ 13 there are no carries
between exponents. Signed digits are bounded in absolute value by 2⁷⁰.
-/

namespace Turns.ReversalTriple.Exact

private def strip (p : ℤ) : ℕ → ℤ
  | 0 => p
  | k+1 => (strip p k + 2^71) / radix

/-- The balanced base-`2^72` digit at position `k`, counting from zero. -/
def digit (p : ℤ) (k : ℕ) : ℤ := (strip p k + 2^71) % radix - 2^71

private theorem strip_succ (p : ℤ) (k : ℕ) :
    strip p (k+1) = strip ((p + 2^71) / radix) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [strip, ih, strip]

theorem digit_sum (f : ℕ → ℤ) (m k : ℕ) (hb : ∀ i, |f i| ≤ (2 : ℤ)^70)
    (hs : ∀ i, m < i → f i = 0) :
    digit (∑ i ∈ Finset.range (m+1), f i * radix^i) k = f k := by
  have step (g : ℕ → ℤ) (h : ∀ i, m < i → g i = 0) :
      (∑ i ∈ Finset.range (m+1), g i * radix^i) + 2^71 =
        g 0 + 2^71 + (∑ i ∈ Finset.range (m+1), g (i+1) * radix^i) * radix := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, h (m+1) (by omega)]
    simp only [zero_mul, add_zero, pow_zero, mul_one, pow_succ, Finset.sum_mul, mul_assoc]
    rw [add_assoc, add_comm]
  have bound (z : ℤ) (h : |z| ≤ (2 : ℤ)^70) :
      0 ≤ z + 2^71 ∧ z + 2^71 < radix := by
    have := abs_le.mp h
    have h₁ : (2 : ℤ)^70 ≤ 2^71 := by decide
    have h₂ : (2 : ℤ)^70 + 2^71 < radix := by decide
    omega
  induction k generalizing f with
  | zero =>
    obtain ⟨hl, hu⟩ := bound _ (hb 0)
    rw [digit, strip, step f hs, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hl hu,
      add_sub_cancel_right]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := bound _ (hb 0)
    rw [digit, strip_succ, step f hs, Int.add_mul_ediv_right _ _ (by decide),
      Int.ediv_eq_zero_of_lt hl hu, zero_add]
    exact ih (fun i => f (i+1)) (fun i => hb (i+1)) (fun i hi => hs (i+1) (by omega))

open Finset

def degree (i : ℕ) := i%14 + (i/14%14) + 2 * (i/196)
def shift (j : ℕ) (f : ℕ → ℤ) (i : ℕ) := if j ≤ i then f (i-j) else 0

variable {K : Type*} [CommRing K] {x U V : K}

def weight (x U V : K) (i : ℕ) := x^(i%14) * U^(i/14%14) * V^(i/196)

def Valid (x U V : K) (n : ℕ) (C k : ℤ) (a : K) : Prop :=
  ∃ f : ℕ → ℤ,
    (∀ i, |f i| ≤ C) ∧
    (∀ i, n < degree i → f i = 0) ∧
    k = ∑ i ∈ range 1372, f i * radix^i ∧
    a = ∑ i ∈ range 1372, (f i : K) * weight x U V i

namespace Valid

variable {n : ℕ} {C D k l : ℤ} {a b : K}

theorem unique (h : Valid x U V n C k a) (g : Valid x U V n D k b)
    (hn : n ≤ 13) (hc : C ≤ 2^70) (hd : D ≤ 2^70) : a = b := by
  obtain ⟨f,hf,sf,kf,af⟩ := h
  obtain ⟨g,hg,sg,kg,ag⟩ := g
  have he : f = g := by
    ext i
    have fe := digit_sum f 1371 i (fun j => (hf j).trans hc)
      (fun j hj => sf j (by unfold degree; omega))
    have ge := digit_sum g 1371 i (fun j => (hg j).trans hd)
      (fun j hj => sg j (by unfold degree; omega))
    rw [← fe, ← ge, show 1371 + 1 = 1372 by decide, ← kf, ← kg]
  rw [af,ag,he]

theorem zero (x U V : K) (n : ℕ) (h : 0 ≤ C) : Valid x U V n C 0 0 :=
  ⟨fun _ => 0, by simp [h]⟩

theorem mono (x U V : K) (n i : ℕ) (hi : degree i ≤ n) (hb : i < 1372) (c : ℤ) :
    Valid x U V n |c| (c * radix^i) ((c : K) * weight x U V i) := by
  refine ⟨fun j => if i = j then c else 0, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only; split <;> simp
  · intro j hj
    dsimp only; split <;> first | rfl | subst j; omega
  · simp [ite_mul, hb]
  · simp [ite_mul, hb]

theorem one (x U V : K) (n : ℕ) : Valid x U V n 1 1 1 := by
  simpa [weight] using mono x U V n 0 (by simp [degree]) (by decide) 1

theorem enlarge {m : ℕ} (h : Valid x U V n C k a) (hn : n ≤ m) (hc : C ≤ D) :
    Valid x U V m D k a := by
  obtain ⟨f,hf,sf,ek,ea⟩ := h
  exact ⟨f, fun i => (hf i).trans hc, fun i hi => sf i (by omega), ek, ea⟩

theorem add (h : Valid x U V n C k a) (g : Valid x U V n D l b) :
    Valid x U V n (C+D) (k+l) (a+b) := by
  obtain ⟨f,hf,sf,ek,ea⟩ := h
  obtain ⟨g,hg,sg,el,eb⟩ := g
  exact ⟨fun i => f i + g i, fun i => (abs_add_le _ _).trans (add_le_add (hf i) (hg i)),
    fun i hi => by simp [sf i hi, sg i hi],
    by simp [ek,el,add_mul,sum_add_distrib], by simp [ea,eb,add_mul,sum_add_distrib]⟩

theorem neg (h : Valid x U V n C k a) : Valid x U V n C (-k) (-a) := by
  obtain ⟨f,hf,sf,ek,ea⟩ := h
  exact ⟨fun i => -f i, by simpa, fun i hi => by simp [sf i hi],
    by simp [ek,sum_neg_distrib], by simp [ea,sum_neg_distrib]⟩

theorem sub (h : Valid x U V n C k a) (g : Valid x U V n D l b) :
    Valid x U V n (C+D) (k-l) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem scalar (h : Valid x U V n C k a) (d : ℤ) :
    Valid x U V n (|d| * C) (d*k) ((d : K)*a) := by
  obtain ⟨f,hf,sf,ek,ea⟩ := h
  refine ⟨fun i => d * f i, fun i => ?_, fun i hi => by simp [sf i hi],
    by simp [ek,mul_sum,mul_assoc], by simp [ea,mul_sum,mul_assoc]⟩
  dsimp only; rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg d)

theorem twice (h : Valid x U V n C k a) : Valid x U V n (2*C) (2*k) (2*a) := by
  simpa [two_mul] using h.add h

private theorem shift_sum {R : Type*} [CommRing R] (w : ℕ → R) (f : ℕ → ℤ)
    (hf : ∀ i, n < degree i → f i = 0) (r : ℕ) (hr : r ≤ 196)
    (hbound : ∀ i, degree i ≤ n → i+r < 1372)
    (t : R) (ht : ∀ i, degree i ≤ n → w (r+i) = t * w i) :
    t * (∑ i ∈ range 1372, (f i : R) * w i) =
      ∑ i ∈ range 1372, (shift r f i : R) * w i := by
  conv_rhs => rw [show 1372 = r+(1372-r) by omega, sum_range_add]
  rw [sum_eq_zero (s := range r) (by
    intro i hi
    simp [shift, not_le.mpr (mem_range.mp hi)]), zero_add, mul_sum]
  symm
  calc
    _ = ∑ i ∈ range (1372-r), t * ((f i : R) * w i) := by
      apply sum_congr rfl
      intro i _
      simp only [shift, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      by_cases hi : degree i ≤ n
      · rw [ht i hi]
        ring
      · simp [hf i (by omega)]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range] at hi
      have hz := hf i (lt_of_not_ge (fun h => by have := hbound i h; omega))
      simp [hz]

theorem times (h : Valid x U V n C k a) (r m : ℕ)
    (hr : r ≤ 196) (hm : m ≤ 13)
    (hs : ∀ i, degree i ≤ n → degree (r+i) ≤ m) (t : K)
    (ht : ∀ i, degree i ≤ n → weight x U V (r+i) = t * weight x U V i) :
    Valid x U V m C (radix^r*k) (t*a) := by
  obtain ⟨f,hf,sf,ek,ea⟩ := h
  have hb (i : ℕ) (hi : degree i ≤ n) : i+r < 1372 := by
    have := hs i hi
    unfold degree at *
    omega
  refine ⟨shift r f, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold shift
    split
    · exact hf _
    · simpa using (abs_nonneg (f i)).trans (hf i)
  · intro i hi
    unfold shift
    split
    · apply sf
      by_contra! h
      have hh := hs _ h
      rw [Nat.add_sub_of_le (by assumption)] at hh
      omega
    · rfl
  · rw [ek]
    simpa using shift_sum (fun i => radix^i) f sf r hr hb (radix^r) (by intros; rw [pow_add])
  · rw [ea]
    exact shift_sum _ _ sf r hr hb _ ht

theorem mulX (h : Valid x U V n C k a) (hn : n + 1 ≤ 13) :
    Valid x U V (n+1) C (radix*k) (x*a) := by
  have hl (i : ℕ) (hi : degree i ≤ n) :
      (1+i)%14 = i%14+1 ∧ (1+i)/14 = i/14 ∧ (1+i)/196 = i/196 := by
    unfold degree at *
    omega
  rw [← pow_one radix]
  apply h.times 1 _ (by decide) hn
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i hi
    unfold degree at *
    rw [h₁,h₂,h₃]
    omega
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i hi
    unfold weight
    rw [h₁,h₂,h₃,pow_succ]
    ring

theorem mulU (h : Valid x U V n C k a) (hn : n + 1 ≤ 13) :
    Valid x U V (n+1) C (radix^14*k) (U*a) := by
  have hl (i : ℕ) (hi : degree i ≤ n) :
      (14+i)%14 = i%14 ∧ (14+i)/14%14 = i/14%14+1 ∧ (14+i)/196 = i/196 := by
    unfold degree at *
    omega
  apply h.times 14 _ (by decide) hn
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i hi
    unfold degree at *
    rw [h₁,h₂,h₃]
    omega
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i hi
    unfold weight
    rw [h₁,h₂,h₃,pow_succ]
    ring

theorem mulV (h : Valid x U V n C k a) (hn : n + 2 ≤ 13) :
    Valid x U V (n+2) C (radix^196*k) (V*a) := by
  have hl (i : ℕ) :
      (196+i)%14 = i%14 ∧ (196+i)/14%14 = i/14%14 ∧ (196+i)/196 = i/196+1 := by omega
  apply h.times 196 _ (by decide) hn
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hl i
    unfold degree at *
    rw [h₁,h₂,h₃]
    omega
  · intro i _
    obtain ⟨h₁,h₂,h₃⟩ := hl i
    unfold weight
    rw [h₁,h₂,h₃,pow_succ]
    ring

end Valid
end Turns.ReversalTriple.Exact
