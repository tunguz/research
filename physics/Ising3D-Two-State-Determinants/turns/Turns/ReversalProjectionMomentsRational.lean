import Turns.ReversalProjectionMomentsSeries

/-!
# Clearing all projected denominators

Suppose Q⁽ᵈ⁾ P is polynomial in Y, where Q is a polynomial with
nonnegative phase exponents. Replace Q by its scalar specialization D.
Only finitely many powers of the error D−Q can survive projection,
uniformly in Y-degree. No denominator is required to be square-free.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries RepeatDegree
open scoped Polynomial

variable {R : Type*} [CommRing R]

def Poly (f : R⟦X⟧) : Prop := ∃ n, Upper n f

namespace Poly
variable {f g : R⟦X⟧}
theorem zero : Poly (0 : R⟦X⟧) := ⟨0, Upper.zero⟩
theorem one : Poly (1 : R⟦X⟧) := ⟨0, Upper.one⟩
theorem X : Poly (PowerSeries.X : R⟦X⟧) := ⟨1, Upper.x⟩
theorem const (c : R) : Poly (C c) := ⟨0, Upper.const c⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (f*g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,ha.mul hb⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨max a b,(ha.mono (le_max_left ..)).add (hb.mono (le_max_right ..))⟩

theorem neg (hf : Poly f) : Poly (-f) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,ha.neg⟩

theorem sub (hf : Poly f) (hg : Poly g) : Poly (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (hf : Poly f) (n : ℕ) : Poly (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem coe (P : R[X]) : Poly (P : R⟦X⟧) := by
  refine ⟨P.natDegree, fun j hj => ?_⟩
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hj]

theorem map {S : Type*} [CommRing S] (φ : R →+* S) (hf : Poly f) :
    Poly (PowerSeries.map φ f) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,ha.map φ⟩

theorem polynomial (hf : Poly f) : ∃ p : R[X], f = (p : R⟦X⟧) := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨trunc (n+1) f, ?_⟩
  ext1 j
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact hn _ (by omega)

theorem output {P : PS R} (m r : ℕ) (h : Poly P) : Poly (Pole.output m r P) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,output_upper hn⟩

end Poly

variable {m r n : ℕ} {P Q D : PS R}

private theorem cleared (s k d : ℕ)
    (hk : 3 * max (2*r) n + d < k+s)
    (hP : Bound n P) (hQ : Bound 0 Q) (hq : Poly Q) (hd : Poly D)
    (hl : Local m (D-Q)) (h : Poly (P*Q^d)) :
    Poly (output m r (P * (D-Q)^k * D^s)) := by
  induction s generalizing P d k with
  | zero =>
    rw [pow_zero, mul_one, output_nil k (by omega : 3 * max (2*r) n < k) hP hl]
    exact Poly.zero
  | succ s ih =>
    cases d with
    | zero =>
      rw [pow_zero,mul_one] at h
      exact Poly.output _ _ ((h.mul ((hd.sub hq).pow k)).mul (hd.pow _))
    | succ d =>
      have h₁ := ih k d (by omega) (hP.mul hQ)
        (by rwa [mul_assoc, ← pow_succ'])
      have h₂ := ih (k+1) (d+1) (by omega) hP h
      rw [show P * (D-Q)^k * D^(s+1) =
          P*Q*(D-Q)^k*D^s + P*(D-Q)^(k+1)*D^s by ring, output_add]
      exact h₁.add h₂

/-- A polynomial denominator at V = (0,...,0,1,...,1) clears every
coefficient of the projected Y-series at once. -/
theorem regular (D : R[X]) (d : ℕ)
    (hP : Bound n P) (hQ : Bound 0 Q) (hq : Poly Q)
    (hl : Local m (PowerSeries.map (scalar R) (D : R⟦X⟧) - Q))
    (h : Poly (P*Q^d)) :
    Decay.Regular (D^(3 * max (2*r) n + d + 1)) (output m r P) := by
  have hp := cleared (3 * max (2*r) n + d + 1) 0 d
    (by omega : 3 * max (2*r) n + d < 0+(3 * max (2*r) n + d + 1)) hP hQ hq
    ((Poly.coe D).map _) hl h
  rw [pow_zero, mul_one, ← map_pow, output_scalar, ← Polynomial.coe_pow] at hp
  exact hp.polynomial

end Turns.Reversal.ProjectionMoments.Pole
