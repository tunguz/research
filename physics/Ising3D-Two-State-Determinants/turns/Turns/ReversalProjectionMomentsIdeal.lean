import Turns.ReversalProjectionMomentsWindows

/-!
# Nilpotence of the local ideal under truncated phase projection

Here the ideal is taken in the ordinary (nonnegative-exponent) phase
subring. Its coefficients must have no negative degree. The factor that
multiplies its powers is allowed poles of any fixed total degree.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole

open PowerSeries
variable {R : Type*} [CommRing R]

def localVar (R : Type*) [CommRing R] (m : ℕ) (i : Fin 3) : Phases R :=
  step i (point R m i)

theorem bounded_sub {P Q : Phases R} {n : ℕ} (hP : Bounded P n) (hQ : Bounded Q n) :
    Bounded (P-Q) n := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem bounded_local (R : Type*) [CommRing R] (m : ℕ) (i : Fin 3) : Bounded (localVar R m i) 0 :=
  bounded_sub (vc _) (cc _)

theorem bounded_pow {P : Phases R} (h : Bounded P 0) (k : ℕ) : Bounded (P^k) 0 := by
  simpa using h.pow k

def Centered (m : ℕ) (Q : Phases R) : Prop :=
  ∃ A B C : Phases R, Bounded A 0 ∧ Bounded B 0 ∧ Bounded C 0 ∧
    Q = A*localVar R m 0 + B*localVar R m 1 + C*localVar R m 2

namespace Centered
variable {m : ℕ} {P Q : Phases R}

theorem bounded (h : Centered m Q) : Bounded Q 0 := by
  obtain ⟨A,B,C,ha,hb,hc,rfl⟩ := h
  exact ((ha.mul (bounded_local _ _ _)).add (hb.mul (bounded_local _ _ _))).add
    (hc.mul (bounded_local _ _ _))

theorem zero : Centered m (0 : Phases R) :=
  ⟨0,0,0,bounded_zero,bounded_zero,bounded_zero,by simp⟩

theorem var (j : Fin 3) : Centered m (localVar R m j) := by
  fin_cases j
  · exact ⟨1,0,0,bounded_one,bounded_zero,bounded_zero,by simp⟩
  · exact ⟨0,1,0,bounded_zero,bounded_one,bounded_zero,by simp⟩
  · exact ⟨0,0,1,bounded_zero,bounded_zero,bounded_one,by simp⟩

theorem add (hp : Centered m P) (hq : Centered m Q) : Centered m (P+Q) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  obtain ⟨d,e,f,hd,he,hf,rfl⟩ := hq
  exact ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩

theorem neg (hp : Centered m P) : Centered m (-P) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  exact ⟨-a,-b,-c,ha.neg,hb.neg,hc.neg,by ring⟩

theorem sub (hp : Centered m P) (hq : Centered m Q) : Centered m (P-Q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Centered m P) (hq : Bounded Q 0) : Centered m (P*Q) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  exact ⟨a*Q,b*Q,c*Q,ha.mul hq,hb.mul hq,hc.mul hq,by ring⟩

end Centered

theorem shift_window (m r n k a b c : ℕ) (hk : 3 * max (2*r) n < k+a+b+c)
    (P Q : Phases R⟦X⟧) (hP : Bounded P n) (hQ : Centered m Q) :
    (X : R⟦X⟧)^(r+1) ∣ T (channel R m 0) (channel R m 1) (channel R m 2)
      (P * Q^k * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^c) := by
  induction k generalizing a b c P with
  | zero =>
    rw [pow_zero, mul_one]
    rcases show max (2*r) n < a ∨ max (2*r) n < b ∨ max (2*r) n < c by omega with ha|hb|hc
    · rw [mul_right_comm P, mul_right_comm (_ * _ ^ b)]
      exact partial_window m 0 a r n ha _ ((hP.mul (bounded_pow (bounded_local _ m 1) b)).mul
        (bounded_pow (bounded_local _ m 2) c))
    · rw [mul_right_comm (_ * _ ^ a)]
      exact partial_window m 1 b r n hb _ ((hP.mul (bounded_pow (bounded_local _ m 0) a)).mul
        (bounded_pow (bounded_local _ m 2) c))
    · exact partial_window m 2 c r n hc _ ((hP.mul (bounded_pow (bounded_local _ m 0) a)).mul
        (bounded_pow (bounded_local _ m 1) b))
  | succ k ih =>
    obtain ⟨A,B,C,ha,hb,hc,he⟩ := hQ
    have hh :
        P * Q^(k+1) * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^c =
        P*A * Q^k * localVar _ m 0^(a+1) * localVar _ m 1^b * localVar _ m 2^c +
        P*B * Q^k * localVar _ m 0^a * localVar _ m 1^(b+1) * localVar _ m 2^c +
        P*C * Q^k * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^(c+1) := by
      rw [pow_succ Q]
      linear_combination P*Q^k * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^c * he
    rw [hh, map_add, map_add]
    exact dvd_add (dvd_add (ih (a+1) b c (by omega) _ (hP.mul ha))
      (ih a (b+1) c (by omega) _ (hP.mul hb))) (ih a b (c+1) (by omega) _ (hP.mul hc))

theorem centered_window (m r n k : ℕ) (hk : 3 * max (2*r) n < k)
    (P Q : Phases R⟦X⟧) (hP : Bounded P n) (hQ : Centered m Q) :
    (X : R⟦X⟧)^(r+1) ∣ active (omegaSeries R) (xi R) (P * Q^k) m := by
  have h := shift_window m r n k 0 0 0 hk P Q hP hQ
  simp only [pow_zero, mul_one] at h
  exact h

end Turns.Reversal.ProjectionMoments.Pole
