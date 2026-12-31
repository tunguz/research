import Turns.ReversalProjectionMomentsSector

/-! # Integrality of the moment part of the Laurent Euler derivative

In each summand r choose(e,r)² is a multiple of e, including negative e.
Convolving the three moment channels transfers their full Euler weight
to the phase coordinates. No logarithm denominator is inverted in the
integral subring.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Finset

variable {K : Type*} [CommRing K]

def sign (m : ℕ) (i : Fin 3) (e : ℤ) : ℤ :=
  if i.val < m then (if e < 0 then -1 else 0) else 1

def weight (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :=
  sign m i e * Ring.choose e r ^ 2

def firstWeight (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :=
  if r = 0 then 0 else sign m i e * Ring.choose (e-1) (r-1) * Ring.choose e r

theorem weight_factor (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :
    (r : ℤ) * weight m i e r = e * firstWeight m i e r := by
  cases r with
  | zero => simp [firstWeight]
  | succ r =>
    have h := Ring.choose_smul_choose e (show 1 ≤ r+1 by omega)
    rw [Nat.choose_one_right, Ring.choose_one_right, Nat.cast_one, nsmul_eq_mul] at h
    rw [weight, firstWeight, ite_eq_right (by omega)]
    linear_combination sign m i e * Ring.choose e (r+1) * h

theorem channel_coeff (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :
    coeff r (channel K m i e) = (weight m i e r : K) := by
  unfold channel weight sign
  split
  · rw [xi_eq]; split <;> simp [omega_coeff]
  · simp [omega_coeff]

variable (S : Subring K) (j : ℕ)

theorem channel_mul (a : Explicit.A K) (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :
    coeff j (coeff r (a * channel K⟦X⟧ m i e)) =
      ∑ k ∈ antidiagonal r, coeff j (coeff k.1 a) * (weight m i e k.2 : K) := by
  rw [coeff_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [channel_coeff, ← map_intCast (C : K →+* K⟦X⟧), coeff_mul_C]

def Safe (a : Explicit.A K) (x : K) : Prop := ∀ k, x * coeff j (coeff k a) ∈ S

def EulerSafe (a : Explicit.A K) : Prop := ∀ k : ℕ, (k:K) * coeff j (coeff k a) ∈ S

variable {S j} {a : Explicit.A K} {x : K} {e : ℤ}

theorem Safe.step (h : Safe S j a x) (m : ℕ) (i : Fin 3) (e : ℤ) :
    Safe S j (a * channel K⟦X⟧ m i e) x := by
  intro k
  rw [channel_mul, mul_sum]
  refine S.sum_mem fun p _ => ?_
  rw [← mul_assoc]
  exact S.mul_mem (h _) (intCast_mem S _)

theorem EulerSafe.step (h : EulerSafe S j a) (he : Safe S j a (e : K))
    (m : ℕ) (i : Fin 3) : EulerSafe S j (a * channel K⟦X⟧ m i e) := by
  intro k
  rw [channel_mul, mul_sum]
  refine S.sum_mem fun p hp => ?_
  have hw := congrArg (fun t : ℤ => (t:K)) (weight_factor m i e p.2)
  simp only [Int.cast_mul, Int.cast_natCast] at hw
  rw [← mem_antidiagonal.mp hp, Nat.cast_add]
  have hsum := S.add_mem (S.mul_mem (h p.1) (intCast_mem S (weight m i e p.2)))
    (S.mul_mem (he p.1) (intCast_mem S (firstWeight m i e p.2)))
  convert hsum using 1
  linear_combination coeff j (coeff p.1 a) * hw

theorem test_smul (x : K) (S : Subring K) (m r j : ℕ) (f : Phases (Explicit.A K))
    (h : ∀ k e, x * coeff j (coeff k (f.coeff e)) ∈ S) :
    x * coeff j (test K⟦X⟧ m r f) ∈ S := by
  let w := channel K⟦X⟧ m
  change x * coeff j (coeff r (project f (w 0) (w 1) (w 2))) ∈ S
  rw [project, Finsupp.sum, map_sum, map_sum, mul_sum]
  refine S.sum_mem fun d _ => ?_
  have hd : Safe S j (f.coeff d) x := fun k => h k d
  exact (((hd.step m 0 d.1).step m 1 d.2.1).step m 2 d.2.2) r

theorem test_mem (S : Subring K) (m r j : ℕ) (f : Phases (Explicit.A K))
    (h : ∀ k e, coeff j (coeff k (f.coeff e)) ∈ S) :
    coeff j (test K⟦X⟧ m r f) ∈ S := by
  simpa only [one_mul] using test_smul 1 S m r j f (by simpa only [one_mul] using h)

theorem test_integral (S : Subring K) (m r j : ℕ) (f : Phases (Explicit.A K))
    (h₁ : ∀ (k : ℕ) (e : Exponents), (e.1:K) * coeff j (coeff k (f.coeff e)) ∈ S)
    (h₂ : ∀ (k : ℕ) (e : Exponents), (e.2.1:K) * coeff j (coeff k (f.coeff e)) ∈ S)
    (h₃ : ∀ (k : ℕ) (e : Exponents), (e.2.2:K) * coeff j (coeff k (f.coeff e)) ∈ S)
    (h₀ : ∀ (k : ℕ) (e : Exponents), (k:K) * coeff j (coeff k (f.coeff e)) ∈ S) :
    (r:K) * coeff j (test K⟦X⟧ m r f) ∈ S := by
  let w := channel K⟦X⟧ m
  change (r:K) * coeff j (coeff r (project f (w 0) (w 1) (w 2))) ∈ S
  rw [project, Finsupp.sum, map_sum, map_sum, mul_sum]
  refine S.sum_mem fun d _ => ?_
  have hx : Safe S j (f.coeff d) (d.1:K) := fun k => h₁ k d
  have hy : Safe S j (f.coeff d) (d.2.1:K) := fun k => h₂ k d
  have hz : Safe S j (f.coeff d) (d.2.2:K) := fun k => h₃ k d
  have h : EulerSafe S j (f.coeff d) := fun k => h₀ k d
  have hu := h.step hx m 0
  have hv := hu.step (hy.step m 0 d.1) m 1
  exact hv.step ((hz.step m 0 d.1).step m 1 d.2.1) m 2 r

end Turns.Reversal.ProjectionMoments.Pole
