import Turns.ReversalMomentAxisUpper
import Turns.ReversalMomentAxisBridge
import Turns.ReversalMomentResidueThree

/-!
# Joint upper moment test

For even k only τ-degree 1 can occur in the first upper sum.
For odd k the possible degrees are 0 and 2. We allow completely
arbitrary additive projections of the inactive factors times these
three coefficients of η₃. No cancellation in that term is assumed.
-/
noncomputable section
namespace Turns.ReversalMoment
open PowerSeries LastPole

variable {R : Type*} [Field R] [CharP R 3]

def upper (p e : R) (v : R⟦X⟧) (H : ℕ → (Inactive R →+ R)) (k : ℕ) : R :=
  let n := k/2
  let A := rootA p e v
  if k%2 = 0 then
    (Nat.centralBinom n : R) * H 1 (A^n) +
    secondFactor R n * constantCoeff ((A^(n+1)).coeff 0) +
    (cat n : R) * PowerSeries.coeff 1 ((A^(n+1)).coeff 0)
  else
    (Nat.centralBinom n : R) * H 0 (A^n) +
    (Nat.centralBinom (n+1) : R) * H 2 (A^(n+1))

theorem upper_three {t l : ℕ} (ht : 0 < t) (hl : l = 1 ∨ l = 2 ∨ l = 5)
    (p e : R) (hp : 2*p+4*e = 0) (v : R⟦X⟧) (hv : constantCoeff v = 1)
    (H : ℕ → (Inactive R →+ R)) : upper p e v H (2*(l*3^t)-2) = 0 := by
  have hl' : 0 < l := by omega
  have hm : 0 < l * 3^t := by positivity
  have he := upper_root ht hl p e hp v hv (H 1 ((rootA p e v)^(l*3^t-1)))
  simpa only [upper, show (2*(l*3^t)-2)%2 = 0 by omega, ite_true,
    show (2*(l*3^t)-2)/2 = l*3^t-1 by omega,Nat.sub_add_cancel hm] using he

omit [CharP R 3] in
theorem upper_tail (v : R⟦X⟧) (H : ℕ → (Inactive R →+ R)) {k : ℕ} (hk : 2 ≤ k) :
    upper 0 0 v H k = 0 := by
  have h : rootA 0 0 v = 0 := by simp [rootA]
  simp [upper,h,zero_pow (by omega : k/2 ≠ 0)]

/-- The first and the three large moments suffice to eliminate p,e. -/
theorem kill_pe (p e b γ : R) (hp : 2*p+4*e = 0)
    (v : R⟦X⟧) (hv : constantCoeff v = 1) (H : ℕ → (Inactive R →+ R))
    (t : ℕ) (ht : 0 < t)
    (hm : ∀ ℓ : ℕ, ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 5 →
      upper p e v H (2*(ℓ*3^t)-2) + pairCT e b γ (2*(ℓ*3^t)) = 0) :
    e = 0 ∧ p = 0 := by
  obtain ⟨G,hG₀,hG,hGz⟩ := pairCT_expands e b γ
  apply three_zero e p b γ G hG hG₀ t ht _ hp
  intro ℓ hℓ
  have he := hm ℓ hℓ
  rwa [upper_three ht hℓ p e hp v hv H,zero_add,← hGz, ← mul_assoc] at he

end Turns.ReversalMoment
