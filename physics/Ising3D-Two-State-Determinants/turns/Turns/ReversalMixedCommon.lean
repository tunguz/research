import Turns.ReversalMixedInitial

/-!
# The mixed common pole in characteristic three

Three consecutive coefficient equations suffice. An exact linear
combination removes both undetermined quadratic principal coefficients
before reduction. In particular no assumption on their valuations is needed.
-/
namespace Turns.ReversalMixed

variable {k : Type*} [Field k]

/-- Initial relations extracted at the three reciprocal residues. -/
structure Leading (M B P E Q : k) : Prop where
  first : M ≠ 0 → M*P = 2*E
  second : M+B ≠ 0 → (M+B)*(P-Q) = 2*E
  common : M-B ≠ 0 → P+Q = 0

variable [CharP k 3]

theorem Leading.p_unit {M B P E Q : k} (h : Leading M B P E Q)
    (hb : B ≠ 0) (hc : M-B ≠ 0) (hne : P ≠ 0 ∨ E ≠ 0 ∨ Q ≠ 0) : P ≠ 0 := by
  intro hp
  have hq : Q = 0 := by simpa [hp] using h.common hc
  have he : 2*E = 0 := by
    by_cases hm : M = 0
    · simpa [hp,hq] using (h.second (by simpa [hm] using hb)).symm
    · simpa [hp] using (h.first hm).symm
  exact hne.elim (· hp) fun n => n.elim (· ((mul_eq_zero.mp he).resolve_left unit_two)) (· hq)

theorem Leading.mixed {M B P E Q : k} (h : Leading M B P E Q)
    (hb : B ≠ 0) (hmb : M = B) (hne : P ≠ 0 ∨ E ≠ 0 ∨ Q ≠ 0) :
    E ≠ 0 ∧ M*P = 2*E ∧ M*Q = E := by
  subst B
  have h₁ := h.first hb
  have h₂ := h.second (by rw [← two_mul]; exact mul_ne_zero unit_two hb)
  have h₃ : M*Q = E := by
    apply mul_left_cancel₀ (unit_two (k := k))
    linear_combination 2*h₁-h₂
  refine ⟨fun he => ?_,h₁,h₃⟩
  rw [he,mul_zero] at h₁
  rw [he] at h₃
  exact hne.elim (· ((mul_eq_zero.mp h₁).resolve_left hb)) fun n =>
    n.elim (· he) (· ((mul_eq_zero.mp h₃).resolve_left hb))

variable {R : Type*} [CommRing R]

/-- Euler derivative of a/(1-dY)+b/(1-dY)^2 plus the contributions
of order three or higher in the common local parameter p. -/
def CommonCoeffs (p a b d : R) (G H : ℕ → R) : Prop :=
  ∀ n : ℕ, (n:R)*d^n*(a+((n:R)+1)*b)+p*((n:R)*G n+H n) = 0

/-- A finite recurrence kills both parts of the moving double pole.
Only the term of index three in the non-derivative remainder survives. -/
theorem common_cubic [IsDomain R] (φ : R →+* k) {p a b d : R} {G H : ℕ → R}
    (hp : p ≠ 0) (h : CommonCoeffs p a b d G H) : φ (H 3) = 0 := by
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num at h₁ h₂ h₃
  have hc : p*(H 3+3*(G 3+d^2*(G 1+H 1)-d*(2*G 2+H 2))) = 0 := by
    linear_combination h₃ + 3*d^2*h₁ - 3*d*h₂
  have ht := congrArg φ ((mul_eq_zero.mp hc).resolve_left hp)
  rwa [map_add,map_mul,map_ofNat,char_three,zero_mul,add_zero,map_zero] at ht

/-- The cubic term 8Y³/(1-cY)^4 in the common group contradicts
a vanishing projection, irrespective of the two quadratic coefficients. -/
theorem no_common [IsDomain R] (φ : R →+* k) {p a b d : R} {G H : ℕ → R}
    (hp : p ≠ 0) (hh : φ (H 3) = 8) : ¬ CommonCoeffs p a b d G H := by
  intro h
  have h8 : (8:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 3 8).not.mpr (by decide)
  exact h8 (hh.symm.trans (common_cubic φ hp h))

end Turns.ReversalMixed
