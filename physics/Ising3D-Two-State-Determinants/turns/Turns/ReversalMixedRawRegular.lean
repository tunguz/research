import Turns.ReversalMixedRaw
import Turns.ReversalMixedMoving

/-!
# The raw residue formulas imply the fixed-point hypotheses

The three displayed local calculations concern only the ρ=0
coefficients and the term linear in ρ. The slope at the axis
solution cancels the unknown linear variation of P.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial
variable {R k : Type*} [CommRing R] [Field k]

/-- The coefficient in W²/τ² from the cleared quotient, followed by
the inactive moment. -/
def PhaseInput (v : k[X]) : Prop :=
  let B := 1+X
  let Q := 1+seed
  ∃ f : k[X][X],
    X^3 ∣ (-1-C (B^2)*X)*f + (-2-C (B*(1+Q))*X) ∧
    X^3 ∣ v - ((phaseSum 1)^2).coeff 0 * f.coeff 2

lemma PhaseInput.order {v : k[X]} (h : PhaseInput v) :
    X^3 ∣ v - (-4*(1+X)^3*(2*(1+X)-1-(1+(2*X-X^2)))) := by
  obtain ⟨f,hf,he⟩ := h
  rw [phase_exact _ _ f hf,inactive_second] at he
  rw [mul_one] at he
  convert he using 1
  unfold seed
  ring

structure RawLeading (φ : R →+* k) (w : Raw R) : Prop where
  l₁ : red φ w.l₁ = X
  l₂ : red φ w.l₂ = 0
  moving : dden (1:k[X][X]) * pin φ w.d = dnum (1:k[X][X]) (2+X) (1+C X)
  moving₂ : X^3 ∣ dden (1+X:k[X])*value (red φ w.d) seed 0 -
    dnum (1+X:k[X]) 2 (1+seed)
  phase : PhaseInput (value (red φ w.v) seed 0)

variable [CharP k 3] {φ : R →+* k} {w : Raw R} {ρ : R}

lemma dden_one : dden (1:k) ≠ 0 := by
  rw [dden,one_pow,mul_one,one_add_one_eq_two]
  exact pow_ne_zero _ unit_two

lemma RawLeading.closed (h : RawLeading φ w) :
    pin φ w.d = (1+X)*(X-C X) := by
  have hd : dden (1:k[X][X]) ≠ 0 := by
    have ht : (2:k[X][X]) ≠ 0 := by
      rw [← Polynomial.C_ofNat]
      exact (map_ne_zero_iff _ C_injective).mpr
        (by rw [← Polynomial.C_ofNat]; exact (map_ne_zero_iff _ C_injective).mpr unit_two)
    rw [dden,one_pow,mul_one,one_add_one_eq_two]
    exact pow_ne_zero _ ht
  exact mul_left_cancel₀ hd (h.moving.trans (dclosed ..))

lemma RawLeading.seed_d (h : RawLeading φ w) : X^3 ∣ value (red φ w.d) seed 0 := by
  have hd : ¬ X ∣ dden (1+X : k[X]) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simpa [dden] using (dden_one (k := k))
  apply prime_X.pow_dvd_of_dvd_mul_left _ hd
  simpa only [seed,sub_add_cancel] using dvd_add h.moving₂ (dseed (k := k))

omit [CharP k 3] in
lemma RawLeading.red_first (h : RawLeading φ w) (hr : φ ρ = 0) :
    red φ (w.first ρ) = X := by
  rw [Raw.first,map_add,h.l₁,map_mul,red_const φ hr,zero_mul,add_zero]

omit [CharP k 3] in
lemma RawLeading.red_h (h : RawLeading φ w) (ρ : R) :
    red φ (w.system ρ).h = red φ w.v := by
  rw [Raw.system,map_sub,map_mul,map_mul,red_slope,red_slope,h.l₁,h.l₂,slope_X]
  simp [slope]

lemma RawLeading.regular (h : RawLeading φ w) (hr : φ ρ = 0) :
    Regular φ (w.system ρ) := by
  have hp : pin φ (w.first ρ) = X := by
    simp [pin,h.red_first hr]
  have hf : pin φ (w.system ρ).f = X*(X-C X) := by
    rw [Raw.system,map_sub,map_add,hp,h.closed,
      show pin φ (C X) = C X by simp [pin,red]]
    ring
  have hg : pin φ (w.system ρ).g = 0 := by
    rw [Raw.system,map_sub,hp,show pin φ X = X by simp [pin,red],sub_self]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← pin_dx,← pin_dy,hf]
    simp [dx,dy,mul_comm X,coeff_mul_X]
  · rw [← pin_dx,← pin_dy,hg]
    simp [dx,dy]
  · rw [jet_eq,red_value,Raw.system,map_sub,map_add,h.red_first hr,
      show red φ (C X) = C X by simp [red]]
    simpa [value,seed] using h.seed_d
  · rw [jet_eq,red_value,Raw.system,map_sub,h.red_first hr,
      show red φ X = X by simp [red]]
    simp [value]
  · rw [red_value,h.red_h]
    exact h.phase.order


/-- Truncations of the three principal coefficients and the two
coefficients on the auxiliary slice. The free variables are ordered
(Q-1, P-2, B-1) from the middle, outer and inner polynomial rings. -/
def RawInput (φ : R →+* k) (I : Ideal R) (u ρ P Q B : R) : Prop :=
  ∀ n : ℕ, ∃ w : Raw R, RawLeading φ w ∧
    Zeros w (I^n) ρ (Q-1) (P-2) (B-1) ∧
    ∀ j p q b, Candidate j u ρ p q b → Zeros w (I^n) ρ (q-1) (p-2) (b-1)

theorem RawInput.input {I : Ideal R} {u P Q B : R}
    (hr : φ ρ = 0) (h : RawInput φ I u ρ P Q B) : Input φ I u ρ P Q B := by
  intro n
  obtain ⟨w,hw,pt,cand⟩ := h n
  exact ⟨w.system ρ,hw.regular hr,pt.point,fun j p q b h => (cand j p q b h).point⟩

end Turns.ReversalMixed.Implicit
