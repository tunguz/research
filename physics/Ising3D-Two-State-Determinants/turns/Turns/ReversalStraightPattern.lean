import Turns.ReversalStraightFirst
import Mathlib.Data.Fin.VecNotation

/-!
# Extracting A₁ and A₂ from the first-scale divided derivative

At the first scale the coefficient array P records the principal parts of
J = (L - J₀)/6. Use the divided derivative of L/6 as projection input,
so that the multiplier in the target is w/2. The regular term J₀ has no
principal part at one. No evaluated identity for A₁ or A₂ is required.
-/

noncomputable section
namespace Turns.Reversal.Straight.First

open IsUltrametricDist

def pIndex : Exp := ![1,0,0,0,0,0]
def EIndex : Exp := ![0,1,0,0,0,0]
def q2Index : Exp := ![0,0,0,0,2,0]

variable {K : Type*} [NormedField K] {x : Point K} {P : Exp → ℕ → K}

def spike (u : Exp) (a : K) (d : Exp) : K := if d = u then a else 0

theorem spike_sum (x : Point K) (u : Exp) (a : K) :
    HasSum (fun d => mono x d * spike u a d) (mono x u * a) := by
  refine (hasSum_ite_eq u _).congr_fun ?_
  intro d
  by_cases hd : d = u <;> simp [spike, hd]

theorem spike_bound {a : K} (ha : ‖a‖ ≤ 1) (u d : Exp) : ‖spike u a d‖ ≤ 1 := by
  unfold spike
  split
  · exact ha
  · simp

/-- Formal coefficient information away from the unrestricted terms.
The first face is -p + 2E, and the second is -2q². -/
structure Pattern (P : Exp → ℕ → K) : Prop where
  linear : ∀ d, ¬A₁ d → P d 1 = spike EIndex 2 d - spike pIndex 1 d
  quadratic : ∀ d, ¬A₂ d → P d 2 = -spike q2Index 2 d

variable [IsUltrametricDist K] [CharZero K]

private theorem remainder_of_pattern (h : Projection x P) (hx : Small x) {k : ℕ}
    (hk : k ≠ 0) (hu : ‖(k : K)‖ = 1) {A : Exp → Prop} {v : K} {f : Exp → K}
    (hf : HasSum (fun d => mono x d * f d) v) (hn : ∀ d, ‖f d‖ ≤ 1)
    (hp : ∀ d, ¬A d → P d k = -f d) : Remainder x A v := by
  refine ⟨fun d => P d k + f d, ?_, ?_⟩
  · have hs := (h.principal_zero hx hk).add hf
    rw [zero_add] at hs
    exact hs.congr_fun (fun d => by rw [add_mul, mul_comm (P d k), mul_comm (f d)])
  · intro d hd
    have hi := h.pole_integral d k
    rw [pole, norm_mul, hu, one_mul] at hi
    refine ⟨(norm_add_le_max _ _).trans (max_le hi (hn d)), ?_⟩
    by_contra ha
    exact hd (by change P d k + f d = 0; rw [hp d ha, neg_add_cancel])

theorem Pattern.estimates (hp : Pattern P) (h : Projection x P)
    (hx : Small x) (h₃ : ‖(3 : K)‖ < 1) : Estimates x := by
  have h₂ : ‖(2 : K)‖ = 1 := Leading.norm_two h₃
  constructor
  · have hs := (spike_sum x pIndex 1).sub (spike_sum x EIndex 2)
    have he : mono x pIndex * 1 - mono x EIndex * 2 = x 0 - 2*x 1 := by
      simp [mono, pIndex, EIndex, Fin.prod_univ_succ, mul_comm]
    rw [he] at hs
    apply remainder_of_pattern h hx (k := 1) (by decide) (by simp)
      (f := fun d => spike pIndex 1 d - spike EIndex 2 d)
    · exact hs.congr_fun (fun d => by rw [mul_sub])
    · intro d
      exact (norm_sub_max _ _).trans (max_le (spike_bound (by simp) _ _)
        (spike_bound h₂.le _ _))
    · intro d hd
      rw [hp.linear _ hd, neg_sub]
  · have hs := spike_sum x q2Index 2
    have he : mono x q2Index * 2 = 2*x 4^2 := by
      simp [mono, q2Index, Fin.prod_univ_succ, mul_comm]
    rw [he] at hs
    exact remainder_of_pattern h hx (k := 2) (by decide) (by simpa using h₂) hs
      (spike_bound h₂.le q2Index) hp.quadratic

end Turns.Reversal.Straight.First
