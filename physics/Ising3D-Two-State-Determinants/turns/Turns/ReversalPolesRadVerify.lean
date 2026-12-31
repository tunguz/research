import Turns.ReversalPolesRadValues

/-!
# From integer multiplication to radical inclusions

The cofactor lists can be arbitrary. Only their evaluations, bounds and
existence as polynomials need to be checked. Reduction after each cube
keeps the polynomial degree small.
-/

noncomputable section
namespace Turns.Reversal.Poles.Rad.Grid
open Fast

def Realized (L : List Summary) : Prop :=
  ∀ s ∈ L, ∃ u, Correct box 30 s u

private theorem realize {J : Ideal Poly} {G : Base} {A : List Summary}
    (hg : Valid J G) (ha : List.Forall₂ (Correct box 30) A G) {L : List Summary}
    (hl : Realized L) :
    ∃ ps, CorrectPairs box 30 (A.zip L) ps ∧ ev (Kronecker.products ps) ∈ J := by
  induction ha generalizing L with
  | nil => exact ⟨[], .nil, J.zero_mem⟩
  | @cons s u ss us hs _ ih =>
    cases L with
    | nil => exact ⟨[], .nil, J.zero_mem⟩
    | cons t ts =>
      obtain ⟨v,hv⟩ := hl _ List.mem_cons_self
      obtain ⟨ps, hp, he⟩ := ih (fun x hx => hg _ (List.mem_cons_of_mem u hx))
        (L:=ts) (fun x hx => hl _ (List.mem_cons_of_mem t hx))
      refine ⟨(u,v)::ps, .cons ⟨hs,hv⟩ hp, ?_⟩
      change ev (mul u v ++ Kronecker.products ps) ∈ J
      rw [ev_append, ev_mul]
      exact J.add_mem (J.mul_mem_right _ (hg _ List.mem_cons_self)) he

def step (J : Ideal Poly) (u v : Chain) : Prop :=
  Ideal.Quotient.mk J (ev u) ^ 3 = Ideal.Quotient.mk J (ev v)

theorem step_checked {J : Ideal Poly} (hg : Valid J archive) {L : List Summary} {u v : Chain}
    (hl : Realized L) (hc : Fast.check box 30 24 (cube u ++ neg v) (common.zip L) = true) :
    step J u v := by
  obtain ⟨ps,hp,he⟩ := realize hg common_correct hl
  rw [← Fast.checked hp hc, ev_append, ev_cube, ev_neg, ← sub_eq_add_neg] at he
  unfold step
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr he

theorem direct (J : Ideal Poly) (q : Chain) : step J q (cube q) := by
  rw [step, ev_cube, map_pow]

theorem empty (J : Ideal Poly) : step J [] [] := by
  simp [step, ev]

theorem finish {J : Ideal Poly} {q u v : Chain}
    (h₁ : step J q u) (h₂ : step J u v) (h₃ : step J v []) :
    ev q ∈ pull J := by
  unfold step at h₁ h₂ h₃
  rw [pull_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_pow,
    show (27 : ℕ) = 3*3*3 from rfl, pow_mul, pow_mul, h₁, h₂, h₃]
  exact map_zero _

end Turns.Reversal.Poles.Rad.Grid
