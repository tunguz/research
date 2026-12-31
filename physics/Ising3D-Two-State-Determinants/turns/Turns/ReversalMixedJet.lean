import Turns.ReversalMixedIterate
import Turns.ReversalMixedJetCalc

/-!
# Quadratic coefficient after implicit substitution

The seed is the degree-two expansion of (B-1)/(B+1) at three.
Its congruence is preserved by every simultaneous polynomial update.
The third equation has the same nonzero quadratic coefficient after
any number of updates, even when the updates depend on the precision.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial

variable {R k : Type*} [CommRing R] [Field k]

abbrev Tri (R : Type*) [CommRing R] := R[X][X][X]

def atZ (f : Tri R) (z : R) : R[X][X] := f.map (mapRingHom (evalRingHom z))

lemma atZ_value (f : Tri R) (a b : R[X]) (z : R) :
    (value f a b).eval z = value (atZ f z) (a.eval z) (b.eval z) :=
  value_map (evalRingHom z) f a b

structure System (R : Type*) [CommRing R] where
  f : Tri R
  g : Tri R
  h : Tri R

def seed : R[X] := 2*X-X^2

def jet (φ : R →+* k) : R[X] →+* k[X] ⧸ Ideal.span {(X^3 : k[X])} :=
  (Ideal.Quotient.mk _).comp (mapRingHom φ)

theorem jet_eq (φ : R →+* k) (p q : R[X]) :
    jet φ p = jet φ q ↔ X^3 ∣ p.map φ - q.map φ := by
  rw [jet,RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  rfl

theorem jet_value (φ : R →+* k) (f : Tri R) {a b x y : R[X]}
    (ha : jet φ a = jet φ x) (hb : jet φ b = jet φ y) :
    jet φ (value f a b) = jet φ (value f x y) := by
  rw [value_map,value_map,ha,hb]

/-- Only the Jacobian at the origin and one quadratic jet are required. -/
structure Regular (φ : R →+* k) (s : System R) : Prop where
  df : φ ((dx s.f).coeff 0) = 0 ∧ φ ((dy s.f).coeff 0) = 0
  dg : φ ((dx s.g).coeff 0) = 0 ∧ φ ((dy s.g).coeff 0) = 0
  fixedQ : jet φ (value s.f seed 0) = jet φ seed
  fixedP : jet φ (value s.g seed 0) = jet φ 0
  order : X^3 ∣ (value s.h seed 0).map φ -
    (-4*(1+X)^3*(2*(1+X)-1-(1+(2*X-X^2))))

def run (s : System R) : ℕ → R[X] × R[X]
  | 0 => (seed,0)
  | n+1 => (value s.f (run s n).1 (run s n).2, value s.g (run s n).1 (run s n).2)

def out (s : System R) (n : ℕ) := value s.h (run s n).1 (run s n).2

variable {φ : R →+* k} {s : System R}

lemma Regular.update (h : Regular φ s) (n : ℕ) :
    jet φ (run s n).1 = jet φ seed ∧ jet φ (run s n).2 = jet φ 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨(jet_value φ s.f ih.1 ih.2).trans h.fixedQ,
      (jet_value φ s.g ih.1 ih.2).trans h.fixedP⟩

theorem Regular.second [CharP k 3] (h : Regular φ s) (n : ℕ) :
    φ ((out s n).coeff 2) ≠ 0 := by
  have h₀ := (jet_eq φ _ _).mp (jet_value φ s.h (h.update n).1 (h.update n).2)
  have h₁ := dvd_add h₀ h.order
  rw [sub_add_sub_cancel] at h₁
  have ht := X_pow_dvd_iff.mp h₁ 2 (by decide)
  rw [coeff_sub,coeff_map,sub_eq_zero] at ht
  unfold out
  rw [ht]
  exact order_seed

end Turns.ReversalMixed.Implicit
