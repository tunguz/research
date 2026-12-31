import Turns.ReversalStraightFluxProject
import Turns.ReversalStraightFluxStableBasic

/-!
# The common quotient for both geometric expansions

Keep one free symbol per axis for the geometric polynomial. A relation
holds in the quotient if every fixed projected coefficient of its
product by any fixed polynomial vanishes at all sufficiently large
cutoffs. The product clause is essential for the ideal property.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Filter Finset MvPolynomial
variable {K : Type*} [CommRing K]

namespace Flux

abbrev Free (K : Type*) [CommRing K] := MvPolynomial (Fin 3) (Ring K)

def readAt (x : Fin 3 → Ring K) (N : ℕ) : Free K →+* Ring K :=
  eval fun j => geom (x j) N

variable {m : ℕ} {x : Fin 3 → Ring K}

@[simp] theorem readAt_C (x : Fin 3 → Ring K) (N : ℕ) (b : Ring K) :
    readAt x N (C b) = b := eval_C _

@[simp] theorem readAt_X (x : Fin 3 → Ring K) (N : ℕ) (j : Fin 3) :
    readAt x N (X j) = geom (x j) N := eval_X _

theorem bounded_const (m : ℕ) (f : Ring K) : ∃ a, High m a f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨_, High.c _⟩
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨min a b, (ha.mono (min_le_left _ _)).add (hb.mono (min_le_right _ _))⟩
  | mul_X f i hf =>
    obtain ⟨a,ha⟩ := hf
    exact ⟨_,ha.mul (High.var i le_rfl)⟩

theorem bounded_read (h : ∀ j, High m 1 (x j)) (f : Free K) :
    ∃ a, ∀ N, High m a (readAt x N f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨a,ha⟩ := bounded_const m c
    exact ⟨a,fun N => by rw [readAt_C]; exact ha⟩
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨min a b,fun N => ?_⟩
    rw [map_add]
    exact ((ha N).mono (min_le_left _ _)).add ((hb N).mono (min_le_right _ _))
  | mul_X f i hf =>
    obtain ⟨a,ha⟩ := hf
    refine ⟨a+0,fun N => ?_⟩
    rw [map_mul,readAt_X]
    exact (ha N).mul ((h i).geom N)

abbrev commIdeal (R : Type*) [CommRing R] := Ideal R

def invisible (m : ℕ) (x : Fin 3 → Ring K) : commIdeal (Free K) where
  carrier := {f | ∀ (d : Exp) (n : ℕ) (g : Free K),
    ∀ᶠ N in atTop, frontCoeff m d n (readAt x N (f*g)) = 0}
  zero_mem' := by
    intro d n g
    filter_upwards with N
    rw [zero_mul,map_zero]
    exact frontCoeff_high _ _ _ _ High.zero
  add_mem' := by
    intro f g hf hg d n b
    filter_upwards [hf d n b,hg d n b] with N h₁ h₂
    rw [add_mul,map_add,frontCoeff_add,h₁,h₂,add_zero]
  smul_mem' := by
    intro a f hf d n b
    change ∀ᶠ N in atTop, frontCoeff m d n (readAt x N (a*f*b)) = 0
    rw [mul_comm a f,mul_assoc]
    exact hf d n _


end Flux

end Turns.Reversal.Straight.Infinity.Jet
