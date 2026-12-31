import Turns.ReversalStraightGrowthBond
import Turns.ReversalStraightSubstituteEnd
import Turns.ReversalStraightTaylorIntegral

/-!
# Isolating the determinant coefficient identities

All expansion, valuation and pressure comparisons are internal to the
straight chart. Its remaining input consists of identities about the
particular projected Laurent rows, before any valuation or substitution.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor

open Infinity Poles ReversalMixed

def Signs (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ r D c : K, 6 * bonds (D/2) c (r^2) (fun n d => 2*high (F K) n d) =
    Boundary.signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c)

def SecondProjection (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ {v : Point K} {P : Exp → ℕ → K} {Q : ℚ} {y : K} (a : Input v P Q y),
    a.F = F K → ∃ logs : LogRows a, ∀ u : Point K, RawFaces (a:=a) u logs

structure Identities (K : Type*) [NormedField K] [CharZero K] : Prop where
  faces : First.Pattern (principal K box)
  degree : Growth (F K)
  signs : Signs K
  second : SecondProjection K

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K] {Q : ℚ} {x : RepeatScaled Q K}

theorem Identities.raw (h : Identities K) (h₃ : ‖(3:K)‖ < 1)
    (hc : Q ≠ 0) (hb : residue x.B = 0) : RawExpandedInput x := by
  intro μ hm
  let a : Input (chart x μ) (principal K box) Q ((μ:K)*x.y) := actualFirst h₃ x μ hm
  obtain ⟨logs,hs⟩ := h.second a rfl
  refine ⟨_,a,h.degree,logs,h.faces,hs _,?_⟩
  intro hy p ht
  have hr : chart x μ 5 ≠ 0 := by
    have hM := x.unit.resolve_right (not_not.mpr hb)
    have hu : (x.M : K) ≠ 0 := norm_pos_iff.mp (by rw [norm_unit _ hM]; exact zero_lt_one)
    exact mul_ne_zero x.rho_ne hu
  have hn : NormLaw a.F := fun Z h₀ h₁ he => integral_norm h₀ h₁ he (Raw.scalarOver _) ht
  exact (signedRows_of_signs a hy h.degree p ht h.signs).top
    (F_zero K) (log_exists_zero K) hn (chart_small x μ hb) hr hc

theorem Identities.expanded (h : Identities K) (h₃ : ‖(3:K)‖ < 1)
    (hc : Q ≠ 0) (hb : residue x.B = 0) : ExpandedInput x :=
  (h.raw h₃ hc hb).expanded h₃ hc hb

end Turns.Reversal.Straight.Taylor
