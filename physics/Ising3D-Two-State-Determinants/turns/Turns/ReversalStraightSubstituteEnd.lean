import Turns.ReversalStraightSubstituteMark
import Turns.ReversalStraightAssembly

/-!
# Straight-chart assembly with a single infinite analytic input

The second expansion, its convergence and all its support bounds follow
from the first expansion and formal logarithmic determinant identities
at individual parameter monomials. The marked faces still have to be
identified on their four finite slices.
-/
noncomputable section
namespace Turns.Reversal.Straight
open Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} {x : RepeatScaled Q K} {y : K} {v : Point K}
  {P : Exp → ℕ → K} {a : Infinity.Input v P Q y}

structure RawFaces (u : Point K) (l : Infinity.LogRows a) : Prop where
  single : ∀ n : ℕ, n = 1 ∨ n = 4 →
    initial u l.principal false (2*n-1) (2*n) = Axis.markedOne n (u 0) (u 1)
  pair : ∀ n : ℕ, n = 2 ∨ n = 6 →
    initial u l.principal true (2*n-2) (2*n) = Axis.markedTwo n (u 2) (u 3)

omit [IsUltrametricDist K] in
theorem RawFaces.marked {u : Point K} {l : Infinity.LogRows a} (h : RawFaces u l) :
    MarkedExpansion u l.principal := by
  refine ⟨fun d k hsel => l.supported d k ?_, h.single,h.pair⟩
  rcases hsel with rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 800000

def RawExpandedData (x : RepeatScaled Q K) (v : Point K) (y : K) : Prop :=
  ∃ (A : Exp → ℕ → K) (first : Infinity.Input v A Q y) (growth : Infinity.Growth first.F)
    (logs : Infinity.LogRows first),
      First.Pattern A ∧ RawFaces (a:=first) (First.nextScale v) logs ∧
      ∀ (hy : ‖y‖ < 1) (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1),
        Nonempty (TopIdentity x first hy growth p h₃)

def RawExpandedInput (x : RepeatScaled Q K) : Prop :=
  ∀ μ : integers K, μ*x.M = 1 →
    RawExpandedData x (chart x μ) ((μ:K)*x.y)

theorem RawExpandedData.expand [IsAlgClosed K] [CompleteSpace K]
    (d : RawExpandedData x v y) (h₃ : ‖(3:K)‖ < 1) (hc : Q ≠ 0)
    (hx : Small v) (hr : v 5 ≠ 0) (hy : ‖y‖ < 1) : Nonempty (ExpandedData x v y) := by
  let := residue_char h₃
  obtain ⟨A,first,growth,logs,faces,slices,top⟩ := d
  have hbound := Infinity.radiusEstimate first hy growth hx h₃
  have hQ : (Q:K) ≠ 0 := by exact_mod_cast hc
  obtain ⟨p⟩ := liftParams h₃ hr (hbound.le h₃ hQ hr)
  obtain ⟨ht⟩ := top hy p h₃
  obtain ⟨l⟩ := ht.lift hx hr faces hc
  have he := faces.estimates (Infinity.firstProjection first hy) hx h₃
  obtain ⟨hs,_⟩ := l.strict h₃ hx hr he
  exact ⟨logs.principal,A,first,faces,growth,top,
    Infinity.nextExpansion first hy growth hx hs h₃ logs.derive,slices.marked⟩

theorem RawExpandedInput.expanded [IsAlgClosed K] [CompleteSpace K] (h : RawExpandedInput x)
    (h₃ : ‖(3:K)‖ < 1) (hc : Q ≠ 0) (hb : residue x.B = 0) : ExpandedInput x := by
  intro μ hμ
  have d := h μ hμ
  apply d.expand h₃ hc (chart_small x μ hb)
  · have hm := x.unit.resolve_right (not_not.mpr hb)
    have hu : (x.M : K) ≠ 0 := norm_pos_iff.mp (by rw [norm_unit _ hm]; exact zero_lt_one)
    exact mul_ne_zero x.rho_ne hu
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) μ.property).trans_lt x.y_small

end Turns.Reversal.Straight
