import EvansProofI0
import EvansProofI1
import EvansProofO0
import EvansProofO1

/-! From actual families of the specified ODE, the signs need no
hypotheses on numerical accuracy or on any auxiliary approximations. -/
set_option autoImplicit false
open Matrix Set
noncomputable section
namespace PC3461.Evans.Pack

structure Family (b : Side) where
  col : ∀ (s : Rate) (j : Fin 5), Column b s j
  cont : ∀ j, Continuous (fun s => (col s j).y 1)

theorem scale_cont (b : Side) (i : Fin 20) : Continuous (fun s : Rate => scale b s i) := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => simp only [scale_top]; exact continuous_const
  | right i =>
    cases b with
    | outer => simp only [scale_outer]; exact continuous_const
    | inner =>
      simp only [scale_inner, k, w]
      fun_prop

variable {b : Side}
def Family.atRate (X : Family b) (s : Rate) : Plane :=
  Matrix.of fun i j => put b s ((X.col s j).y 1) i

def Family.output (X : Family b) (σ : ℝ) : Plane :=
  if h : σ ∈ Rate then X.atRate ⟨σ,h⟩ else 0

theorem Family.output_eq (X : Family b) (s : Rate) :
    X.output s = X.atRate s := by rw [output, dite_eq_left s.property]

theorem Family.continuous (X : Family b) : ContinuousOn X.output (Icc lo hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Rate.domRestrict X.output = X.atRate := funext (fun s => X.output_eq s)
  rw [show Icc lo hi = Rate from rfl,h]
  exact continuous_matrix fun i j =>
    (scale_cont _ _).mul ((continuous_apply i).comp (X.cont j))

theorem checked_bounds (X : Family .inner) (Y : Family .outer) :
    RadialBounds X.output Y.output := by
  refine ⟨X.continuous,Y.continuous,?_,?_⟩
  · rw [show lo = lowRate.val from rfl,X.output_eq,Y.output_eq]
    exact ⟨fun i j => provedI0 j (X.col _ j) i,fun i j => provedO0 j (Y.col _ j) i⟩
  · rw [show hi = highRate.val from rfl,X.output_eq,Y.output_eq]
    exact ⟨fun i j => provedI1 j (X.col _ j) i,fun i j => provedO1 j (Y.col _ j) i⟩

#print axioms Family.continuous
#print axioms checked_bounds
end PC3461.Evans.Pack
