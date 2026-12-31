import Magnetization.Weights

/-! The cut-weight formula for a graph specified by an indexed family of
edges. Multiple edges count with multiplicity, and loops do not contribute. -/

noncomputable section
namespace Magnetization

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Each crossing edge contributes one factor `r`, regardless of orientation. -/
def edgePair (e : E → V × V) (r : ℝ) (i j : V) : ℝ :=
  ∏ b : E, (if e b = (i, j) then r else 1) * (if (e b).swap = (i, j) then r else 1)

theorem edgePair_symm (e : E → V × V) (r : ℝ) (i j : V) :
    edgePair e r i j = edgePair e r j i := by
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [mul_comm]
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, and_comm]

theorem edgePair_bounds (e : E → V × V) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (i j : V) :
    0 < edgePair e r i j ∧ edgePair e r i j ≤ 1 := by
  unfold edgePair
  constructor
  · refine Finset.prod_pos fun _ _ ↦ ?_
    split_ifs <;> positivity
  · refine Finset.prod_le_one₀ (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
    · split_ifs <;> positivity
    · split_ifs <;> simp [hr', (mul_le_of_le_one_left hr.le hr').trans hr']

theorem cutWeight_edgePair [Fintype V] (e : E → V × V) (r : ℝ) (S : Finset V) :
    cutWeight (edgePair e r) Finset.univ S =
      r ^ ((Finset.univ : Finset E).filter fun b ↦ ¬((e b).1 ∈ S ↔ (e b).2 ∈ S)).card := by
  rw [cutWeight, ← Finset.prod_product', ← Finset.prod_const, Finset.prod_filter]
  unfold edgePair
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Prod.mk.eta, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
  by_cases h : (e b).1 ∈ S <;> by_cases h' : (e b).2 ∈ S <;> simp [h, h']

end Magnetization
