import Turns.CycleTraceTop

/-!
# Selecting the lowest terms of the differentiated trace

A positive pole of index k in the original logarithm is tested at k+1 after
t∂t. The minimal-weight terms then have a marked active letter. This produces
the integer factor 2k in front of the original principal coefficients.
-/

noncomputable section
namespace Turns.Leading.TraceWord
open Finset

def removed (k u v : ℕ) := if k = 8 then u = 0 ∧ v = 10 else u + v = k+1

def selected (k : ℕ) (i : Index) : Prop :=
  ¬ (index i).extra ∧ removed k ((index i).countα + (index i).countξ) (index i).countγ

theorem selected_slow {k : ℕ} {i : Index} (hs : selected k i) : i.2.2 = 0 := by
  have he : ∑ j, i.2.2 j = 0 := by
    by_contra h
    exact hs.1 (.inl h)
  exact funext fun j => sum_eq_zero_iff.mp he j (mem_univ _)

variable {n k : ℕ}

theorem index_zero (w : Rooted n) : index ⟨n,w,0⟩ = mkIndex w.val 0 := by
  simp [index]

lemma pole_le_low (w : Word n) (ha : (active w).card = k + 1) :
    pole w ≤ k := by
  by_contra! h
  have := positivePole_weight (Nat.zero_lt_succ k) h
  omega

variable {F : Type*} [NormedField F]

def contribution (x : Parameters F) (k : ℕ) (i : Index) : F :=
  ((kernel i).coeff (-((k+1:ℕ):ℤ)) : F) * (index i).traceProduct x

def selectedSum (x : Parameters F) (k : ℕ) : Index → F :=
  Set.indicator {i | selected k i} (contribution x k)

lemma selected_ne {x : Parameters F} {i : Index} (h : selectedSum x k i ≠ 0) :
    selected k i ∧ contribution x k i ≠ 0 := by
  by_cases hs : selected k i
  · exact ⟨hs, by simpa [selectedSum, hs] using h⟩
  · exact False.elim (h (Set.indicator_of_notMem hs _))

lemma pole_of_contribution {x : Parameters F} {i : Index} (h : contribution x k i ≠ 0) :
    k ≤ pole i.2.1.val ∧ (k = pole i.2.1.val → (i.2.1.val 0).isLeft) :=
  pole_of_coeff i k (fun he => h (by rw [contribution, he, Int.cast_zero, zero_mul]))

end Turns.Leading.TraceWord
