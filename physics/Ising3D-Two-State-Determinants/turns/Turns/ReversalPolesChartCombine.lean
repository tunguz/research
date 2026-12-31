import Turns.ReversalPolesChartDecode

/-! # Combining the finite chart certificates -/
noncomputable section
namespace Turns.Reversal.Poles.Finite
open MvPolynomial

/-- Words of 42 bits. The coefficient has two bits above eight 5-bit powers. -/
def words : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m+1, v => (v % 4398046511104) :: words m (v >>> 42)

def traceRows (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap fun p => words p.1 p.2

/-- A sparse list of terms in a,d,e,g. The first 24 bits contain four
6-bit exponents. -/
def terms (xs : List ℕ) : Chain :=
  xs.map fun n => term (n%64) (n/64%64) (n/4096%64) (n/262144%64) (n/16777216)

def combination (z : List (Chain × Chain)) : Chain :=
  z.flatMap fun t => mul t.1 t.2

def witness (z : List (Chain × Chain)) := combination z ++ [term 0 0 0 0 2]

theorem combination_mem (I : Ideal Poly) (z : List (Chain × Chain))
    (h : ∀ t ∈ z, ev t.1 ∈ I) : ev (combination z) ∈ I := by
  induction z with
  | nil => exact I.zero_mem
  | cons t z ih =>
    change ev (mul t.1 t.2 ++ combination z) ∈ I
    rw [ev_append,ev_mul]
    refine I.add_mem (Ideal.mul_mem_right _ I (h t (by simp))) ?_
    exact ih (fun u hu => h u (by simp [hu]))

theorem unit_mem (I : Ideal Poly) (z : List (Chain × Chain))
    (h : ∀ t ∈ z, ev t.1 ∈ I) (hz : zero (witness z) = true) : 1 ∈ I := by
  have he := ev_zero _ hz
  rw [witness,ev_append,single_ev] at he
  have he' : ev (combination z) = 1 := by
    simpa [evTerm,term,two,← sub_eq_add_neg,sub_eq_zero] using he
  exact he' ▸ combination_mem I z h

theorem row_mem {R : ℕ → Poly} (t : Chart) (F : List ℕ) (G : Chain)
    {n : ℕ} (hn : active n) (h18 : n ≠ 18)
    (hr : row R n = polynomial F)
    (hv : zero (restrict t F ++ neg G) = true) :
    ev G ∈ subIdeal R t.assign := by
  rw [← check t F G hv, ← hr]
  exact Ideal.subset_span ⟨n,hn,h18,rfl⟩

end Turns.Reversal.Poles.Finite
