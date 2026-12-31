import Ising.PaperII.Results.Definitions.Model

/-!
# The marked-site numerator

Summing the marked-site partition polynomials over all possible marked
vertices counts a configuration once for each occupied vertex. On a
vertex-transitive graph this gives the logarithmic derivative numerator
as the volume times any one marked-site polynomial.
-/

open IsingGalois Polynomial

noncomputable section

namespace Magnetization

variable {V : Type} [Fintype V] [DecidableEq V] (g : SimpleGraph V) [DecidableRel g.Adj]

/-- The LLQS partition polynomial restricted to sets containing the marked site. -/
def markedQ (o : V) : (ℤ[X])[X] :=
  ∑ S : Finset V, if o ∈ S then
    C ((X : ℤ[X]) ^ (3 * S.card - edgesIn g S)) * X ^ S.card else 0

/-- The coefficient of activity degree `j` and temperature degree `k`. -/
def graphTable (Q : (ℤ[X])[X]) (j k : ℕ) : ℤ := (Q.coeff j).coeff k

private theorem monomial_entry (a b j k : ℕ) :
    ((C ((X : ℤ[X]) ^ b) * X ^ a).coeff j).coeff k =
      (if a = j ∧ b = k then 1 else 0) := by
  rw [coeff_C_mul_X_pow]
  by_cases ha : a = j
  · rw [ite_eq_left ha.symm, coeff_X_pow]
    simp [ha, eq_comm]
  · rw [ite_eq_right (Ne.symm ha), coeff_zero, ite_eq_right (fun h ↦ ha h.1)]

/-- Each table entry counts the occupied sets with its two exponents. -/
theorem Qpoly_table (j k : ℕ) :
    graphTable (Qpoly g) j k =
      ↑(Finset.univ.filter fun S : Finset V ↦
        S.card = j ∧ 3 * S.card - edgesIn g S = k).card := by
  rw [graphTable, Qpoly, finsetSum_coeff, finsetSum_coeff, ← Finset.sum_boole]
  exact Finset.sum_congr rfl fun S _ ↦ monomial_entry _ _ _ _

/-- For the marked table only occupied sets containing the site contribute. -/
theorem markedQ_table (o : V) (j k : ℕ) :
    graphTable (markedQ g o) j k =
      ↑(Finset.univ.filter fun S : Finset V ↦
        o ∈ S ∧ S.card = j ∧ 3 * S.card - edgesIn g S = k).card := by
  rw [graphTable, markedQ, finsetSum_coeff, finsetSum_coeff, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases ho : o ∈ S
  · simp only [ho, ite_true, monomial_entry, true_and]
  · rw [ite_eq_right ho, coeff_zero, coeff_zero, ite_eq_right (fun h ↦ ho h.1)]

theorem markedQ_coeff_zero (o : V) : (markedQ g o).coeff 0 = 0 := by
  rw [markedQ, finsetSum_coeff]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases ho : o ∈ S
  · rw [ite_eq_left ho, coeff_C_mul_X_pow, ite_eq_right (Finset.card_pos.mpr ⟨o, ho⟩).ne]
  · rw [ite_eq_right ho, coeff_zero]

private theorem edgesIn_aut (e : g ≃g g) (S : Finset V) :
    edgesIn g S = edgesIn g (S.map e.toEquiv.toEmbedding) := by
  let f : Sym2 V ≃ Sym2 V :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := Sym2.ind (fun _ _ ↦ by simp)
      right_inv := Sym2.ind (fun _ _ ↦ by simp) }
  refine Finset.card_equiv f (fun a ↦ ?_)
  change _ ↔ Sym2.map e a ∈ _
  rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeFinset, e.map_mem_edgeSet_iff]
  refine and_congr_right fun _ ↦ ?_
  induction a using Sym2.ind with
  | _ x y =>
    rw [Sym2.toFinset_mk_eq, Sym2.map_mk, Sym2.toFinset_mk_eq,
      ← Finset.map_subset_map (f := e.toEquiv.toEmbedding), Finset.map_insert,
      Finset.map_singleton]
    rfl

theorem markedQ_aut (o : V) (e : g ≃g g) : markedQ g o = markedQ g (e o) := by
  refine Finset.sum_equiv e.toEquiv.finsetCongr (by simp) fun S _ ↦ ?_
  simp only [Equiv.finsetCongr_apply, Finset.card_map, ← edgesIn_aut g e S]
  exact if_congr (Finset.mem_map' e.toEquiv.toEmbedding).symm rfl rfl

theorem sum_markedQ : (∑ o : V, markedQ g o) = X * derivative (Qpoly g) := by
  unfold markedQ Qpoly
  rw [Finset.sum_comm, derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    derivative_C_mul_X_pow, map_mul, C_eq_natCast]
  cases S.card with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- On a vertex-transitive graph the marked-site polynomial is independent
of the chosen vertex. Multiplication by the volume recovers the numerator
of the logarithmic derivative in the activity variable. -/
theorem derivative_eq_marked (o : V) (ht : ∀ x : V, ∃ e : g ≃g g, e o = x) :
    X * derivative (Qpoly g) = (Fintype.card V : (ℤ[X])[X]) * markedQ g o := by
  rw [← sum_markedQ, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨e, rfl⟩ := ht x
  exact (markedQ_aut g o e).symm

end Magnetization
