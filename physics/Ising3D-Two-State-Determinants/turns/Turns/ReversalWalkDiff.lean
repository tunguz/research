import Turns.ReversalWalkInvariant
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Integral differential of a rooted trace

Mark a factor before taking the constant Laurent coefficient. Trace cyclicity
makes all choices of the position equal. The marked factor transforms under
the same permutations of rays as an unmarked one, so its first ray can still
be fixed. This gives divisibility by the full walk length after rooting.
-/

noncomputable section
namespace Turns.Reversal
open Matrix Walk MvPolynomial

namespace Differential

section Mark
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (M N : Matrix ι ι R)

/-- The position sum for a distinguished transition. -/
private def mark : ℕ → Matrix ι ι R
  | 0 => 0
  | n + 1 => N * M ^ n + M * mark n

private theorem trace_mark (n k : ℕ) :
    (mark M N (n + 1) * M ^ k).trace = (n + 1) • (N * M ^ (n + k)).trace := by
  induction n generalizing k with
  | zero => simp [mark]
  | succ n ih =>
    rw [mark, add_mul, trace_add, Matrix.mul_assoc, ← pow_add,
      Matrix.mul_assoc, trace_mul_comm M, Matrix.mul_assoc, ← pow_succ,
      ih (k + 1), Nat.succ_add, succ_nsmul _ (n + 1), add_comm]
    rfl

end Mark

section Partial
variable {σ R : Type*} [CommRing R] (U : Blocks (MvPolynomial σ R)) (j : σ)

def diffBlocks : Blocks (MvPolynomial σ R) :=
  fun u v => (U u v).map (pderiv j)

private theorem pderiv_walks (n : ℕ) (i k : State) (d : Site) :
    pderiv j (walks U n i k d) =
      (mark (symbol U) (symbol (diffBlocks U j)) n i k).coeff d := by
  induction n generalizing i d with
  | zero => simp [walks, mark, apply_ite (pderiv j)]
  | succ n ih =>
    rw [walks, map_sum, mark, Matrix.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Matrix.mul_apply, Matrix.mul_apply, coeff_at_sum, coeff_at_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pderiv_mul, ih, symbol, diffBlocks, Matrix.of_apply, Matrix.map_apply,
      AddMonoidAlgebra.coeff_single_mul_apply]
    rw [← walks_eq]
    rfl

theorem pderiv_moment (n : ℕ) :
    pderiv j (moment U (n + 1)) =
      ((n+1 : ℕ) : MvPolynomial σ R) *
      (symbol (diffBlocks U j) * symbol U ^ n).trace.coeff 0 := by
  have ht := trace_mark (symbol U) (symbol (diffBlocks U j)) n 0
  simp only [pow_zero, mul_one, Nat.add_zero] at ht
  rw [moment_walks, map_sum]
  simp only [pderiv_walks]
  rw [← coeff_at_sum]
  change (mark (symbol U) _ _).trace.coeff 0 = _
  rw [ht, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, nsmul_eq_mul]

end Partial

variable {R : Type*} [CommRing R]

/-- Root the distinguished factor at ray `u`, then follow unmarked factors. -/
def returnSum (V U : Blocks R) (n : ℕ) (u : Ray) : R :=
  ∑ v : Ray, (V u v * walkBlock U n v u (-step u)).trace

theorem marked_ct (V U : Blocks R) (n : ℕ) :
    (symbol V * symbol U ^ n).trace.coeff 0 = ∑ u : Ray, returnSum V U n u := by
  rw [Matrix.trace, coeff_at_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hs (i j : State) : symbol V i j =
      AddMonoidAlgebra.single (step i.1) (V i.1 j.1 i.2 j.2) := rfl
  unfold returnSum
  simp only [Matrix.diag_apply, Matrix.mul_apply, coeff_at_sum,
    Fintype.sum_prod_type (α₁ := Ray) (α₂ := Fin 2),
    hs, Matrix.of_apply, AddMonoidAlgebra.coeff_single_mul_apply, add_zero,
    Matrix.trace, walkBlock, walks_eq]
  rw [Finset.sum_comm]


/-- A spatial symmetry of a transition table acts on every displacement. -/
theorem walkBlock_symmetry (g : Cube.G) (U : Blocks R)
    (h : ∀ u v, U (Cube.rayPerm g u) (Cube.rayPerm g v) = U u v) (n : ℕ)
    (u v : Ray) (d : Site) :
    walkBlock U n (Cube.rayPerm g u) (Cube.rayPerm g v) (Cube.sitePerm g d) =
      walkBlock U n u v d := by
  induction n generalizing u d with
  | zero =>
    simp only [walkBlock_zero, (Cube.rayPerm g).injective.eq_iff,
      EmbeddingLike.map_eq_zero_iff]
  | succ k ih =>
    rw [walkBlock_succ, walkBlock_succ]
    symm
    apply Fintype.sum_equiv (Cube.rayPerm g)
    intro w
    rw [h, Cube.step_rayPerm, ← map_neg, ← map_add, ih]

theorem returnSum_symmetry (g : Cube.G) (V U : Blocks R)
    (hv : ∀ u v, V (Cube.rayPerm g u) (Cube.rayPerm g v) = V u v)
    (hu : ∀ u v, U (Cube.rayPerm g u) (Cube.rayPerm g v) = U u v)
    (n : ℕ) (u : Ray) :
    returnSum V U n u = returnSum V U n (Cube.rayPerm g u) := by
  unfold returnSum
  apply Fintype.sum_equiv (Cube.rayPerm g)
  intro v
  rw [hv, Cube.step_rayPerm, ← map_neg, walkBlock_symmetry g U hu]

theorem rooted_marked (V U : Blocks R)
    (h : ∀ u : Ray, ∃ g : Cube.G, Cube.rayPerm g u = start ∧
      (∀ v w, V (Cube.rayPerm g v) (Cube.rayPerm g w) = V v w) ∧
      (∀ v w, U (Cube.rayPerm g v) (Cube.rayPerm g w) = U v w)) (n : ℕ) :
    (symbol V * symbol U ^ n).trace.coeff 0 = 6 * returnSum V U n start := by
  have he (u : Ray) : returnSum V U n u = returnSum V U n start := by
    obtain ⟨g, hg, hv, hu⟩ := h u
    rw [returnSum_symmetry g V U hv hu n u, hg]
  rw [marked_ct]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Ray]


/-- Under any transitive action on the initial rays, differentiating a
rooted moment marks a transition and keeps the full length factor. -/
theorem rooted_partial {σ : Type*} [IsDomain R] [CharZero R] (U : Blocks (MvPolynomial σ R))
    (h : ∀ u : Ray, ∃ g : Cube.G, Cube.rayPerm g u = start ∧
      ∀ v w, U (Cube.rayPerm g v) (Cube.rayPerm g w) = U v w)
    (j : σ) (n : ℕ) (a : MvPolynomial σ R) (hm : moment U n = 6 * a) :
    (n : MvPolynomial σ R) ∣ pderiv j a := by
  have hd := congrArg (pderiv j) hm
  have h₆ : (6 : MvPolynomial σ R) ≠ 0 := by norm_num
  rw [pderiv_mul] at hd
  have h₀ : pderiv j (6 : MvPolynomial σ R) = 0 := by
    simpa using (pderiv (R := R) j).map_natCast 6
  rw [h₀, zero_mul, zero_add] at hd
  cases n with
  | zero =>
    have hz : pderiv j (moment U 0) = 0 := by
      rw [moment_walks, map_sum]
      simp only [pderiv_walks, mark, Matrix.zero_apply, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, Finset.sum_const_zero]
    rw [hz] at hd
    rw [(mul_eq_zero.mp hd.symm).resolve_left h₆]
    exact dvd_zero _
  | succ k =>
    have hboth : ∀ u : Ray, ∃ g : Cube.G, Cube.rayPerm g u = start ∧
        (∀ v w, diffBlocks U j (Cube.rayPerm g v) (Cube.rayPerm g w) = diffBlocks U j v w) ∧
        (∀ v w, U (Cube.rayPerm g v) (Cube.rayPerm g w) = U v w) := by
      intro u
      obtain ⟨g, hg, hu⟩ := h u
      exact ⟨g, hg, fun v w => by simp only [diffBlocks, hu], hu⟩
    rw [pderiv_moment, rooted_marked _ _ hboth, mul_left_comm] at hd
    exact ⟨returnSum (diffBlocks U j) U k start, mul_left_cancel₀ h₆ hd.symm⟩

end Differential

private theorem acts {R : Type*} (A B C : Mat R) (u : Ray) :
    ∃ g : Cube.G, Cube.rayPerm g u = start ∧ ∀ v w,
      rule A C (fun _ _ => B) (Cube.rayPerm g v) (Cube.rayPerm g w) =
        rule A C (fun _ _ => B) v w := by
  have hp : ∃ z : Ray, u.1 ≠ z.1 := by
    by_cases h : u.1 = 0
    · exact ⟨(1, true), by simp [h]⟩
    · exact ⟨(0, true), h⟩
  obtain ⟨v, hv⟩ := hp
  obtain ⟨g, ⟨he,_⟩, _⟩ := Cube.rotate_existsUnique hv
    (u' := start) (v' := (1,true)) (by decide)
  refine ⟨g, he, ?_⟩
  intro a b
  have hr : rev (Cube.rayPerm g a) = Cube.rayPerm g (rev a) := (Cube.rotate_rev g a).symm
  simp only [rule, hr, (Cube.rayPerm g).injective.eq_iff]

/-- All twelve entry derivatives are divisible by the walk length over ℤ. -/
theorem T_entry_dvd (i : Entry) (n : ℕ) :
    (n : Generic) ∣ pderiv i
      (eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) (T n)) :=
  Differential.rooted_partial _ (acts _ _ _) i n _ (moment_eq _ _ _ n)

end Turns.Reversal
