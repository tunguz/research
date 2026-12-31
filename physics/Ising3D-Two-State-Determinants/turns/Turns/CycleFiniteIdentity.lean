import Turns.CycleFiniteClean
import Turns.CycleFiniteSound
import Turns.CycleFiniteFormula

/-!
# Soundness with respect to the cyclic equations

The rooted rows are substituted as polynomials. The only generator in
addition to a row of the stated ideal is c in the two c=0 calculations.
-/
namespace Turns.CycleFinite
open Residue MvPolynomial
noncomputable section

private theorem three_eq : (3 : Poly) = 0 := by
  have h : ((3 : ℕ) : Poly) = 0 := by
    rw [← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly), CharP.cast_eq_zero, map_zero]
  simpa using h

theorem two_eq : (2 : Poly) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  norm_num
  exact three_eq

private theorem cast_target (q : ℤ) (n : ℕ) :
    ((targetInt q n : ℤ) : Poly) = C (target q n) := by
  simp only [targetInt, target]
  split <;> rw [map_intCast]

private theorem cast_mod (r : ℤ) : (((r%3).toNat : ℕ) : Poly) = (r : Poly) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ r%3), Int.emod_def,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have h3 : (3 : Poly) = 0 := by exact three_eq
  simp [h3]

private theorem replacement_eq (q : ℤ) :
    (replacement q).poly = substitute q .d := by
  simp only [replacement, Formula.poly, term, substitute, remainder₆, cast_mod,
    cast_target, pow_zero, pow_one, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_one, two_eq]
  ring

private theorem expand_eq (q : ℤ) (n : ℕ) (hn : n ≤ 24) (v : Vector) (hv : v ⊆ input n) :
    (expandRow (deg n) (replacement q) v).poly =
      eval₂Hom C (substitute q) (expandRow (deg n) D v).poly := by
  induction v with
  | nil => exact (map_zero _).symm
  | cons l v ih =>
    have hl := subst_input q n hn l (hv (List.mem_cons_self ..)) (deg n - 2*l.1)
    have hD : eval₂Hom C (substitute q) D.poly = substitute q .d := by
      simp [D, Formula.poly, term]
    simp only [expandRow, Formula.poly, map_add, map_mul, map_pow, hl, hD, replacement_eq]
    exact congrArg (_ + ·) (ih (List.cons_subset.mp hv).2)

theorem gen_eq (q : ℤ) (n : ℕ) (hn : n ≤ 24) (h1 : n ≠ 1) (h6 : n ≠ 6) :
    (gen q n).poly = generator rows q n := by
  rw [gen, ite_eq_right h1, Formula.poly, expand_eq q n hn _ (by exact fun _ h => h)]
  simp only [generator, row, ite_eq_right h6, rows, Formula.poly, term, cast_mod, Int.cast_neg,
    cast_target, pow_zero, mul_one, one_mul, deg, sub_eq_add_neg, neg_mul]

/-- Orders 16, 20 and 22 can be omitted in every case. Order six
has its own expression in Residue.row. -/
def indices : List ℕ := [4,8,10,12,14,18,24]

def fitsRows (R : ℕ → Poly) := ∀ n ∈ indices, R n = rows n

def validShort (skip : ℕ) (allow : Bool) (v : Vector) : Bool :=
  v.all fun l => (allow && (l.1 == 1)) ||
    (decide (l.1 ∈ indices) && (l.1 != skip))

def rowSet (R : ℕ → Poly) (q : ℤ) (skip : ℕ) (allow : Bool) : Ideal Poly :=
  if allow then rowIdeal R q skip ⊔ Ideal.span {X .c} else rowIdeal R q skip

private theorem gen_mem {R : ℕ → Poly} (hr : fitsRows R) {q : ℤ} {skip : ℕ} {allow : Bool} {n : ℕ}
    (h : (allow = true ∧ n = 1) ∨
      (n ∈ indices ∧ n ≠ skip)) :
    (gen q n).poly ∈ rowSet R q skip allow := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hi,hs⟩
  · rw [gen, ite_eq_left rfl]
    simp only [C₁, Formula.poly, term, pow_zero, pow_one,
      mul_one, one_mul, Nat.cast_one, rowSet]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  · have hle : rowIdeal R q skip ≤ rowSet R q skip allow := by
      cases allow <;> simp [rowSet]
    have hnr := hr n hi
    simp [indices] at hi
    have h6 : n ≠ 6 := by omega
    rw [gen_eq _ _ (by omega) (by omega) h6]
    exact hle (Ideal.subset_span ⟨n,⟨by omega,by omega,by omega,hs⟩,h6,
      by simp only [generator, row, hnr]⟩)

theorem combo_mem {R : ℕ → Poly} (hr : fitsRows R) (W : ℕ) (q : ℤ) (skip : ℕ) (allow : Bool) (v : Vector)
    (h : validShort skip allow v = true) : (combo W q v).poly ∈ rowSet R q skip allow := by
  induction v with
  | nil => exact Ideal.zero_mem _
  | cons l v ih =>
    simp only [validShort, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne] at h
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (gen_mem hr h.1)) (ih h.2)

theorem checked {R : ℕ → Poly} (hr : fitsRows R) (W : ℕ) (q : ℤ) (skip : ℕ) (allow : Bool) (v : Vector)
    (goal : Formula) (w n : ℕ) (h : validShort skip allow v = true)
    (hc : (identity W q v goal).check w n = true) :
    goal.poly ∈ rowSet R q skip allow := by
  have hm := Formula.check_ok w n _ hc
  simp only [identity, numeral, Formula.poly, term, pow_zero, mul_one,
    Nat.cast_ofNat, two_eq, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hm
  rw [← hm]
  exact combo_mem hr W q skip allow v h

end
end Turns.CycleFinite
