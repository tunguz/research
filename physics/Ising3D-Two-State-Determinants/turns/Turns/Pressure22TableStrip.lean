import Turns.PressureTransferDigits
import Ising.Shared.Strips.Slices.StripEval
import Mathlib.Data.ZMod.Basic

/-!
# Strip transfer over polynomials modulo three

This specializes the single-bond update of Ising.Shared.Strips.Slices.XorConv
to one polynomial variable over the residue field. All coefficients, including
those above the eventual cutoff, are retained in this comparison.
-/

noncomputable section

namespace Turns.Pressure.Ternary
open Ising3D

def bondOp (b : Bond) (h : Finset Site → Polynomial (ZMod 3)) :
    Finset Site → Polynomial (ZMod 3) :=
  fun S ↦ h S + Polynomial.X * h (symmDiff S {b.1, b.1 + unitVec b.2})

def polyVec (W Z L : ℕ) (S : Finset Site) : Polynomial (ZMod 3) :=
  MvPolynomial.aeval (fun _ ↦ Polynomial.X) (stripVec W Z L S)

private theorem bonds_sum (bs : List Bond) (hbs : bs.Nodup)
    (h : Finset Site → Polynomial (ZMod 3)) (S : Finset Site) :
    (bs.foldl (fun h b ↦ bondOp b h) h) S =
      ∑ B ∈ bs.toFinset.powerset, (∏ _b ∈ B, Polynomial.X) * h (symmDiff S (oddSites B)) := by
  induction bs generalizing h S with
  | nil =>
    have h0 : oddSites (∅ : Finset Bond) = ∅ := by simp [oddSites, sitesOf]
    simp only [List.foldl_nil, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, one_mul, h0]
    exact congrArg h (symmDiff_bot S).symm
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hbs
    have hb' : b ∉ bs.toFinset := fun hm ↦ hb (List.mem_toFinset.mp hm)
    rw [List.foldl_cons, ih hbs, List.toFinset_cons, Finset.sum_powerset_insert hb',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hbB : b ∉ B := fun hm ↦ hb' (Finset.mem_powerset.mp hB hm)
    rw [Finset.prod_insert hbB, oddSites_insert B b hbB, ← symmDiff_assoc]
    simp only [bondOp]
    ring

theorem polyVec_succ (W Z L : ℕ) (S : Finset Site) (hS : S ⊆ crossSection W Z) :
    polyVec W Z (L+1) S = ((stripBondList W Z).foldl (fun h b ↦ bondOp b h)
      (fun T ↦ Polynomial.X ^ T.card * polyVec W Z L T)) S := by
  rw [bonds_sum _ (nodup_stripBondList W Z), toFinset_stripBondList, polyVec, stripVec]
  simp only [transferKernel, sourcePoly, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.aeval_X, polyVec]
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hodd : oddSites B ⊆ crossSection W Z := fun x hx ↦
    subset_bonds_iff.mp (Finset.mem_powerset.mp hB) x (Finset.mem_filter.mp hx).1
  have hmem : symmDiff S (oddSites B) ∈ (crossSection W Z).powerset :=
    Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans (Finset.union_subset hS hodd))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · have hc : oddSites B = symmDiff (symmDiff S (oddSites B)) S := by
      rw [symmDiff_comm S (oddSites B), symmDiff_symmDiff_cancel_right]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), mul_assoc]
  · intro T _ hne
    have hc : ¬ oddSites B = symmDiff T S := by
      intro h
      apply hne
      rw [h, symmDiff_comm T S, symmDiff_symmDiff_cancel_left]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul, zero_mul]

theorem polyVec_zero (W Z : ℕ) (S : Finset Site) :
    polyVec W Z 0 S = if S = ∅ then 1 else 0 := by
  by_cases h : S = ∅ <;> simp [polyVec, stripVec, h]

theorem polyVec_count (W Z L j : ℕ) :
    (polyVec W Z L ∅).coeff (2*j) = (isoCount L W Z j : ZMod 3) := by
  have h := congrArg (Int.castRingHom (ZMod 3)) (isoCount_eq L W Z j)
  simp only [map_natCast, isoPoly, Polynomial.finsetSum_coeff, map_sum] at h
  rw [polyVec, ← htPolynomial_box_eq_stripVec, ← h]
  simp only [htPolynomial, evenSubgraphs_eq_evenSubsets, map_sum, map_prod,
    MvPolynomial.aeval_X, Finset.prod_const, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have he := Nat.two_mul_div_two_of_even (isoPoly_even_card (mem_evenSubsets.mp hE).2)
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

end Turns.Pressure.Ternary
