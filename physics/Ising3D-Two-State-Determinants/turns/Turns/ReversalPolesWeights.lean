import Turns.ReversalPolesReduce
import Mathlib.RingTheory.MvPolynomial.Expand

/-! # Homogeneity survives elimination and the characteristic-three roots -/
noncomputable section
namespace Turns.Reversal.Poles
open MvPolynomial

theorem insert_weight (i : Fin 9) : IsWeightedHomogeneous weight (insert i) (wt i) := by
  fin_cases i
  · exact isWeightedHomogeneous_X ℤ weight 0
  · exact isWeightedHomogeneous_X ℤ weight 1
  · simpa [insert,wt,weight] using (isWeightedHomogeneous_X ℤ weight 2).C_mul 2
  · exact isWeightedHomogeneous_X ℤ weight 3
  · exact isWeightedHomogeneous_X ℤ weight 4
  · simpa [insert,wt,weight] using ((isWeightedHomogeneous_X ℤ weight 2).pow 2).C_mul 2
  · exact isWeightedHomogeneous_X ℤ weight 5
  · exact isWeightedHomogeneous_X ℤ weight 6
  · exact isWeightedHomogeneous_X ℤ weight 7

theorem insert_homogeneous {n : ℕ} {f : Reversal.Poly} (h : IsWeightedHomogeneous wt f n) :
    IsWeightedHomogeneous weight (eval₂Hom C insert f) n := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; intro d hd; simp at hd
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d c hw =>
    rw [← hw, eval₂Hom_monomial, Finsupp.weight_apply]
    apply IsWeightedHomogeneous.C_mul
    exact IsWeightedHomogeneous.prod d.support _ (fun i => d i • wt i)
      (fun i _ => (insert_weight i).pow (d i))

theorem reduced_weight (n : ℕ) :
    IsWeightedHomogeneous weight (MvPolynomial.map (Int.castRingHom (ZMod 3)) (reduced n)) n := by
  intro d hd
  exact insert_homogeneous (T_homogeneous n) (mem_support_iff.mp <|
    support_map_subset _ _ (mem_support_iff.mpr hd))

theorem Decoded.homogeneous {U : ZPoly} {R : ℕ → Poly}
    (h : Decoded U R) : OrdinaryHomogeneous R := by
  intro n hn hne
  have hh : IsWeightedHomogeneous weight (row R n ^ Residue.rootExponent n) n := by
    rw [h.roots n hn, ite_eq_right hne]
    exact reduced_weight n
  unfold Residue.rootExponent at hh ⊢
  split at hh
  next h₃ =>
    rw [ite_eq_left h₃]
    rw [← map_frobenius_expand, Subsingleton.elim (frobenius (ZMod 3) 3) (RingHom.id _),
      MvPolynomial.map_id] at hh
    intro d hd
    have hdd := hh (d := 3 • d) (by rwa [coeff_expand_smul _ (by decide)])
    rw [map_nsmul, smul_eq_mul] at hdd
    omega
  next h₃ =>
    rw [ite_eq_right h₃,Nat.div_one]
    rwa [pow_one] at hh

end Turns.Reversal.Poles
