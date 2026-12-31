import Turns.ReversalStraightTaylor
import Turns.ReversalStraightFirstFacePole

/-! # Retraction onto selected parameter faces of the mixed moments -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Turns.Projection Taylor

variable {R S : Type*} [CommRing R] [CommRing S]
section
variable [Algebra ℚ R] [Algebra ℚ S]

theorem row_map (f : R →+* S) (B p E q : R) (m : ℕ) (i : Mixed.Degree) :
    PowerSeries.map f (Mixed.row 1 B p E q m i) =
      Mixed.row 1 (f B) (f p) (f E) (f q) m i := by
  ext1 n
  simp only [Mixed.row,Mixed.slice_coeff,coeff_map,Mixed.packed]
  rw [← coeff_map,← coeff_map,← coeff_map,← coeff_map,Jet.origin_map]
  simp only [PowerSeries.map_X, PowerSeries.map_C,map_one,map_mul]

end

def mark (w : Fin 6 → R) : Vars R →+* Vars R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (w i) * MvPolynomial.X i)

theorem mark_X (w : Fin 6 → R) (i : Fin 6) :
    mark w (MvPolynomial.X i) = MvPolynomial.C (w i) * MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem mark_C (w : Fin 6 → R) (c : R) :
    mark w (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem coeff_mark (w : Fin 6 → R) (p : Vars R) (d : Mon) :
    (mark w p).coeff d = (∏ i, w i ^ d i) * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hm : mark w (MvPolynomial.monomial e c) =
        MvPolynomial.C (∏ i, w i ^ e i) * MvPolynomial.monomial e c := by
      rw [mark,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,MvPolynomial.monomial_eq,
        Finsupp.prod_pow]
      simp only [mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod]
      rw [mul_left_comm]
    rw [hm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    split
    · subst e; rfl
    · simp
  | add p q hp hq => simp [hp,hq,mul_add]

theorem pick_mark (w : Fin 6 → R) (d : Exp) (hw : ∀ i, d i ≠ 0 → w i = 1)
    (f : (Vars R)⟦X⟧) :
    pick (Finsupp.equivFunOnFinite.symm d) (PowerSeries.map (mark w) f) =
      pick (Finsupp.equivFunOnFinite.symm d) f := by
  ext1 j
  rw [pick_coeff,pick_coeff,coeff_map,coeff_mark]
  have h : ∏ i, w i ^ (Finsupp.equivFunOnFinite.symm d) i = 1 := by
    apply Finset.prod_eq_one
    intro i _
    change w i ^ d i = 1
    by_cases hi : d i = 0
    · rw [hi,pow_zero]
    · rw [hw _ hi,one_pow]
  rw [h,one_mul]

variable (K : Type*) [NormedField K] [CharZero K]

theorem pick_q (m : ℕ) (i : Mixed.Degree) :
    Taylor.pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (Taylor.select i * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K i m) =
    Taylor.pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (Taylor.select i * MvPolynomial.C ((6:K)⁻¹)) *
        Mixed.row 1 0 0 0 (MvPolynomial.X 4) m (i.1,i.2.2,i.2.1)) := by
  let w : Fin 6 → K := ![0,0,1,0,1,1]
  have hw (j : Fin 6) (hj : q2Index j ≠ 0) : w j = 1 := by
    fin_cases j <;> simp_all [q2Index,w]
  rw [← pick_mark w q2Index hw,map_mul,map_C,Taylor.face,row_map]
  simp [Taylor.select,w,map_mul,mark_X,mark_C,map_ofNat (mark w) 2]

end Turns.Reversal.Straight.First.Face

