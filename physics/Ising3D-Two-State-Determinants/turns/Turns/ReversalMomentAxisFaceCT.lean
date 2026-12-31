import Turns.ReversalMomentAxisFaceSymbol
import Turns.ReversalMomentResidueActive

/-! # Matching the face projection with two active axes -/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open LaurentPolynomial (T)
open AddMonoidAlgebra (single)
open scoped LaurentPolynomial Polynomial

variable {R : Type*} [CommRing R]

def phaseD (R : Type*) [CommRing R] : R[T;T⁻¹] := 2 - T 1 - T (-1)

theorem phaseD_ct (R : Type*) [CommRing R] (n : ℕ) :
    (phaseD R ^ n).coeff 0 = (Nat.centralBinom n : R) := by
  have he : phaseD R = T (-1) * LaurentPolynomial.C (-1) * (1 - T 1)^2 := by
    have h : T (-1) * T 1 = (1:R[T;T⁻¹]) := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    rw [phaseD, map_neg, map_one]
    linear_combination (T 1 - 2) * h
  let P : R[X] := Polynomial.C ((-1:R)^n) * (1-Polynomial.X)^(2*n)
  have hu : phaseD R ^ n = T (-(n:ℤ)) * P.toLaurent := by
    rw [he, mul_pow, mul_pow, LaurentPolynomial.T_pow, mul_neg_one, ← pow_mul,
      show P = _ from rfl, map_mul, Polynomial.toLaurent_C, map_pow, map_pow,
      map_sub, Polynomial.toLaurent_X, map_one, mul_assoc]
  have h := shifted_coeff P (-(n:ℤ)) n
  rw [neg_add_cancel] at h
  have hc := Reversal.ProjectionMoments.factor_coeff_nat (R:=R) (2*n) n
  rw [Reversal.ProjectionMoments.factor_nat] at hc
  have hp : ((1-Polynomial.X : R[X])^(2*n)).coeff n =
      (-1:R)^n * ((2*n).choose n : R) := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_sub,
       Polynomial.coe_one, Polynomial.coe_X]
    exact hc
  rw [hu,h,show P = _ from rfl,Polynomial.coeff_C_mul,hp,← mul_assoc,← sq,
    pow_right_comm,neg_one_sq,one_pow,one_mul,Nat.centralBinom_eq_two_mul_choose]

abbrev FaceRing (R : Type*) [CommRing R] := PairVars R[T;T⁻¹]

def actualFace (R : Type*) [CommRing R] : Face R (FaceRing R) :=
  ⟨(mapVars _).comp LaurentPolynomial.C, leftVar _, rightVar _, mapVars _ (phaseD R)⟩

def readPair (R : Type*) [CommRing R] (k : ℕ) : (FaceRing R)⟦X⟧ →+ R where
  toFun F := (pairProj _ (coeff k F)).coeff 0
  map_zero' := by simp
  map_add' _ _ := by simp

theorem readPair_mono (a : R) (m n l w k : ℕ) :
    let f := actualFace R
    readPair R k (C (f.ι a) * (C (f.x^m * f.y^n * f.z^l) * X^w)) =
      if k = w then a * wt R m * wt R n * (Nat.centralBinom l : R) else 0 := by
  dsimp only [readPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, actualFace, RingHom.comp_apply]
  rw [← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  split
  · rw [← map_pow]
    have hm : (mapVars R[T;T⁻¹]) (LaurentPolynomial.C a) *
        (leftVar _ ^ m * rightVar _ ^ n * mapVars _ (phaseD R ^ l)) =
        (mapVars R[T;T⁻¹]) (LaurentPolynomial.C a * phaseD R ^ l) *
          leftVar _ ^ m * rightVar _ ^ n := by rw [map_mul]; ring
    rw [hm,projection_vars]
    have hh (r : ℕ) : wt R[T;T⁻¹] r = LaurentPolynomial.C (wt R r) := by
      simp [wt, apply_ite LaurentPolynomial.C]
    rw [hh,hh,mul_right_comm _ (phaseD R ^ l),mul_right_comm _ (phaseD R ^ l),
      ← map_mul, ← map_mul, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_zero_mul,phaseD_ct]
  · simp

private theorem face_two {i : Ix} (hi : Safe i) (h : twoActive i)
    {k : ℕ} (hk : i.1.toNat = k+2) : order i = slope i - (k:ℤ) := by
  obtain ⟨h1,h2,h3⟩ := h
  rw [order, axisOrder, axisOrder, axisOrder, ite_eq_left h1, ite_eq_left h2,
    ite_eq_right (not_lt_of_ge h3), slope]
  have := hi.1
  omega

theorem readPair_single {i : Ix} (hi : Safe i) (a : R) (k : ℕ) :
    representative twoActive k (k+2) (single i a) =
      -readPair R (k+2) ((actualFace R).eval (single i a)) := by
  rw [representative_single, Face.eval_single]
  by_cases hs : slope i = 0
  · rw [ite_eq_left hs, readPair_mono]
    obtain ⟨hx,hy,hz⟩ := hi.face_signs hs
    by_cases hk : i.1.toNat = k+2
    · rw [ite_eq_left hk.symm]
      by_cases h : twoActive i
      · have he := face_two hi h hk
        rw [hs,zero_sub] at he
        rw [ite_eq_left ⟨hk,h⟩, ← he, project_single_head]
        obtain ⟨h1,h2,h3⟩ := h
        simp only [wt, lead, axisRank, ite_eq_left h1, ite_eq_left h2,
          ite_eq_right (not_lt_of_ge h3), ite_eq_right (by omega : (-i.2.2.1).toNat ≠ 0),
          ite_eq_right (by omega : (-i.2.2.2.1).toNat ≠ 0),
          show (-i.2.2.1).toNat - 1 = (-1-i.2.2.1).toNat by omega,
          show (-i.2.2.2.1).toNat - 1 = (-1-i.2.2.2.1).toNat by omega, mul_assoc]
      · unfold twoActive at h
        have hz' : i.2.2.1 = 0 ∨ i.2.2.2.1 = 0 := by omega
        rw [ite_eq_right (fun hh => h hh.2)]
        rcases hz' with hz'|hz' <;> simp [hz', wt]
    · simp [hk, Ne.symm hk]
  · rw [ite_eq_right hs, mul_zero, map_zero, neg_zero]
    split
    · next h =>
      rw [project_single_zero _ _ (show -(k:ℤ) < order i by
        rw [face_two hi h.2 h.1]
        have := hi.slope_nonneg
        omega), neg_zero]
    · rfl

theorem readPair_sum {F : Ph R} (hf : Good F) (k : ℕ) :
    representative twoActive k (k+2) F = -readPair R (k+2) ((actualFace R).eval F) := by
  have h : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single _
  rw [← h, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => readPair_single (hf i hi) _ k

theorem readPair_log [Algebra ℚ R] (p e g b : R) (m k : ℕ) :
    representative twoActive k (k+2) (coeff m (logOf (symbol 0 0 0 p e g b))) =
      -readPair R (k+2) (coeff m (logOf ((actualFace R).reduced p e g b))) := by
  rw [readPair_sum (log_support _ _ _ _ _ _ _ _), ← Face.mark_coeff, Face.mark_log_symbol]

end Turns.ReversalMoment.Cone
