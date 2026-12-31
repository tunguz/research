import Turns.ReversalMomentMonoRead
import Turns.ReversalMomentMonoInactive
import Turns.ReversalMomentResidueSingleDefs

/-!
# Exact one-axis projection at weight k+1

On a monomial with one active axis, the boundary value in the cone
forces equality of the pole order. On the leading face the two inactive
constant terms factor. The power of Y records the first denominator's
negative exponent, and the power of X records the parameter weight.
-/
noncomputable section
namespace Turns.ReversalMoment.Mono
open PowerSeries Cone
open AddMonoidAlgebra (single)
open scoped Polynomial

def face (R : Type*) [CommRing R] : SingleFace R ((Plane R)[X]) :=
  SingleFace.polynomial (algebraMap R (Plane R)) (d₂ R) (d₃ R)

variable {R : Type*} [CommRing R]

def inactiveCT : Plane R →+ R where
  toFun F := F.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem face_read (a : R) (m n l w k : ℕ) :
    let f := face R
    readSeries inactiveCT k (C (f.ι a) *
      (C (f.Y^m * f.d₂^n * f.d₃^l) * X^w)) =
      if k = w then (Nat.centralBinom (m-1) : R) *
        (a * ((Nat.centralBinom n : R) * (Nat.centralBinom l : R))) else 0 := by
  dsimp only [face, SingleFace.polynomial, RingHom.comp_apply]
  rw [readSeries_C]
  rw [show algebraMap R (Plane R) a = single 0 a from rfl]
  rw [← ct_planes_mul]
  rfl

private theorem face_order {i : Ix} (hi : Safe i) (h : oneActive i)
    {k : ℕ} (hk : i.1.toNat = k+1) : order i = slope₁ i - (k : ℤ) := by
  obtain ⟨h1,h2,h3⟩ := h
  rw [Cone.order, axisOrder, axisOrder, axisOrder, ite_eq_left h1,
    ite_eq_right (not_lt_of_ge h2), ite_eq_right (not_lt_of_ge h3), slope₁]
  have := hi.1
  omega

theorem read_single {i : Ix} (hi : Safe i) (a : R) (k : ℕ) :
    representative oneActive k (k+1) (single i a) =
      -readSeries inactiveCT (k+1) ((face R).eval (single i a)) := by
  rw [representative_single, SingleFace.eval_single]
  by_cases hs : slope₁ i = 0
  · rw [ite_eq_left hs, face_read]
    obtain ⟨hx,hy,hz⟩ := hi.single_signs hs
    by_cases hk : i.1.toNat = k+1
    · have h : oneActive i := by
        have := hi.2.1
        unfold slope₁ at hs
        exact ⟨by omega, hy, hz⟩
      have he := face_order hi h hk
      rw [hs,zero_sub] at he
      rw [ite_eq_left hk.symm,ite_eq_left ⟨hk,h⟩,← he,project_single_head]
      obtain ⟨h1,h2,h3⟩ := h
      simp only [lead,axisRank,ite_eq_left h1,ite_eq_right (not_lt_of_ge h2),
        ite_eq_right (not_lt_of_ge h3),
        show (-i.2.2.1).toNat - 1 = (-1-i.2.2.1).toNat by omega]
      ring
    · simp [hk, Ne.symm hk]
  · rw [ite_eq_right hs,mul_zero,map_zero,neg_zero]
    split
    · next h =>
      rw [project_single_zero _ _ (show -(k:ℤ) < order i by
        rw [face_order hi h.2 h.1]
        have := hi.slope₁_nonneg
        omega), neg_zero]
    · rfl

theorem mono_sum {F : Ph R} (hf : Good F) (k : ℕ) :
    representative oneActive k (k+1) F =
      -∑ᶠ j : ℕ, (Nat.centralBinom (j-1) : R) *
        ((coeff (k+1) ((face R).eval F)).coeff j).coeff 0 := by
  change _ = -readSeries inactiveCT (k+1) ((face R).eval F)
  have h : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single _
  rw [← h, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => read_single (hf i hi) _ k

theorem mono_finite {F : Ph R} (k : ℕ) :
    (Function.support (fun j : ℕ => (Nat.centralBinom (j-1) : R) *
      ((coeff (k+1) ((face R).eval F)).coeff j).coeff 0)).Finite :=
  read_finite inactiveCT _

theorem mono_bound {F : Ph R} (hf : Good F) (k j : ℕ) (hj : 2*j < k+1) :
    (coeff (k+1) ((face R).eval F)).coeff j = 0 := by
  have h : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single _
  rw [← h,map_sum,map_sum,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [SingleFace.eval_single]
  split
  · rename_i hs
    rw [← mul_assoc,← map_mul,coeff_C_mul_X_pow]
    split
    · rename_i hw
      have hτ := (hf i hi).2.1
      have hj' : (-i.2.2.1).toNat ≠ j := by
        unfold slope₁ at hs
        omega
      have he (m n l : ℕ) (a : R) : (face R).ι a *
          ((face R).Y^m * (face R).d₂^n * (face R).d₃^l) =
          Polynomial.C ((single 0 a) * d₂ R ^ n * d₃ R ^ l) * Polynomial.X^m := by
        dsimp only [face,SingleFace.polynomial,RingHom.comp_apply]
        rw [show algebraMap R (Plane R) a = single 0 a from rfl,map_mul,map_mul,map_pow,map_pow]
        ring
      rw [he,Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega)]
    · simp
  · simp

end Turns.ReversalMoment.Mono
