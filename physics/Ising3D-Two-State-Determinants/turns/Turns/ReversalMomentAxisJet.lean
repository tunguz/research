import Turns.ReversalMomentAxisLaurentEdge
import Turns.ReversalMomentAxisLift

/-!
# Single-axis specialization through height one

The height w+u+2d₁ is nonnegative on the support cone. At height
zero or one the inactive exponents are nonnegative. Mapping height to a
square-zero element thus defines a multiplicative evaluation on the cone.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open AddMonoidAlgebra (single single_mul_single sum_coeff_single liftNC liftNC_single)

def heightOne (i : Ix) : ℤ := i.1 + i.2.1 + 2*i.2.2.1

theorem heightOne_add (i j : Ix) : heightOne (i+j) = heightOne i + heightOne j := by
  simp only [heightOne, Prod.fst_add, Prod.snd_add]
  omega

theorem Safe.heightOne_nonneg {i : Ix} (h : Safe i) : 0 ≤ heightOne i := by
  simp only [Safe, cost, heightOne] at *
  omega

theorem Safe.edge_signs {i : Ix} (h : Safe i) (hs : heightOne i ≤ 1) :
    i.2.2.1 ≤ 0 ∧ 0 ≤ i.2.2.2.1 ∧ 0 ≤ i.2.2.2.2 := by
  simp only [Safe, cost, heightOne] at *
  omega

structure Jet (R A : Type*) [CommRing R] [CommRing A] where
  ι : R →+* A
  ε : A
  nil : ε^2 = 0
  y : A
  z : A

namespace Jet

variable {R A : Type*} [CommRing R] [CommRing A] (f : Jet R A)

def eval : Ph R →+ A⟦X⟧ :=
  liftNC (C.comp f.ι).toAddMonoidHom fun j =>
    let i := j.toAdd
    C (f.ε^(heightOne i).toNat * (f.y^i.2.2.2.1.toNat * f.z^i.2.2.2.2.toNat)) * X^i.1.toNat

theorem eval_single (i : Ix) (a : R) :
    f.eval (single i a) = C (f.ι a) *
      (C (f.ε^(heightOne i).toNat * (f.y^i.2.2.2.1.toNat * f.z^i.2.2.2.2.toNat)) * X^i.1.toNat) := by
  rw [eval, liftNC_single]
  rfl

@[simp] theorem eval_zero (a : R) : f.eval (single 0 a) = C (f.ι a) := by
  simp [eval_single,heightOne]

@[simp] theorem eval_one : f.eval 1 = 1 := by
  change f.eval (single 0 1) = 1
  rw [eval_zero, map_one, map_one]

theorem eval_two {i j : Ix} (hi : Safe i) (hj : Safe j) (a b : R) :
    f.eval (single i a * single j b) = f.eval (single i a) * f.eval (single j b) := by
  rw [single_mul_single, eval_single, eval_single, eval_single, heightOne_add]
  have hi' := hi.heightOne_nonneg
  have hj' := hj.heightOne_nonneg
  rw [show (heightOne i + heightOne j).toNat =
    (heightOne i).toNat + (heightOne j).toNat by omega, pow_add]
  by_cases h : heightOne i ≤ 1
  · by_cases g : heightOne j ≤ 1
    · obtain ⟨_,hy,hz⟩ := hi.edge_signs h
      obtain ⟨_,hy',hz'⟩ := hj.edge_signs g
      have := hi.1
      have := hj.1
      simp only [Prod.fst_add,Prod.snd_add]
      rw [show (i.2.2.2.1+j.2.2.2.1).toNat = i.2.2.2.1.toNat+j.2.2.2.1.toNat by omega,
        show (i.2.2.2.2+j.2.2.2.2).toNat = i.2.2.2.2.toNat+j.2.2.2.2.toNat by omega,
        show (i.1+j.1).toNat = i.1.toNat+j.1.toNat by omega]
      simp only [map_mul, pow_add]
      ac_rfl
    · have h0 : f.ε^(heightOne j).toNat = 0 :=
        pow_eq_zero_of_le (by omega : 2 ≤ (heightOne j).toNat) f.nil
      simp [h0]
  · have h0 : f.ε^(heightOne i).toNat = 0 :=
      pow_eq_zero_of_le (by omega : 2 ≤ (heightOne i).toNat) f.nil
    simp [h0]

theorem eval_mul {P Q : Ph R} (hP : Good P) (hQ : Good Q) :
    f.eval (P*Q) = f.eval P * f.eval Q := by
  have hp : ∑ i ∈ P.coeff.support, single i (P.coeff i) = P := sum_coeff_single _
  have hq : ∑ i ∈ Q.coeff.support, single i (Q.coeff i) = Q := sum_coeff_single _
  conv_lhs => rw [← hp, ← hq]
  conv_rhs => rw [← hp, ← hq]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact f.eval_two (hP _ hj) (hQ _ hi) _ _

def mark : S R →+ A⟦X⟧⟦X⟧ where
  toFun g := PowerSeries.mk fun n => f.eval (PowerSeries.coeff n g)
  map_zero' := by ext1 n; simp
  map_add' := by intros; ext1 n; simp

@[simp] theorem mark_coeff (F : S R) (n : ℕ) :
    PowerSeries.coeff n (f.mark F) = f.eval (PowerSeries.coeff n F) :=
  coeff_mk n (fun m => f.eval (PowerSeries.coeff m F))

@[simp] theorem mark_C (P : Ph R) : f.mark (C P) = C (f.eval P) := by
  ext1 n
  rw [mark_coeff, coeff_C, coeff_C]
  split <;> simp

@[simp] theorem mark_one : f.mark 1 = 1 := by
  rw [← map_one (C : Ph R →+* S R), mark_C, eval_one, map_one]

@[simp] theorem mark_X : f.mark X = X := by
  ext1 n
  rw [mark_coeff, coeff_X, coeff_X]
  split <;> simp

theorem mark_mul {F G : S R} (hF : ConeSeries F) (hG : ConeSeries G) :
    f.mark (F*G) = f.mark F * f.mark G := by
  ext1 n
  rw [mark_coeff, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mark_coeff, mark_coeff, f.eval_mul (hF _) (hG _)]

theorem mark_pow {F : S R} (hF : ConeSeries F) (m : ℕ) : f.mark (F^m) = (f.mark F)^m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mark_one]
  | succ m ih => rw [pow_succ, pow_succ, f.mark_mul (hF.pow _) hF, ih]

theorem mark_log [Algebra ℚ R] [Algebra ℚ A] {F : S R} (hF : ConeSeries F)
    (h₀ : constantCoeff F = 1) : f.mark (logOf F) = logOf (f.mark F) := by
  have h₁ : constantCoeff (f.mark F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, mark_coeff, coeff_zero_eq_constantCoeff_apply,
      h₀, eval_one]
  ext1 n
  have h := Axis.coeff_log_complement (1-F) (by simp [h₀]) n
  have h' := Axis.coeff_log_complement (1-f.mark F) (by simp [h₁]) n
  rw [sub_sub_cancel] at h h'
  rw [mark_coeff, h, h', map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_rat_smul, ← mark_coeff,
    f.mark_pow (cone_one.sub hF), map_sub, mark_one]

end Jet
end Turns.ReversalMoment.Cone
