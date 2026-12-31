import Turns.ReversalStraightMarkRows

/-! # Reading the second expansion at a fixed x-degree

Take Laurent coefficients by a finite sum over the powers of x produced
by the determinant and active moments, followed by ordinary nonnegative
series coefficients of τ and the three ray moments. The proof identifies
this operation with the canonical common-denominator calculation.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset
open scoped LaurentPolynomial Polynomial PowerSeries

variable {K : Type*} [CommRing K]

def read (j : ℤ) (G : K⟦X⟧) : K[T;T⁻¹] →+ K where
  toFun f := f.coeff.sum fun i x => if i ≤ j then x * PowerSeries.coeff (j-i).toNat G else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> intros <;> split <;> simp [add_mul]

theorem read_mono (j : ℤ) (G : K⟦X⟧) (i : ℤ) (x : K) :
    read j G (LaurentPolynomial.C x * LaurentPolynomial.T i) =
    if i ≤ j then x * PowerSeries.coeff (j-i).toNat G else 0 := by
  rw [←LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.single i x).coeff.sum (fun i x =>
    if i ≤ j then x * PowerSeries.coeff (j-i).toNat G else 0) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem read_shift (j : ℤ) (G : K⟦X⟧) (f : K[T;T⁻¹]) (n : ℤ) :
    read (j+n) G (f * LaurentPolynomial.T n) = read j G f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [add_mul,map_add,hf,hg,map_add]
  | C_mul_T i x =>
    rw [mul_assoc,← LaurentPolynomial.T_add,read_mono,read_mono]
    simp

theorem read_poly (j : ℕ) (G : K⟦X⟧) (P : K[X]) :
    read j G P.toLaurent = PowerSeries.coeff j ((P:K⟦X⟧)*G) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.coe_add,add_mul,map_add]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T,read_mono,←Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    simp [mul_ite]

def ray (K : Type*) [CommRing K] (u : Deg) : K⟦X⟧ :=
  (1-PowerSeries.X)^u.2.1 * ∏ i, ProjectionMoments.omegaSeries K (u.2.2 i)

def observe (d : Exp) (j : ℕ) : Rep K[T;T⁻¹] →+ K where
  toFun f := f.coeff.sum fun u x => if u.1 = d then read j (ray K u) x else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> intros <;> split <;> simp

theorem observe_single (d : Exp) (j : ℕ) (u : Deg) (x : K[T;T⁻¹]) :
    observe d j (AddMonoidAlgebra.single u x) =
      if u.1 = d then read j (ray K u) x else 0 := by
  change (AddMonoidAlgebra.single u x).coeff.sum
    (fun u x => if u.1 = d then read j (ray K u) x else 0) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem sum_project {A B : Type*} [CommRing A] [CommRing B] (φ : A → B) (hφ : φ 0 = 0)
    (f : Rep A) :
    Mark.project φ hφ f =
    ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (φ (f.coeff u)) := by
  have hs : (Mark.project φ hφ f).coeff.support ⊆ f.coeff.support := by
    intro u hu
    by_contra hn
    apply Finsupp.mem_support_iff.mp hu
    rw [project_coeff,Finsupp.notMem_support_iff.mp hn,hφ]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (Mark.project φ hφ f)]
  rw [Finsupp.sum_of_support_subset _ hs _ (by intros; simp)]
  simp only [project_coeff]

theorem observe_lift (k r : ℕ) (F : Rep (Coeff K)) (d : Exp) (j : ℕ) :
    observe d j (lift K k r F) =
      ∑ u ∈ F.coeff.support, if (bump r).1 + u.1 = d then
        ∑ e ∈ (F.coeff u).coeff.support, read j (ray K u)
          (multiplier K k r e * (F.coeff u).coeff e) else 0 := by
  rw [lift,sum_project,mul_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [AddMonoidAlgebra.single_mul_single,one_mul,observe_single]
  have he : ray K (bump r + u) = ray K u := by
    simp [ray,bump]
  rw [he,Prod.fst_add]
  split
  · change read j (ray K u) ((F.coeff u).coeff.sum fun e a => multiplier K k r e * a) = _
    rw [Finsupp.sum,map_sum]
  · rfl

section Moment
variable {A : Type*} [NormedField A]

theorem moment_eq (f : Rep A[T;T⁻¹]) (d : Exp) (j : ℕ) :
    Infinity.moment f d j = observe d j f := by
  rw [Infinity.moment,Infinity.phaseRow,map_sum,clear_support]
  change _ = ∑ u ∈ f.coeff.support,
    if u.1 = d then read j (ray A u) (f.coeff u) else 0
  refine sum_congr rfl fun u _ => ?_
  split
  · rw [mul_assoc]
    change PowerSeries.coeff (j+shift f) ((↑((clear f).coeff u) : A⟦X⟧) * ray A u) = _
    rw [← read_poly (j+shift f) (ray A u) ((clear f).coeff u),
      clear_coeff,Nat.cast_add,read_shift]
  · exact map_zero _

theorem moment_row (n t : ℕ) (d : Exp) (j : ℕ) :
    Infinity.moment (row A n t) d j =
      ∑ k ∈ range 4, ∑ r ∈ range n,
      ∑ u ∈ (raw A k n t).coeff.support, if (bump r).1 + u.1 = d then
        ∑ e ∈ ((raw A k n t).coeff u).coeff.support, read j (ray A u)
          (multiplier A k r e * ((raw A k n t).coeff u).coeff e) else 0 := by
  rw [moment_eq,row]
  simp only [map_sum,observe_lift]

end Moment
end Turns.Reversal.Straight.Mark.Projection

