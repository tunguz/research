import Turns.ReversalStraightFluxProject

/-!
# Taylor coefficients and shifts of the finite moment window

For a single monomial the clearing depth cancels. The regular Taylor
coefficient can then be read at the shifted degree, with value zero if
that degree is negative. Translation of the moment indices preserves
the sum when all discarded boundary terms vanish.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet

open scoped LaurentPolynomial
open Finset

variable {K : Type*} [CommRing K]

theorem frontCoeff_monomial_shift (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹]) :
    frontCoeff m d n (MvPolynomial.monomial u a) =
      ∑ r ∈ window d, if index u r = d then
        ((∏ j, phaseWeight m u r j : ℤ) : K) *
          (if waveCount m r ≤ n + (u 6 + activeCount m r) then
            PowerSeries.coeff (n + (u 6 + activeCount m r) - waveCount m r)
              (Decay.expand a) else 0)
      else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [frontCoeff, projected]
  have hs : (MvPolynomial.monomial u a).coeff.support = {u} :=
    Finsupp.support_single _ ha
  have hu : (MvPolynomial.monomial u a).coeff u = a := Finsupp.single_eq_same
  rw [frontCoeff, projected, hs, sum_singleton, map_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [projTerm, hu]
  split
  · rename_i h
    have h₁ := count m r
    have h₂ := congrFun h 5
    change u 5 + ∑ j, r j = d 5 at h₂
    rw [needed, hs, sup_singleton, map_mul, expand_const, PowerSeries.coeff_C_mul,
      map_mul, map_pow, expand_Y, PowerSeries.coeff_mul_X_pow']
    congr 1
    refine if_congr (by omega) ?_ rfl
    exact congrArg (fun t => PowerSeries.coeff t (Decay.expand a)) (by omega)
  · rw [map_zero, map_zero]

theorem sum_shift_window (d : Exp) (s : Extra) (f g : Extra → K)
    (h : ∀ r, f r = g (r + s))
    (hf : ∀ r, r + s ∉ window d → f r = 0)
    (hg : ∀ r, ¬ s ≤ r → g r = 0) :
    ∑ r ∈ window d, f r = ∑ r ∈ window d, g r := by
  have lhs : ∑ r ∈ (window d).filter (fun r => r + s ∈ window d), f r =
      ∑ r ∈ window d, f r :=
    sum_subset (filter_subset _ _) fun r hr hn => hf r fun h' => hn (mem_filter.mpr ⟨hr,h'⟩)
  have rhs : ∑ r ∈ (window d).filter (fun r => s ≤ r), g r =
      ∑ r ∈ window d, g r :=
    sum_subset (filter_subset _ _) fun r hr hn => hg r fun h' => hn (mem_filter.mpr ⟨hr,h'⟩)
  rw [← lhs, ← rhs]
  refine sum_bij' (fun r _ => r + s) (fun r _ => r - s) ?_ ?_ ?_ ?_ (fun r _ => h r)
  · intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).2, fun j => Nat.le_add_left _ _⟩
  · intro r hr
    obtain ⟨hw,hs⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨?_, by rwa [tsub_add_cancel_of_le hs]⟩
    rw [window, mem_Iic] at hw ⊢
    exact fun j => (Nat.sub_le _ _).trans (hw j)
  · intro r _
    exact funext fun j => Nat.add_sub_cancel _ _
  · intro r hr
    exact tsub_add_cancel_of_le (mem_filter.mp hr).2

end Turns.Reversal.Straight.Infinity.Jet
