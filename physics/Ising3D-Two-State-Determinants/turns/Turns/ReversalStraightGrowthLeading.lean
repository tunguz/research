import Turns.ReversalStraightGrowthHead
import Turns.ReversalStraightGrowthFiniteSum

/-! # All active positive moment orders miss the highest degree -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {x : K[T;T⁻¹]} {m n : ℕ}

theorem Cut.head_euler (h : Cut n x) :
    head n (Jet.euler x) = (n:K)*head n x := by
  have hs (a : K) (i : ℤ) :
      (LaurentPolynomial.C a * LaurentPolynomial.T i).coeff n =
        if i = (n:ℤ) then a else 0 := by
    rw [← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  rw [Jet.euler,head_sum]
  have hz (i : ℤ) (hi : i ∈ x.coeff.support) :
      head n (LaurentPolynomial.C ((i:K)*x.coeff i) * (LaurentPolynomial.T i -
      LaurentPolynomial.T (i-1))) = if i = (n:ℤ) then (n:K)*head n x else 0 := by
    have hi' := le_of_not_gt (fun hi' => Finsupp.mem_support_iff.mp hi (h _ hi'))
    rw [head,mul_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hs,hs,
      ite_eq_right (by omega : i-1 ≠ (n:ℤ)),sub_zero]
    split
    · subst i; rw [head,Int.cast_natCast,mul_left_comm]
    · rw [mul_zero]
  rw [sum_congr rfl hz,sum_ite_eq']
  split
  · rfl
  · rename_i hn
    simp [head,Finsupp.notMem_support_iff.mp hn]

theorem Cut.head_high {K : Type*} [NormedField K] {f : Exp → K[T;T⁻¹]} {d : Exp}
    (h : Cut n (f d)) : high f n d = head n (f d) := by
  let q : Polynomial K := 1 - Polynomial.X
  let p := LaurentPolynomial.trunc (f d)
  have he : q = -(Polynomial.X - Polynomial.C (1:K)) := by simp [q]
  have hq : q.natDegree = 1 := by rw [he,Polynomial.natDegree_neg,Polynomial.natDegree_X_sub_C]
  have hp : p.natDegree ≤ n := h.trunc
  rw [high,regular,Decay.expand_toLaurent,Polynomial.coeff_coe]
  change (p.comp q).coeff n = (-1:K)^n * p.coeff n
  rcases hp.eq_or_lt with h|h
  · subst n
    have hh := Polynomial.coeff_comp_degree_mul_degree (p:=p) (q:=q) (by omega)
    rw [hq,mul_one] at hh
    rw [hh]
    rw [he,Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_X_sub_C,mul_comm]; rfl
  · have hle : (p.comp q).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_comp_le.trans (by simp [hq])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hle.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h,mul_zero]


theorem head_projTerm {f : Ring K} (h : Good f) (d : Exp) (k : ℕ)
    (hk : needed d f ≤ k) (u : Index) (hu : u ∈ f.coeff.support) (r : Extra) :
    head (main d + k) (projTerm k m d f u r) =
      if index u r = d ∧ activeCount m r = 0 then
        ((∏ j, phaseWeight m u r j : ℤ):K) * (leading K f).coeff u else 0 := by
  rw [projTerm,leading_coeff]
  by_cases he : index u r = d
  · subst d
    rw [ite_eq_left rfl,head_scale]
    have h₀ := le_sup (f:=fun u : Index => u 6) hu
    have h₁ := count m r
    have hk' : u 5 + (∑ j, r j) + u 6 ≤ k := (Nat.add_le_add_left h₀ _).trans hk
    have heq : main (index u r) = u 0 + u 1 + u 2 + (u 5 + ∑ j, r j) := rfl
    by_cases hc : activeCount m r = 0
    · rw [ite_eq_left ⟨rfl,hc⟩]
      have he' : main (index u r) + k =
          wd u + (k + waveCount m r - (u 6 + activeCount m r)) := by
        rw [heq,wd]
        omega
      rw [he',(h u).head_mul (Cut.yp _),head_yp,mul_one]
    · rw [ite_eq_right (fun a => hc a.2),((h u).mul (Cut.yp _)).head_zero,mul_zero]
      rw [heq,wd]
      omega
  · rw [ite_eq_right he,head_zero,ite_eq_right (fun h => he h.1)]

theorem head_projected {f : Ring K} (h : Good f) (d : Exp) {k : ℕ}
    (hk : needed d f ≤ k) :
    head (main d + k) (projected k m d f) =
      ∑ u ∈ f.coeff.support, ∑ r ∈ window d,
        if index u r = d ∧ activeCount m r = 0 then
          ((∏ j, phaseWeight m u r j : ℤ):K) * (leading K f).coeff u else 0 := by
  rw [projected,head_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [head_sum]
  exact sum_congr rfl fun r _ => head_projTerm h d k hk u hu r

theorem leading_support (f : Ring K) : (leading K f).coeff.support ⊆ f.coeff.support := by
  intro u hu
  by_contra h
  apply Finsupp.mem_support_iff.mp hu
  rw [leading_coeff,Finsupp.notMem_support_iff.mp h,head_zero]

end Turns.Reversal.Straight.Infinity.Jet
