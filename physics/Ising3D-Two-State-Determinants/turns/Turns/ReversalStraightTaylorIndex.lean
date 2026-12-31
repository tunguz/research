import Turns.ReversalStraightTaylorBlock
import Turns.ReversalStraightTaylorPanel

/-! # The hidden radial exponent on each thermal diagonal -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole Finset
open scoped LaurentPolynomial

theorem mass_eq (d : Exp) :
    Straight.Taylor.mass d = d 0 + d 1 + d 2 + d 4 + d 5 := by
  simp [Straight.Taylor.mass,Fin.sum_univ_succ]
  omega

theorem mark_eq (d : Exp) (u : Index) :
    paramIndex u = mark d ↔ u 0 = d 0 ∧ u 1 = d 1 ∧ u 2 = d 2 ∧ u 3 = d 3 ∧ u 4 = d 4 := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,DFunLike.congr_fun h 2,
      DFunLike.congr_fun h 3,DFunLike.congr_fun h 4⟩
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    simp only [paramIndex,mark,h₀,h₁,h₂,h₃,h₄]

theorem index_eq (d : Exp) (u : Index) (r : Extra) :
    index u r = d ↔ paramIndex u = mark d ∧ u 5 + ∑ j, r j = d 5 := by
  rw [mark_eq]
  constructor
  · intro h
    exact ⟨⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4⟩,congrFun h 5⟩
  · rintro ⟨⟨h₀,h₁,h₂,h₃,h₄⟩,h₅⟩
    funext j
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

theorem mass_balance {d : Exp} {u : Index} (h : paramIndex u = mark d) :
    amount u + d 5 = Straight.Taylor.mass d + u 5 := by
  rw [mass_eq,amount]
  rw [mark_eq] at h
  omega

variable {K : Type*} [CommRing K]

theorem canon_eq (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹])
    (h : paramIndex u = mark d) (h₅ : u 5 ≤ d 5) :
    canon m d n u a =
      ∑ r ∈ block (d 5 - u 5), (∏ j, (Pole.weight m j ((u (vi j):ℤ) - u (zi j)) (r j) : K)) *
        PowerSeries.coeff (n + (d 5 - u 5 + u 6)) (Decay.expand a) := by
  have hb : (window d).filter (fun r => index u r = d) = block (d 5 - u 5) := by
    ext r
    rw [mem_filter,index_eq,mem_block,and_iff_right h]
    constructor
    · intro hr; omega
    · intro hr
      refine ⟨mem_Iic.mpr (fun j => ?_),by omega⟩
      have hl := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact hl.trans (by rw [hr]; exact Nat.sub_le _ _)
  rw [canon,← sum_filter,hb]
  refine sum_congr rfl fun r hr => ?_
  rw [(mem_block _ _).mp hr]
  rw [show n + u 6 + (d 5 - u 5) = n + (d 5 - u 5 + u 6) by omega]

theorem canon_single (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹])
    (h₆ : u 6 ≤ u 5) :
    (∑ i ∈ Explicit.window (Straight.Taylor.mass d),
      if i.1.1 = amount u ∧ i.2 = u 6 ∧ paramIndex u = mark d then
        ∑ r ∈ block i.1.2, (∏ j, (Pole.weight m j ((u (vi j):ℤ) - u (zi j)) (r j) : K)) *
          PowerSeries.coeff (n + Explicit.move i) (Decay.expand a)
      else 0) = canon m d n u a := by
  by_cases h : paramIndex u = mark d
  · have he := mass_balance h
    by_cases h₅ : u 5 ≤ d 5
    · have hi : (⟨(amount u,d 5 - u 5),u 6⟩:Explicit.Idx)
          ∈ Explicit.window (Straight.Taylor.mass d) := by
        rw [Explicit.index_iff]
        dsimp only
        exact ⟨by omega, h₆.trans (Nat.le_add_left _ _)⟩
      rw [sum_eq_single_of_mem _ hi]
      · rw [ite_eq_left ⟨rfl,rfl,h⟩,canon_eq m d n u a h h₅]
        rfl
      · rintro ⟨⟨ν,r⟩,j⟩ hi' hne
        rw [Explicit.index_iff] at hi'
        apply ite_eq_right
        dsimp only at *
        rintro ⟨rfl,rfl,_⟩
        have hr : r = d 5 - u 5 := by omega
        exact hne (by rw [hr])
    · rw [sum_eq_zero,canon,sum_eq_zero]
      · intro r _
        exact ite_eq_right (fun hh => by have := (index_eq _ _ _).mp hh; omega)
      · intro i hi
        rw [Explicit.index_iff] at hi
        exact ite_eq_right (by omega)
  · simp [canon,index_eq,h]

end Turns.Reversal.Straight.Infinity.Jet
