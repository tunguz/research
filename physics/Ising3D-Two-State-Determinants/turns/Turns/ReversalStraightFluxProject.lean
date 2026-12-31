import Turns.ReversalStraightFluxProjectDef
import Turns.ReversalStraightFluxCost

/-!
# Independence of the clearing depth and vanishing above a finite cost

Clearing deeper multiplies the whole Laurent polynomial by the
corresponding power of Y. On a nonzero projected term, every active
exponent is negative and every inactive exponent is twice its moment
index. Hence sufficiently costly terms vanish at fixed parameter degree,
uniformly in the Taylor coefficient.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped PowerSeries LaurentPolynomial
open PowerSeries Finset

variable {K : Type*} [CommRing K]

theorem projected_shift (m : ℕ) (d : Exp) (f : Ring K) {k : ℕ} (hk : needed d f ≤ k) :
    projected k m d f = projected (needed d f) m d f * Y K ^ (k - needed d f) := by
  rw [projected,projected,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [projTerm,projTerm]
  split
  · rename_i h
    have hf : u 6 + activeCount m r ≤ needed d f := by
      have hs := le_sup (f := fun u : Index => u 6) hu
      have h₁ := count m r
      have h₂ := congrFun h 5
      change u 5 + ∑ j, r j = d 5 at h₂
      rw [needed,add_comm (d 5)]
      exact Nat.add_le_add hs (by omega)
    rw [mul_assoc,mul_assoc,← pow_add]
    congr 3
    omega
  · rw [zero_mul]

theorem frontCoeff_eq (m : ℕ) (d : Exp) (n : ℕ) (f : Ring K) {k : ℕ} (hk : needed d f ≤ k) :
    frontCoeff m d n f = coeff (n+k) (Decay.expand (projected k m d f)) := by
  rw [frontCoeff,projected_shift m d f hk,map_mul,map_pow,expand_Y,
    coeff_mul_X_pow',ite_eq_left (by omega),show n + k - (k - needed d f) = n + needed d f by omega]

theorem projected_add (k m : ℕ) (d : Exp) (f g : Ring K) :
    projected k m d (f+g) = projected k m d f + projected k m d g := by
  unfold projected
  change ((f+g).coeff.sum fun u a => ∑ r ∈ window d, if index u r = d then
    LaurentPolynomial.C ((∏ j, phaseWeight m u r j : ℤ) : K) *
      (a * Y K ^ (k + waveCount m r - (u 6 + activeCount m r))) else 0) = _
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' ?_ ?_
  · intros; simp
  · intro u a b
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split <;> simp [add_mul,mul_add]

theorem frontCoeff_add (m : ℕ) (d : Exp) (n : ℕ) (f g : Ring K) :
    frontCoeff m d n (f+g) = frontCoeff m d n f + frontCoeff m d n g := by
  let k := needed d f + needed d g + needed d (f+g)
  rw [frontCoeff_eq m d n (f+g) (k:=k) (by unfold k; omega),
      frontCoeff_eq m d n f (k:=k) (by unfold k; omega),
      frontCoeff_eq m d n g (k:=k) (by unfold k; omega),
      projected_add,map_add,map_add]

theorem frontCoeff_sub (m : ℕ) (d : Exp) (n : ℕ) (f g : Ring K) :
    frontCoeff m d n (f-g) = frontCoeff m d n f - frontCoeff m d n g := by
  rw [eq_sub_iff_add_eq,← frontCoeff_add,sub_add_cancel]

private theorem phaseCost_le (m : ℕ) (u : Index) (r : Extra) (j : Fin 3)
    (hw : phaseWeight m u r j ≠ 0) :
    (if j.val < m then ((u (vi j):ℤ) - u (zi j)) else (u (wi j):ℤ)) ≤ 2 * r j := by
  unfold phaseWeight ProjectionMoments.Pole.weight ProjectionMoments.Pole.sign at hw
  split
  · rename_i h
    rw [ite_eq_left h,ite_eq_left h] at hw
    split at hw
    · omega
    · simp at hw
  · rename_i h
    rw [ite_eq_right h] at hw
    split at hw
    · omega
    · exact (hw rfl).elim

theorem cost_le (m : ℕ) (u : Index) (r : Extra) (hw : (∏ j, phaseWeight m u r j) ≠ 0) :
    cost m u ≤ 4 * ((∑ j, index u r j : ℕ) : ℤ) + 2 * index u r 5 := by
  have h := sum_le_sum (s := univ) (fun j _ => phaseCost_le m u r j
    (fun hj => hw (prod_eq_zero (mem_univ j) hj)))
  rw [← mul_sum,← Nat.cast_sum] at h
  rw [cost]
  have hs : (∑ j, index u r j) = u 0 + (u 1 + (u 2 + (u 3 + (u 4 + (u 5 + ∑ j, r j))))) := by
    simp [index, Fin.sum_univ_succ]
  rw [hs]
  have ht : index u r 5 = u 5 + ∑ j, r j := rfl
  omega

theorem frontCoeff_high (m : ℕ) (d : Exp) (n : ℕ) (f : Ring K)
    (h : High m (4 * ((∑ j, d j : ℕ) : ℤ) + 2 * d 5 + 1) f) :
    frontCoeff m d n f = 0 := by
  have hp (k : ℕ) : projected k m d f = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun r _ => ?_
    rw [projTerm]
    split
    · rename_i hr
      have hw : (∏ j, phaseWeight m u r j) = 0 := by
        by_contra hn
        have h₀ := cost_le m u r hn
        rw [hr] at h₀
        exact Finsupp.mem_support_iff.mp hu (h u (by omega))
      rw [hw,Int.cast_zero,map_zero,zero_mul]
    · rfl
  rw [frontCoeff,hp,map_zero,map_zero]

variable [Algebra ℚ K]

theorem coeff_numerator (d : Exp) (N n : ℕ) :
    coeff (n + depth K d N) (Decay.expand (numerator K d N)) =
      ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):K) *
        frontCoeff m d n (logarithm K m N) := by
  rw [numerator,map_sum,map_sum]
  refine sum_congr rfl fun m hm => ?_
  have h : needed d (logarithm K m N) ≤ depth K d N :=
    le_sup (f := fun j => needed d (logarithm K j N)) hm
  rw [map_mul,expand_const,coeff_C_mul,frontCoeff_eq _ _ _ _ h]

end Turns.Reversal.Straight.Infinity.Jet
