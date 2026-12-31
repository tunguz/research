import Turns.ReversalPolesOldWave
import Turns.ReversalPolesOldValid

/-! # The three independent Fourier coefficients of the jet -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet ProjectionMoments AddMonoidAlgebra Finset

variable {R : Type*} [CommRing R]

private def freq (w a b k : ℕ) : ℤ := (k:ℤ) - (↑(w-k):ℤ) + a - b

private def axisIndex (j : Fin 3) (w a b k : ℕ) : Exponents :=
  k • axis j + (w-k) • -axis j + a • axis j + b • -axis j

private theorem expand (j : Fin 3) (w a b : ℕ) :
    (V j + ProjectionMoments.W j)^w * V j^a * ProjectionMoments.W j^b =
      ∑ k ∈ range (w+1), single (axisIndex j w a b k) (w.choose k : R) := by
  rw [add_pow,sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro k _
  simp only [V,ProjectionMoments.W,single_pow,natCast_def,single_mul_single,one_pow,
    one_mul,mul_one,add_zero,axisIndex]

private theorem axis0 (w a b k : ℕ) :
    axisIndex 0 w a b k = (freq w a b k,0,0) := by
  simp [axisIndex,freq,ProjectionMoments.axis,sub_eq_add_neg]

private theorem axis1 (w a b k : ℕ) :
    axisIndex 1 w a b k = (0,freq w a b k,0) := by
  simp [axisIndex,freq,ProjectionMoments.axis,sub_eq_add_neg]

private theorem axis2 (w a b k : ℕ) :
    axisIndex 2 w a b k = (0,0,freq w a b k) := by
  simp [axisIndex,freq,ProjectionMoments.axis,sub_eq_add_neg]

private def oneCoeff (R : Type*) [CommRing R] (w a b : ℕ) (e : ℤ) : R :=
  ∑ k ∈ range (w+1), if freq w a b k = e then (w.choose k : R) else 0

private theorem ite3 (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S] (a b c : R) :
    (if P then (if Q then (if S then a * b * c else 0) else 0) else 0) =
      (if P then a else 0) * (if Q then b else 0) * (if S then c else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hs : S <;> simp [hp,hq,hs]

private theorem splitProd {K : Type*} [CommRing K] (u : Index) (e : Exponents) :
    (wave K u).coeff e =
      ∏ j : Fin 3, oneCoeff (MvPolynomial (Fin 5) K) (u (wi j)) (u (vi j)) (u (zi j))
        (![e.1,e.2.1,e.2.2] j) := by
  rw [wave, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [expand,oneCoeff,Finset.sum_mul,Finset.mul_sum,coeff_sum,Finset.sum_apply']
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  simp only [single_mul_single,axis0,axis1,axis2,coeff_single,Finsupp.single_apply]
  rcases e with ⟨e,f,g⟩
  simp [Prod.ext_iff,ite_and]
  exact ite3 _ _ _ _ _ _

private theorem activeCoeff {w a b : ℕ} (e : ℤ) (hw : w = 0) :
    oneCoeff R w a b e =
      if e = (a:ℤ) - b then (central w:R) else 0 := by
  simp [oneCoeff,hw,freq,central,eq_comm]

private theorem passiveCoeff {w a b : ℕ} {e : ℤ} (hv : a = 0 ∧ b = 0) (he : e = 0) :
    oneCoeff R w a b e =
      if e = (a:ℤ) - b then (central w:R) else 0 := by
  rcases hv with ⟨rfl,rfl⟩
  subst e
  unfold oneCoeff
  rw [sum_eq_single_of_mem (w/2) (mem_range.mpr (by omega))]
  · simp only [central,Nat.cast_zero,sub_zero,ite_true]
    by_cases hw : w%2=0
    · rw [ite_eq_left hw,ite_eq_left (by unfold freq; omega)]
    · rw [ite_eq_right hw,ite_eq_right (by unfold freq; omega),Nat.cast_zero]
  · intro k h hk
    rw [mem_range] at h
    exact ite_eq_right (by unfold freq; omega)

/-- Characters on active axes are retained. Each passive wave contributes
its central binomial coefficient, including zero at every odd power. -/
theorem wave_split {K : Type*} [CommRing K] {m : ℕ} {u : Index} {e : Exponents}
    (hv : Valid m u)
    (he : ∀ j : Fin 3, m ≤ j.val → ![e.1,e.2.1,e.2.2] j = 0) :
    (wave K u).coeff e =
      if e = pitch u then ((∏ j : Fin 3, central (u (wi j)) : ℕ) : MvPolynomial (Fin 5) K)
      else 0 := by
  let d : Fin 3 → ℤ := ![e.1,e.2.1,e.2.2]
  have hf (j : Fin 3) :
      oneCoeff (MvPolynomial (Fin 5) K) (u (wi j)) (u (vi j)) (u (zi j)) (d j) =
        if d j = (u (vi j):ℤ) - u (zi j) then
          (central (u (wi j)) : MvPolynomial (Fin 5) K) else 0 := by
    specialize hv j
    split at hv
    · exact activeCoeff _ hv
    · rename_i hn
      exact passiveCoeff hv (he j (le_of_not_gt hn))
  rw [splitProd]
  simp_rw [show ![e.1,e.2.1,e.2.2] = d from rfl,hf]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp [d,pitch,Prod.ext_iff,ite_and]
  symm
  exact ite3 _ _ _ _ _ _

end Turns.Reversal.Straight.Flux
