import Turns.ReversalStraightTaylorRows
import Turns.ReversalStraightTaylorTraceSum
import Turns.ReversalProjectionMomentsOrigin

/-! # The actual Laurent expansion at the first straight scale -/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Turns.Projection ReversalMixed Poles
open scoped LaurentPolynomial

variable (K : Type*) [NormedField K] [CharZero K]

def F (d : Exp) := eLaurent K (box d) d

theorem F_coeff (law : Raw.ScalarOver (Vars K)) (n : ℕ) (d : Exp) :
    coeff n (Decay.expand (F K d)) =
      (poly ((2:K)⁻¹) n).coeff (Finsupp.equivFunOnFinite.symm d) := by
  rw [F,eLaurent_expand,log_thermal _ law,coeff_sum_all]
  rfl

theorem box_zero : box 0 = {(0,0,0)} := by
  ext ⟨i,j,k⟩
  simp [mem_box,mass,and_assoc]

theorem face_origin (m : ℕ) (hm : m ≤ 3) : face K (0,0,0) m = 0 := by
  rw [face,Mixed.row,Mixed.packed]
  simp only [Nat.add_zero,ProjectionMoments.Pole.Explicit.nonnegative_zero _ _ _ _ _ _ _ m hm,
    Mixed.slice,map_zero]

theorem log_origin : logRow K (box 0) 0 = 0 := by
  rw [logRow,box_zero,Finset.sum_singleton,combined,total]
  simp [face_origin]

theorem F_zero : F K 0 = 0 := by
  apply Decay.expand_injective
  rw [F,eLaurent_expand,log_origin,map_zero,mul_zero,map_zero]

theorem log_exists_zero (d : Exp) :
    ∃ L : K[T;T⁻¹], X * derivative (Decay.expand L) = 6 * Decay.expand (F K d) ∧
      constantCoeff (Decay.expand L) = 0 := by
  have h (a : K) : Decay.expand (LaurentPolynomial.C a) = C a := by
    rw [Decay.expand,LaurentPolynomial.eval₂_C]
  refine ⟨6 * (logLaurent K (box d) d -
    LaurentPolynomial.C (constantCoeff (logRow K (box d) d))), ?_, ?_⟩
  · rw [map_mul,map_ofNat,map_sub,log_expand,F,eLaurent_expand,
      h,Derivation.leibniz,map_sub,derivative_C]
    simp only [smul_eq_mul,sub_zero]
    have h₆ : derivative (6 : K⟦X⟧) = 0 := by
      rw [← map_ofNat (C (R:=K)) 6, derivative_C]
    rw [h₆,mul_zero,add_zero,mul_left_comm]
  · rw [map_mul,map_sub,log_expand,h,map_mul,map_sub,constantCoeff_C,sub_self,mul_zero]

variable {K} [IsUltrametricDist K] {Q : ℚ}

def half (h₃ : ‖(3:K)‖ < 1) : integers K :=
  ⟨(2:K)⁻¹,show ‖(2:K)⁻¹‖ ≤ 1 by rw [norm_inv,Leading.norm_two h₃]; simp⟩

theorem half_eq (h₃ : ‖(3:K)‖ < 1) : 2 * half h₃ = 1 := by
  apply (integers K).subtype_injective
  rw [map_mul,map_ofNat,map_one]
  exact mul_inv_cancel₀ (by norm_num)

/-- The derivative is first represented by the six-parameter active-axis
sum. Only after projection is this sum identified with the integral
pressure polynomials. None of the estimates use a fixed precision. -/
def first (law : Raw.ScalarOver (Vars K)) (h₃ : ‖(3:K)‖ < 1)
    (x : RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1) :
    Expansion (chart x μ) (principal K box) (((Q:K)/2)/2) ((μ:K)*x.y) where
  F := F K
  integral d n := by
    rw [F_coeff _ law]
    exact coeff_bound (half h₃) (half_eq h₃) n d
  summed n := by
    simp_rw [F_coeff _ law]
    exact trace x μ hm n
  derivative d k := eLaurent_coeff K box d k

end Turns.Reversal.Straight.Taylor
