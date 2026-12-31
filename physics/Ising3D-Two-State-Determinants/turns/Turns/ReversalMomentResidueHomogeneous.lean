import Turns.ReversalMomentExactTraceIntegral
import Turns.ReversalMomentTwist

/-!
# Homogeneous rows of the log Laurent expansion

Rescaling the outer parameter multiplies its m-th row by the m-th power
of the scale. This comparison is per row, before evaluation of the series.
It identifies the logarithmic data for the integral marker with the raw
logarithm at the original parameters.
-/
noncomputable section
namespace Turns.ReversalMoment
open PowerSeries LastPole.Tensor Reversal.Poles
open scoped LaurentPolynomial

namespace Cone

variable {K : Type*} [Field K]

theorem rescale_scalar (t x : K) : rescale (α t) (scalar x) = scalar (t*x) := by
  ext1 n
  rw [coeff_rescale, ← cw, coeff_C_mul]
  rw [scalar, ← pow_one X, coeff_C_mul_X_pow]
  split
  · subst n
    rw [pow_one]
  · rw [mul_zero,mul_zero]

theorem rescale_v (t : K) (i : Ix) : rescale (α t) (v i) = v i := by
  ext1 n
  rw [coeff_rescale,v,coeff_C]
  split
  · subst n
    rw [pow_zero,one_mul]
  · rw [mul_zero]

theorem rescale_symbol (t x j q p e g b : K) :
    rescale (α t) (symbol x j q p e g b) = symbol (t*x) (t*j) (t*q) (t*p) (t*e) (t*g) (t*b) := by
  simp only [symbol,numerator,core,Hn,Un,Dx,Wn,Δ,D,invD,w,τ,map_add,map_mul,
    map_sub,map_pow,map_one,map_ofNat,rescale_scalar,rescale_v]

theorem project_scalar (t : K) (f : Ph K) :
    project (α t * f) = LaurentPolynomial.C t * project f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | single i a => rw [α_mul,project_single,project_single,map_mul,mul_assoc]

variable [CharZero K]

theorem log_rescale {R : Type*} [CommRing R] [Algebra ℚ R] (t : R)
    (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    logOf (rescale t f) = rescale t (logOf f) := by
  ext1 n
  have hc : constantCoeff (1-rescale t f) = 0 := by
    rw [map_sub,map_one,← coeff_zero_eq_constantCoeff_apply (rescale t _),
      coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hf,sub_self]
  have h₁ := Axis.coeff_log_complement _ hc n
  have h₂ := Axis.coeff_log_complement (1-f) (by simp [hf]) n
  rw [sub_sub_cancel] at h₁ h₂
  rw [coeff_rescale,h₁,h₂,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← map_one (rescale t), ← map_sub, ← map_pow, coeff_rescale,mul_left_comm, map_one]

theorem raw_scale (t x j q p e g b : K) (m : ℕ) :
    raw (t*x) (t*j) (t*q) (t*p) (t*e) (t*g) (t*b) m =
      LaurentPolynomial.C (t^m) * raw x j q p e g b m := by
  rw [raw, ← rescale_symbol,log_rescale _ _ (symbol_const _ _ _ _ _ _ _),
    coeff_rescale,α_pow, project_scalar,raw,mul_left_comm]

end Cone

namespace Marker
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {r j q p e g b : K}

theorem raw_log (M : Marker (point r j q p e g b)) (hc : Centered M) (m : ℕ) :
    (M.logData hc).f m = Cone.raw (1-2*r) j q p e g b m := by
  obtain ⟨x,j',q',p',e',g',b',hx,hj,hq,hp,he,hg,hb,h⟩ := M.formula hc
  have hs := Cone.raw_scale M.t (x:K) j' q' p' e' g' b' m
  rw [hx,hj,hq,hp,he,hg,hb] at hs
  rw [h m, hs, Cone.raw, ← mul_assoc, ← map_mul]
  congr 2
  ring

theorem raw_bound (M : Marker (point r j q p e g b)) (hc : Centered M)
    (h3 : ‖(3:K)‖ < 1) (m k : ℕ) (hk : ¬ 3 ∣ k) :
    ‖(Cone.raw (1-2*r) j q p e g b m).coeff (-(k:ℤ))‖ ≤ ‖M.t‖^m := by
  obtain ⟨x,j',q',p',e',g',b',hx,hj,hq,hp,he,hg,hb,_⟩ := M.formula hc
  have hs := Cone.raw_scale M.t (x:K) j' q' p' e' g' b' m
  rw [hx,hj,hq,hp,he,hg,hb] at hs
  rw [hs,show LaurentPolynomial.C (M.t^m) = AddMonoidAlgebra.single (0:ℤ) (M.t^m) by rfl,
    AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero,zero_add,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (Cone.raw_integral h3 x j' q' p' e' g' b' m k hk)

end Marker
end Turns.ReversalMoment
