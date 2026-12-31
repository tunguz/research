import Turns.ReversalPolesMarkDegreeBase

/-!
# Stability of the finite marked determinant in parameter degree

The two geometric sums used to represent inverse factors have a ratio
divisible by ρ. Modulo parameter degree N their values are therefore
unchanged as soon as the truncation order reaches N.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset Tensor

variable {K R : Type*} [CommRing K] [CommRing R]
  {N n : ℕ} (φ : Rep K →+* R)

theorem geo_truncate (f : Rep K) (h : N ≤ n) (hz : (φ f)^N = 0) :
    φ (geo n f) = φ (geo N f) := by
  rw [geo,geo,map_sum,map_sum]
  symm
  refine sum_subset (range_mono h) ?_
  intro j _ hj
  rw [mem_range,not_lt] at hj
  rw [map_pow,← Nat.add_sub_of_le hj,pow_add,hz,zero_mul]

theorem determinant_map_truncate (d : Data K) (h : N ≤ n)
    (hρ : (φ (param 5))^N = 0) :
    φ (d.determinant n) = φ (d.determinant N) := by
  have hr (i : Fin 3) : φ (geo n (d.restStep i)) = φ (geo N (d.restStep i)) := by
    refine geo_truncate φ _ h ?_
    have he : d.restStep i = param 5*(C d.t*d.W i-param 5*C d.t) := by
      change param 5*C d.t*d.W i - (param 5)^2*C d.t = _
      ring
    rw [he,map_mul,mul_pow,hρ,zero_mul]
  have ha (i : Fin 3) : φ (geo n (d.actStep i)) = φ (geo N (d.actStep i)) := by
    refine geo_truncate φ _ h ?_
    have he : d.actStep i = param 5*((C d.t+1-param 5*C d.t)*C (d.u i)) := by
      change (param 5*C d.t+param 5-(param 5)^2*C d.t)*C (d.u i) = _
      ring
    rw [he,map_mul,mul_pow,hρ,zero_mul]
  have hs (i : Fin 3) : d.evalSite n φ i = d.evalSite N φ i := by
    simp only [Data.evalSite,Data.site,apply_ite φ,hr]
  have hn (i : Fin 3) : φ (d.normal n i) = φ (d.normal N i) := by
    simp only [Data.normal,apply_ite φ,ha]
  have hk (i : Fin 3) : φ (d.excessK n i) = φ (d.excessK N i) := by
    simp only [Data.excessK,Data.site,map_mul,apply_ite φ,hr]
  have hh (i : Fin 3) : φ (d.hTerm n i) = φ (d.hTerm N i) := by
    simp only [Data.hTerm,map_mul,map_add,apply_ite φ,Data.eval_H,hs,hn,hk]
  have hu (i : Fin 3) : φ (d.uTerm n i) = φ (d.uTerm N i) := by
    simp only [Data.uTerm,map_mul,map_add,apply_ite φ,Data.eval_U,hs,hn,hk]
  have hc (i j : Fin 3) : φ (d.pairTerm n i j) = φ (d.pairTerm N i j) := by
    simp only [Data.pairTerm,map_mul,Data.eval_cross,hs,hn]
  simp only [Data.determinant,tri,map_add,map_sub,map_mul,hh,hu,hc]

theorem determinant_truncate (d : Data K) (h : N ≤ n) :
    d.determinant n - d.determinant N ∈ high K N := by
  apply Ideal.Quotient.eq.mp
  apply determinant_map_truncate _ d h
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact high_pow (param_mem 5) N

theorem logSum_diff_truncate (d : Data K) (l : ℕ) (weights : ℕ → K)
    (z : Rep K) (h : N ≤ n) :
    logSum l weights (d.determinant n - z) - logSum l weights (d.determinant N - z) ∈
      high K N := by
  apply Ideal.Quotient.eq.mp
  have he := Ideal.Quotient.eq.mpr (determinant_truncate d h)
  simp only [logSum,map_sum,map_mul,map_pow,map_sub,he]

theorem logSum_truncate (d : Data K) (l : ℕ) (weights : ℕ → K) (h : N ≤ n) :
    logSum l weights (d.determinant n) - logSum l weights (d.determinant N) ∈ high K N := by
  simpa only [sub_zero] using logSum_diff_truncate d l weights 0 h

end Turns.Reversal.Straight.Mark.Projection
