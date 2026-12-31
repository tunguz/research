import Turns.ReversalStraightNormRows
import Turns.ReversalStraightConvBase

/-!
# Evaluating formal convolution identities

The only infinite rearrangement used here is summation over pairs of
parameter monomials. Each fiber of their sum is finite. We check a
uniform bound over the whole product before taking fiberwise sums.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open PowerSeries Filter Topology IsUltrametricDist Poles Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Z F : Exp → K[T;T⁻¹]} {v : Point K}

def valSeries (v : Point K) (Z : Exp → K[T;T⁻¹]) : K⟦X⟧ :=
  mk fun n => ∑' d, mono v d * coeff n (Decay.expand (Z d))

theorem Integral.sums (h : Integral Z) (hv : Small v) (i : ℕ) :
    HasSum (fun d => mono v d * coeff i (Decay.expand (Z d))) (coeff i (valSeries v Z)) := by
  rw [valSeries,coeff_mk]
  apply Summable.hasSum
  apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [mono_uniform hv he] with d hd
  rw [dist_zero_right,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h d i)).trans_lt hd

private theorem fiberSum {f : Exp × Exp → K} {a : K} (h : HasSum f a) :
    HasSum (fun d => ∑ ij ∈ expPairs d, f ij) a := by
  let g := fun ij : Exp × Exp => ij.1+ij.2
  refine (h.tsum_fiberwise g).congr_fun fun d => ?_
  have he : g ⁻¹' ({d} : Set Exp) = (expPairs d : Set (Exp × Exp)) := by
    ext ij
    simp [g,eq_comm]
  rw [he]
  exact ((expPairs d).hasSum f).tsum_eq.symm

theorem Integral.pairs (h : Integral Z) (hF : Integral F) (hv : Small v) (i j : ℕ) :
    HasSum (fun d => mono v d * ∑ ab ∈ expPairs d,
        coeff i (Decay.expand (Z ab.1)) * coeff j (Decay.expand (F ab.2)))
      (coeff i (valSeries v Z) * coeff j (valSeries v F)) := by
  have hu : Summable fun ab : Exp × Exp =>
      (mono v ab.1 * coeff i (Decay.expand (Z ab.1))) *
        (mono v ab.2 * coeff j (Decay.expand (F ab.2))) := by
    apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε he
    rw [eventually_cofinite]
    have hs := eventually_cofinite.mp (mono_uniform hv he)
    apply (hs.biUnion (fun d _ => (expPairs d).finite_toSet)).subset
    rintro ⟨d,e⟩ ht
    refine Set.mem_iUnion.mpr ⟨d+e,Set.mem_iUnion.mpr ⟨?_, by simp⟩⟩
    intro heps
    apply ht
    have hm : mono v d * mono v e = mono v (d+e) := by simp [mono,pow_add,prod_mul_distrib]
    rw [dist_zero_right,mul_mul_mul_comm,hm,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h d i)).trans (hF e j))).trans_lt heps
  refine (fiberSum ((h.sums hv i).mul (hF.sums hv j) hu)).congr_fun fun d => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ab hab => ?_
  rw [mem_expPairs.mp hab,mul_mul_mul_comm (mono v ab.1)]
  simp [mono,pow_add,prod_mul_distrib]

theorem Integral.convolution (h : Integral Z) (hF : Integral F)
    (hv : Small v) (hc : Conv 1 Z F) :
    6 * valSeries v F * valSeries v Z = X * derivative (valSeries v Z) := by
  ext n
  rw [Ising3D.coeff_X_mul_derivative,mul_assoc,mul_comm (valSeries v F),
    coeff_ofNat_mul,coeff_mul]
  have hs := hasSum_sum (s := antidiagonal n) (fun ij _ => h.pairs hF hv ij.1 ij.2)
  refine ((hs.mul_left 6).congr_fun (g := fun d => (n:K) *
    (mono v d * coeff n (Decay.expand (Z d)))) ?_).unique ((h.sums hv n).mul_left _)
  intro d
  have he := congrArg (coeff n) (hc.relation d)
  rw [map_one,one_mul,Ising3D.coeff_X_mul_derivative,coeff_ofNat_mul,map_sum] at he
  rw [mul_left_comm,he,mul_left_comm (mono v d)]
  simp only [coeff_mul,mul_sum]
  rw [sum_comm (s := expPairs d)]

section
omit [IsUltrametricDist K] [CompleteSpace K]
def half (u : K⟦X⟧) := mk (fun n => coeff (2*n) u)

theorem half_mul {f g : K⟦X⟧} (hf : ∀ n, ¬2 ∣ n → coeff n f = 0)
    (hg : ∀ n, ¬2 ∣ n → coeff n g = 0) : half (f*g) = half f * half g := by
  have he (u : K⟦X⟧) (hu : ∀ n, ¬2 ∣ n → coeff n u = 0) :
      PowerSeries.expand 2 (by decide) (half u) = u := by
    ext n
    by_cases h : 2 ∣ n
    · obtain ⟨j,rfl⟩ := h
      rw [coeff_expand_mul,half,coeff_mk]
    rw [coeff_expand_of_not_dvd _ _ _ h,hu n h]
  ext n
  rw [← coeff_expand_mul 2 (by decide) (half f * half g), map_mul,he f hf,he g hg,
    half,coeff_mk]
end

variable [CharZero K] {Q : ℚ} (x : RepeatScaled Q K) {y : K} (p : LiftParams v y)
    {P : Exp → ℕ → K} (a : Input v P Q y)

open LaurentNorm Walk

omit [CompleteSpace K] in
theorem actual_log (hr : v 5 ≠ 0) : 6 * valSeries v a.F * mk (Actual x p) =
    X * derivative (mk (Actual x p)) := by
  let W := V (actualTensor x p.g)
  have hW : ∀ n, ¬2 ∣ n → coeff n W = 0 := by
    intro n hn
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' n
    · exact (hn (dvd_mul_right 2 i)).elim
    have hz : Pressure.z (2*i+1) = 0 := by
      apply Int.cast_injective (α := ℚ)
      simp [Pressure.z_cast,Pressure.coeff_odd]
    simp [W,actual_derivative,hz]
  have h := solves (LogDet.constantCoeff_detSeries
    (symbol (ruleOf (((p.g:K)/x.s) • x.U) (((p.g:K)/x.s) • x.V) (((p.g:K)/x.s) • x.W))))
  change Solves (actualTensor x p.g) (actualNorm x p.g) at h
  have hd : rescale p.χ (half W) = 2 * (6 * valSeries v a.F) := by
    ext n
    rw [coeff_rescale,half,coeff_mk,coeff_ofNat_mul,coeff_ofNat_mul,valSeries,
      coeff_mk,(a.summed n).tsum_eq,target]
    have hχ : 0 < ‖p.χ‖ := p.size.symm ▸ base_pos hr
    unfold W
    rw [actual_derivative,pow_mul,p.ratio,div_pow]
    have hχ' := norm_pos_iff.mp hχ
    field_simp
  have hs : rescale p.χ (half (actualNorm x p.g)) = mk (Actual x p) := by
    ext n
    rw [coeff_rescale,half,coeff_mk,coeff_mk]; rfl
  have he := congrArg (fun u => rescale p.χ (half u)) h.eq
  change rescale p.χ (half (W * actualNorm x p.g)) = _ at he
  rw [half_mul hW (fun n => actual_odd x p.g), map_mul, hd, hs, mul_assoc] at he
  ext n
  have hh := congrArg (coeff n) he
  simp only [coeff_ofNat_mul,coeff_rescale,half,coeff_mk,Ising3D.coeff_X_mul_derivative,
    Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [Ising3D.coeff_X_mul_derivative,coeff_mk,Actual]
  linear_combination hh/2

theorem Integral.actual (h : Integral Z) (h0 : Z 0 = 1)
    (h1 : ∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0)
    (hc : Conv 1 Z a.F) (hv : Small v) (hr : v 5 ≠ 0) (n : ℕ) :
    HasSum (fun d => mono v d * coeff n (Decay.expand (Z d))) (Actual x p n) := by
  have hon : constantCoeff (valSeries v Z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    refine (h.sums hv 0).unique ((hasSum_ite_eq (0 : Exp) (1 : K)).congr_fun ?_)
    intro d
    rw [coeff_zero_eq_constantCoeff_apply]
    by_cases hd : d = 0
    · simp [hd,h0,mono]
    · simp [hd,h1 d hd]
  have hg : constantCoeff (mk (Actual x p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk,Actual,pow_zero,one_mul,mul_zero,
      coeff_zero_eq_constantCoeff_apply,actualNorm,normSeries_constant]
  have he := Euler.eq_of_logDerivative (h.convolution a.integral hv hc)
    (actual_log x p a hr) hon hg
  have ht := h.sums hv n
  rwa [he,coeff_mk] at ht

end Turns.Reversal.Straight.Infinity
