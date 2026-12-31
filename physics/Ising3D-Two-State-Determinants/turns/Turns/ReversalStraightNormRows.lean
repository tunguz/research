import Turns.ReversalStraightNormFace

/-!
# Transfer of the undivided norm

Unlike a logarithm, the norm has integral Taylor coefficients. This gives
one approximation for every Laurent index simultaneously. We use decay
of the scaled norm in the unscaled variable Y to pass to the top face.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open PowerSeries Filter Topology IsUltrametricDist Poles
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    {Z : Exp → K[T;T⁻¹]} {v : Point K}

def Integral (Z : Exp → K[T;T⁻¹]) :=
  ∀ d n, ‖coeff n (Decay.expand (Z d))‖ ≤ 1

theorem Integral.laurent (h : Integral Z) (d : Exp) (k : ℤ) :
    ‖(Z d).coeff k‖ ≤ 1 := by
  by_contra! he
  exact (lt_irrefl _) (Precision.norm_coeff_lt (zero_lt_one.trans he)
    (fun n => (h d n).trans_lt he) k)

theorem Integral.leading (h : Integral Z) (n : ℕ) (d : Exp) :
    ‖high Z n d‖ ≤ 1 := by
  by_contra! he
  have ht : ∀ k : ℤ, ‖(regular (Z d)).coeff k‖ < ‖high Z n d‖ := by
    intro k
    rw [reg_coeff]
    split
    · exact (h.laurent d _).trans_lt he
    · rw [norm_zero]; exact zero_lt_one.trans he
  exact (lt_irrefl _) (Precision.norm_expand_lt (zero_lt_one.trans he) ht n)

theorem Integral.transfer (h : Integral Z) (hv : Small v) {L : ℕ → K}
    (hs : ∀ n, HasSum (fun d => mono v d * coeff n (Decay.expand (Z d))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (n : ℕ) :
    HasSum (fun d => mono v d * high Z n d) (L n) := by
  let f := fun d => LaurentPolynomial.C (mono v d) * Z d
  have hu (ε : ℝ) (he : 0 < ε) : ∀ᶠ d in cofinite, ∀ k : ℤ, ‖(f d).coeff k‖ < ε := by
    filter_upwards [mono_uniform hv he] with d ht
    intro k
    rw [show (f d).coeff k = mono v d * (Z d).coeff k from
      AddMonoidAlgebra.coeff_single_zero_mul (Z d) (mono v d) k, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.laurent d k)).trans_lt ht
  have hm (j : ℕ) : HasSum (fun d => coeff j (Decay.expand (f d))) (L j) := by
    refine (hs j).congr_fun fun d => ?_
    unfold f
    rw [map_mul,Decay.expand,LaurentPolynomial.eval₂_C,coeff_C_mul]
  have he (d : Exp) : mono v d * high Z n d =
      coeff n (Decay.expand (regular (f d))) := by
    unfold f
    rw [reg_scale,map_mul,Decay.expand,LaurentPolynomial.eval₂_C,coeff_C_mul]
    rfl
  simp_rw [he]
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Precision.uniform_approximation hu hm he,
    Precision.project_uniform hu hm hd he]
    with s happrox hp
  have hs : ∀ k : ℤ,
      ‖((∑ d ∈ s, f d) - ∑ d ∈ s, regular (f d)).coeff k‖ < ε := by
    intro k
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_sum,
      AddMonoidAlgebra.coeff_sum,Finset.sum_apply',Finset.sum_apply']
    by_cases hk : 0 ≤ k
    · simpa only [reg_coeff,ite_eq_left hk,sub_self,norm_zero] using he
    · simpa only [reg_coeff,ite_eq_right hk,Finset.sum_const_zero,sub_zero] using
        hp k (lt_of_not_ge hk)
  have hsmall := Precision.norm_expand_lt he hs n
  rw [map_sub,map_sub] at hsmall
  rw [dist_comm,dist_eq_norm,← map_sum,← map_sum]
  have hsum := add_lt (happrox n) hsmall
  rwa [sub_add_sub_cancel] at hsum


def Integral.rows (h : Integral Z) : Rows (integers K) := fun n d => ⟨_,h.leading n d⟩

theorem Integral.band (h : Integral Z) (hg : Growth Z) : Band h.rows :=
  fun _ _ hu => hg.degree (fun hm => hu (Subtype.ext hm))

theorem Integral.one (h : Integral Z) (ho : Z 0 = 1) : h.rows 0 0 = 1 := by
  apply Subtype.ext
  change high Z 0 0 = 1
  have hr : regular (1 : K[T;T⁻¹]) = 1 := by
    rw [regular,show (1 : K[T;T⁻¹]) = (1 : Polynomial K).toLaurent from (map_one _).symm,
      Polynomial.trunc_toLaurent]
  rw [high,ho,hr,map_one,coeff_zero_eq_constantCoeff_apply,map_one]

variable [CharZero K] {Q : ℚ} (x : RepeatScaled Q K) {y : K} (p : LiftParams v y)

def Actual (x : RepeatScaled Q K) (p : LiftParams v y) (n : ℕ) :=
  p.χ ^ n * coeff (2*n) (actualNorm x p.g)

theorem Integral.normCoeffs (h : Integral Z) (hv : Small v) (hr : v 5 ≠ 0)
    (hs : ∀ n, HasSum (fun d => mono v d * coeff n (Decay.expand (Z d))) (Actual x p n))
    (hd : Tendsto (Actual x p) atTop (𝓝 0)) : NormCoeffs x p h.rows := by
  intro n
  have hχ : 0 < ‖p.χ‖ := p.size.symm ▸ base_pos hr
  have he := (h.transfer hv hs hd n).div_const (p.χ^n)
  rwa [Actual,mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_pos_iff.mp hχ))] at he

open Finset
variable {P : Exp → ℕ → K} (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)

omit [CharZero K] in
theorem Integral.law (h : Integral Z)
    (hc : ∀ n : ℕ, ∀ d ∈ top n, n * high Z n d =
        6 * ∑ ij ∈ antidiagonal n, conv (high Z) (high a.F) ij.1 ij.2 d) :
    Recursion h.rows (numerator a hy hg) := by
  intro n d hd
  apply (integers K).subtype_injective
  have hh (k : ℕ) (e : Exp) : (integers K).subtype (h.rows k e) = high Z k e := rfl
  have hf (k : ℕ) (e : Exp) : (integers K).subtype (numerator a hy hg k e) = 2*high a.F k e := rfl
  rw [map_mul,map_mul,map_ofNat,map_natCast,hh,mul_assoc,hc n d hd,map_mul,map_ofNat,map_sum,
    mul_left_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [conv,map_sum,Finset.mul_sum,apply_ite ((integers K).subtype),map_mul,map_zero,hh,hf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

end Turns.Reversal.Straight.Infinity
