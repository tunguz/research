import Turns.ReversalStraightChart
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Passing from the actual Taylor expansion to infinity on the straight chart

The operation below is truncation in τ=1−Y, followed by reflection. It
retains exactly the nonnegative powers of Y at infinity. A single uniform
precision cutoff justifies removing the proper parts of the entire sum.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Filter IsUltrametricDist
open scoped LaurentPolynomial Topology PowerSeries

variable {K : Type*} [NormedField K] {x : Point K} {P : Exp → ℕ → K}

def regular (f : K[T;T⁻¹]) := (LaurentPolynomial.trunc f).toLaurent

theorem reg_coeff (f : K[T;T⁻¹]) (k : ℤ) :
    (regular f).coeff k = if 0 ≤ k then f.coeff k else 0 := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [ite_eq_left (Int.natCast_nonneg _)]
    change (LaurentPolynomial.trunc ((LaurentPolynomial.trunc f).toLaurent)).coeff k = _
    rw [Polynomial.trunc_toLaurent]
    rfl
  · rw [ite_eq_right hk, regular, ← Finsupp.notMem_support_iff,
      LaurentPolynomial.support_coeff_toLaurent]
    rintro h
    obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp h
    exact hk (Int.natCast_nonneg _)

theorem reg_scale (f : K[T;T⁻¹]) (a : K) :
    regular (LaurentPolynomial.C a * f) = LaurentPolynomial.C a * regular f := by
  refine LaurentPolynomial.ext fun k => ?_
  have c (p : K[T;T⁻¹]) : (LaurentPolynomial.C a * p).coeff k = a*p.coeff k :=
    AddMonoidAlgebra.coeff_single_zero_mul p a k
  rw [reg_coeff,c,c,reg_coeff]
  split <;> simp

def high (f : Exp → K[T;T⁻¹]) (n : ℕ) (d : Exp) :=
  PowerSeries.coeff n (Decay.expand (regular (f d)))

/-- Geometric degree bound before valuation or evaluation. -/
def Growth (f : Exp → K[T;T⁻¹]) :=
  ∀ d, (LaurentPolynomial.trunc (f d)).natDegree ≤ main d

theorem Growth.degree {f : Exp → K[T;T⁻¹]} (h : Growth f) {n : ℕ} {d : Exp}
    (hd : high f n d ≠ 0) : n ≤ main d := by
  by_contra! hl
  apply hd
  rw [high,regular,Decay.expand_toLaurent,Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans ?_) hl
  have hq : (1-Polynomial.X : Polynomial K).natDegree ≤ 1 :=
    Polynomial.natDegree_sub_le _ _ |>.trans (by simp)
  exact (Nat.mul_le_mul_left _ hq).trans (by simpa using h d)

variable [IsUltrametricDist K]

theorem high_supported (h : Projection x P) (hg : Growth h.F) (n : ℕ) :
    Supported n (high h.F n) := by
  intro d hd
  refine ⟨hg.degree hd, ?_⟩
  by_contra! he
  have ht : ∀ k, ‖(regular (h.F d)).coeff k‖ < ‖high h.F n d‖ := by
    intro k
    rw [reg_coeff]
    split
    · exact (h.integral_coeff d _).trans_lt he
    · rw [norm_zero]; exact zero_lt_one.trans he
  exact (lt_irrefl _) (Precision.norm_expand_lt (zero_lt_one.trans he) ht n)

theorem high_sum (h : Projection x P) (hx : Small x) (n : ℕ) :
    HasSum (fun d => mono x d * high h.F n d) (target h.w h.s n) := by
  have he (d : Exp) : mono x d * high h.F n d =
      PowerSeries.coeff n (Decay.expand (regular (h.scaled d))) := by
    rw [Projection.scaled,reg_scale,map_mul,Decay.expand,LaurentPolynomial.eval₂_C,
      PowerSeries.coeff_C_mul]
    rfl
  simp_rw [he]
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Precision.uniform_approximation (h.uniform hx) h.match_sum he,
    Precision.project_uniform (h.uniform hx) h.match_sum (target_decay h.w h.strict) he]
    with s happrox hp
  have hs : ∀ k : ℤ,
      ‖((∑ d ∈ s, h.scaled d) - ∑ d ∈ s, regular (h.scaled d)).coeff k‖ < ε := by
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

theorem high_le (h : Projection x P) (hx : Small x) (hg : Growth h.F) (n : ℕ) :
    ‖target h.w h.s n‖ ≤ First.base x ^ n := by
  have hb : 0 ≤ First.base x := (norm_nonneg _).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hb' : First.base x ≤ 1 := max_le (max_le (hx 0).le (hx 1).le)
    (max_le (hx 2).le (hx 5).le)
  by_contra! ht
  apply (lt_irrefl _) (Leading.norm_sum_lt (lt_of_le_of_lt (pow_nonneg hb _) ht)
    (high_sum h hx n) ?_)
  intro d
  apply lt_of_le_of_lt _ ht
  by_cases hd : high h.F n d = 0
  · rw [hd,mul_zero,norm_zero]; exact pow_nonneg hb _
  obtain ⟨hm,hi⟩ := high_supported h hg n d hd
  have hl : 0 ≤ slow x := (norm_nonneg _).trans (le_max_left _ _)
  have hl' : slow x ≤ 1 := max_le (hx 3).le (hx 4).le
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans ((mono_bound x d).trans
    ((mul_le_of_le_one_right (pow_nonneg hb _) (pow_le_one₀ hl hl')).trans
      (pow_le_pow_of_le_one hb hb' hm)))

end Turns.Reversal.Straight.Infinity

