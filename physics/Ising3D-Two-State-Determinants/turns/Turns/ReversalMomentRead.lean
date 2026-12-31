import Turns.ReversalMomentResidueSingleLine
import Turns.ReversalMomentRootDef
import Turns.ReversalMomentMono
import Turns.ReversalMomentSwap
import Turns.ReversalMomentReverse

/-!
# Reading the first weight of each actual logarithmic row

At each fixed marker degree the polynomial degree in the active axis is
finite. The sum below involves no interchange of infinite sums.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic.Realized
open PowerSeries Mono

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {x j q p e g b : K} {μ : ℝ} {a : Root (D K)}

theorem entry_coefficient (ha : Realized x j q p e g b (d₂ K) (d₃ K) μ a) (m k h : ℕ) :
    let F := coeff m (logOf (Cone.symbol x j q p e g b))
    let n := k/2+1+h
    (-((Nat.centralBinom (n-1) : K) *
      ((coeff (k+1) ((face K).eval F)).coeff n).coeff 0)) =
      (catalan (k/2+h):K) * entry (term a k h) m := by
  let n := k/2+1+h
  have hn : 0 < n := by unfold n; omega
  have he := Cone.SingleFace.extract (algebraMap K (Inact K)) (d₂ K) (d₃ K)
    x j q p e g b ha.eq₀ ha.eq₁ ha.eq₂ n (k+1) hn
  have hr := a.reverse_map_coeff (D K).subtype (k+1) n (by unfold n; omega)
  have hh := congrArg (coeff m) he
  rw [Single.sectionY,coeff_mk,map_neg,Cone.SingleFace.mark_coeff,
    map_neg,Polynomial.coeff_neg,coeff_smul] at hh
  have hentry := congrArg (fun u : Inact K => u.coeff 0) hh
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply] at hentry
  change -(((coeff (k+1) ((face K).eval
    (coeff m (logOf (Cone.symbol x j q p e g b))))).coeff n).coeff 0) =
    ((n:ℚ)⁻¹ • (coeff m (coeff (k+1)
       ((C ((D K).subtype a.a₀) * X^2 + C ((D K).subtype a.a₁) * X +
         C ((D K).subtype a.a₂))^n))).coeff 0) at hentry
  rw [hr,Algebra.smul_def,map_inv₀,map_natCast] at hentry
  change -((Nat.centralBinom (n-1) : K) *
    ((coeff (k+1) ((face K).eval (coeff m (logOf (Cone.symbol x j q p e g b))))).coeff n).coeff 0) = _
  rw [← mul_neg,hentry,show k/2+h = n-1 by unfold n; omega,catalan_factor hn,div_eq_mul_inv,mul_assoc]
  rfl


/-- The surviving row is a Catalan-weighted sum. Its terms are read by
the one-axis logarithmic face, hence the sum has finite support for
each fixed marker order. -/
theorem entry_formula (ha : Realized x j q p e g b (d₂ K) (d₃ K) μ a) (k m : ℕ) :
    Cone.representative Cone.oneActive k (k+1) (coeff m (logOf (Cone.symbol x j q p e g b))) =
      ∑' h, (catalan (k/2+h):K) * entry (term a k h) m := by
  classical
  let F := coeff m (logOf (Cone.symbol x j q p e g b))
  let c := fun n : ℕ => (Nat.centralBinom (n-1) : K) *
    ((coeff (k+1) ((face K).eval F)).coeff n).coeff 0
  have hF : Cone.Good F := Cone.log_support _ _ _ _ _ _ _ _
  rw [mono_sum hF]
  change -(∑ᶠ n, c n) = _
  have hcf : (Function.support c).Finite := mono_finite (F:=F) k
  have hcs : Summable c := by
    refine (hasSum_sum_of_ne_finset_zero (s := hcf.toFinset) ?_).summable
    intro n hn
    exact not_not.mp (show ¬ c n ≠ 0 from fun h => hn (hcf.mem_toFinset.mpr h))
  have low : ∑ n ∈ Finset.range (k/2+1), c n = 0 := by
    refine Finset.sum_eq_zero ?_
    intro n hn
    rw [Finset.mem_range] at hn
    dsimp only [c]
    rw [mono_bound hF _ _ (by omega)]
    simp
  have ts : (∑' n, c n) = ∑ᶠ n, c n := tsum_eq_finsum hcf
  rw [← ts,← hcs.sum_add_tsum_nat_add (k/2+1),low,zero_add,← tsum_neg]
  refine tsum_congr ?_
  intro h
  rw [Nat.add_comm h]
  exact ha.entry_coefficient m k h

end Turns.ReversalMoment.Analytic.Realized
