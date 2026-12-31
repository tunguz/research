import Turns.ReversalStraightSubstitute
import Turns.ReversalStraightCanonical

/-!
# Resummed coefficients at the second straight scale

The joint family indexed by old and new monomials converges uniformly
off finite sets, using only smallness of the *new* point and bounded
coefficients. This justifies exchanging the two sums. The last theorem
needs only the coefficientwise rationality assertion and the chosen
principal-part representation, independently of analytic evaluation.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Filter First IsUltrametricDist
open scoped Topology LaurentPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : Point K} {n : ℕ} {a : Exp → K}
namespace Substitute

def joint (z : Point K) (a : Exp → K) (n : ℕ) (p : Exp × Exp) :=
  mono z p.2 * coeffAt (term a n p.1) p.2

theorem joint_decay (h₃ : ‖(3:K)‖ < 1) (h : Supported n a)
    (hx : Small x) : Tendsto (joint x a n) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hs := eventually_cofinite.mp (mono_uniform hx he)
  let bad (b : Exp) := (↑(bound n b) : Set Exp) ×ˢ ({b} : Set Exp)
  have hf := hs.biUnion (t := bad)
    (fun b _ => (bound n b).finite_toSet.prod (Set.finite_singleton b))
  rw [eventually_cofinite]
  apply hf.subset
  rintro ⟨d,b⟩ hh
  rw [Set.mem_ofPred_eq,dist_zero_right,joint,norm_mul] at hh
  have hbad : ¬ ‖mono x b‖ < ε := fun hb => hh
    ((mul_le_of_le_one_right (norm_nonneg _) (term_bounded h₃ h d _)).trans_lt hb)
  have hn : coeffAt (term a n d) b ≠ 0 := by
    intro hz
    apply hh
    simp [hz,he]
  exact Set.mem_biUnion hbad ⟨term_support hn,rfl⟩

set_option maxHeartbeats 500000 in
theorem exchange [CompleteSpace K] [CharZero K] (h₃ : ‖(3:K)‖ < 1) (h : Supported n a)
    (hr : x 5 ≠ 0) (hs : Small (nextScale x))
    {t : K} (hf : HasSum (scaled x (x 5) n a) t) :
    HasSum (fun b => mono (nextScale x) b * rowCoeff a n b) t := by
  let F := joint (nextScale x) a n
  have hu : Summable F :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr (joint_decay h₃ h hs)
  have hv : HasSum (scaled x (x 5) n a) (∑' p, F p) := by
    apply hu.hasSum.prod_fiberwise
    intro d
    rw [← term_eval h hr d]
    exact eval_sum (term a n d) (nextScale x)
  have hw : HasSum F t := hu.hasSum_iff.mpr (hv.unique hf)
  apply ((Equiv.prodComm Exp Exp).hasSum_iff.mpr hw).prod_fiberwise
  intro b
  exact collected a n b (nextScale x)

end Substitute

variable {P Q : Exp → ℕ → K} {y : K} {c : ℚ}

def nextCoeff (a : Input x P c y) (n : ℕ) (b : Exp) :=
  Substitute.rowCoeff (twice a n) n b

theorem nextCoeff_le (a : Input x P c y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (h₃ : ‖(3:K)‖ < 1) (n : ℕ) (b : Exp) :
    ‖nextCoeff a n b‖ ≤ 1 :=
  Substitute.rowCoeff_le h₃ (twice_supported a hy hg n) b

theorem nextCoeff_sum [CompleteSpace K] [CharZero K] (a : Input x P c y)
    (hy : ‖y‖ < 1) (hg : Growth a.F) (hx : Small x) (hs : Strict x)
    (h₃ : ‖(3:K)‖ < 1) (n : ℕ) :
    HasSum (fun b => mono (nextScale x) b * nextCoeff a n b)
      (target ((c:K)/2) (y/x 5) n) := by
  have hr : x 5 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hs.1)
  apply Substitute.exchange h₃ (twice_supported a hy hg n) hr (hs.next_small hx)
  have h := ((high_sum (firstProjection a hy) hx n).mul_left (2:K)).div_const ((x 5)^n)
  change HasSum _ (2 * target (((c:K)/2)/2) y n / (x 5)^n) at h
  rw [show 2 * target (((c:K)/2)/2) y n / (x 5)^n = target ((c:K)/2) (y/x 5) n by
    rw [target,target,div_pow]; ring] at h
  apply h.congr_fun
  intro d
  change _ = 2*(mono x d * high a.F n d) / (x 5)^n
  rw [scaled,twice,mul_left_comm (mono x d)]

/-- Only a *formal coefficientwise* relation to the marked-axis expansion.
There is no convergence, smallness or integrality assertion in this datum. -/
structure LaurentRows (a : Input x P c y) (Q : Exp → ℕ → K) where
  F : Exp → K[T;T⁻¹]
  rows : ∀ b n, PowerSeries.coeff n (Decay.expand (F b)) = nextCoeff a n b
  derivative : ∀ b k, (F b).coeff (-(↑(k+1 : ℕ) : ℤ)) = pole Q b k - pole Q b (k+1)

def nextExpansion [CompleteSpace K] [CharZero K] (a : Input x P c y)
    (hy : ‖y‖ < 1) (hg : Growth a.F) (hx : Small x) (hs : Strict x)
    (h₃ : ‖(3:K)‖ < 1) (r : LaurentRows a Q) :
    Expansion (nextScale x) Q ((c:K)/2) (y/x 5) where
  F := r.F
  integral b n := by rw [r.rows]; exact nextCoeff_le a hy hg h₃ n b
  summed n := by simp_rw [r.rows]; exact nextCoeff_sum a hy hg hx hs h₃ n
  derivative := r.derivative

end Turns.Reversal.Straight.Infinity
