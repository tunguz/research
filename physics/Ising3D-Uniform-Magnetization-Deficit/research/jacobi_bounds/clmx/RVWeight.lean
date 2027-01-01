import RVBase

/-! Pass a local bound for a compact source to a nonnegative smeared test. -/

namespace Ising3D
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (mean)

theorem rv_weight {a u m E : ℝ} (hu : 0 < u) (ha : 0 < a)
    (f q : RealTest) (hf : ∀ x, 0 ≤ f x) (N : ℕ)
    (ht : (∑ x : ↥(box N), a^3 * f (latticePoint a x.val)) = rvMass a f)
    (he : ∀ x : ↥(box N), f (latticePoint a x.val) ≠ 0 →
      |mean (IsingI.Wall.J (box N))
        (fun y => (a^3 / u) * q (latticePoint a y.val)) x - m| ≤ E) :
    |rvMean a (a^3 / u) f q N - rvMass a f * (m/u)| ≤ rvMass a f * (E/u) := by
  rw [rvMean, ← ht, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : f (latticePoint a x.val) = 0
  · simp [hx]
  let v := mean (IsingI.Wall.J (box N)) (fun y => (a^3 / u) * q (latticePoint a y.val)) x
  let b := f (latticePoint a x.val)
  have hb : 0 ≤ b := hf _
  change |a^3 / u * b * v - a^3 * b * (m/u)| ≤ a^3 * b * (E/u)
  rw [show a^3 / u * b * v - a^3 * b * (m/u) = a^3 * b * ((v-m)/u) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg ha.le _) hb), abs_div, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (he x hx) hu.le)
    (mul_nonneg (pow_nonneg ha.le _) hb)

end Ising3D

#print axioms Ising3D.rv_weight
