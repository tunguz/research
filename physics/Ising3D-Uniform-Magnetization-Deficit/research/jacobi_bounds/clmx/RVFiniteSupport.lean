import QFTModel.Ising3D.Definition
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport
import NonGaussianQFT.Deletion.DSSGibbsMeasure
import Mathlib.Tactic.Ring

/-! At fixed mesh, testing a compact profile depends on finitely many spins.
The factor multiplying each spin is exactly the field used in the tilt. -/

namespace Ising3D
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (sgn)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_box_of_hasCompactSupport
  rawMagnetization_apply_eq_tsum)

theorem rv_local_sum (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (ha : 0 < a) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    ∃ s : Finset Site, ∀ t : Finset Site, s ⊆ t → ∀ σ : SpinConfiguration,
      normalizedMagnetization ν p a σ f = ∑ x : ↥t,
        ((a ^ 3 / normalization ν p a) * f (latticePoint a x.val)) * sgn (σ x.val) := by
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport (f := f) ha hf
  refine ⟨box R, ?_⟩
  intro t ht σ
  change (normalization ν p a)⁻¹ *
    ConstructiveQFT.Model.Ising3D.ScalingLimit.rawMagnetization a σ f = _
  rw [rawMagnetization_apply_eq_tsum ha, tsum_eq_sum (s := t) (fun x hx => by
    rw [hR x (mt (@ht x) hx), mul_zero]), Finset.mul_sum,
    Finset.sum_coe_sort t (fun x =>
      (a ^ 3 / normalization ν p a) * f (latticePoint a x) * sgn (σ x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (normalization ν p a)⁻¹ * (a ^ 3 * sgn (σ x) * f (latticePoint a x)) = _
  ring

end Ising3D
#print axioms Ising3D.rv_local_sum
