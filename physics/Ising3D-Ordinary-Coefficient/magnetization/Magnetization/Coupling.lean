import Magnetization.Model

/-! # Equivalence of the field response in the two temperature coordinates -/

open IsingGalois
namespace Magnetization

theorem response_couplings (h : ℝ) :
    response h = sSup ((fun K => magnetization (Real.exp (-4*K)) h -
      spontaneousMag (Real.exp (-4*K))) '' Set.Ici (0:ℝ)) := by
  unfold response
  apply congrArg (sSup : Set ℝ → ℝ)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he : Real.exp (-4 * couplingOf y) = y := by
      rw [couplingOf, show -4 * (-(1 / 4:ℝ) * Real.log y) = Real.log y by ring,
        Real.exp_log hy.1]
    refine ⟨couplingOf y, ?_, by simp only [he]⟩
    rw [Set.mem_Ici, couplingOf]
    linarith [Real.log_nonpos hy.1.le hy.2]
  · rintro ⟨K, hK, rfl⟩
    exact ⟨Real.exp (-4*K), ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hK)⟩, rfl⟩

end Magnetization
