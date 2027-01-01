import MagFactor
import MagFour
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! The unnormalized loss under a double cover increases from zero field.
The corresponding partition function ratio increases with nonnegative field. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open private coverTerm trivial_cover bondZ_neg from PerLift
variable {V : Type} [Fintype V] [DecidableEq V]
private theorem count_pos (V : Type) [Fintype V] [DecidableEq V] :
    0 < (Fintype.card (V → Bool) : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := V → Bool))
private theorem jointZ_nonneg (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    (h : ℝ) : 0 ≤ jointZ f w h :=
  fun _ => mul_nonneg (sectorZ_pos _ _).le (sectorZ_pos _ _).le

theorem lift_ratio (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    bondZ (liftShift f w) a * (bondZ f b)^2 ≤ bondZ (liftShift f w) b * (bondZ f a)^2 := by
  have h := four_functions_theorem_univ _ _ _ _ (jointZ_nonneg _ _ _)
    (jointZ_nonneg _ _ _) (jointZ_nonneg _ _ _) (jointZ_nonneg _ _ _)
    (jointZ_four f w ha hab)
  simp only [jointZ_sum, trivial_cover] at h
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Fintype.card (V → Bool) : ℝ)
    (bondZ (liftShift f w) b)] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (count_pos V) (count_pos V))).mp h

private theorem joint_gap (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    {h : ℝ} (hh : 0 ≤ h) (d : V → Bool) :
    jointZ f (fun _ _ => false) 0 d - jointZ f w 0 d ≤
    jointZ f (fun _ _ => false) h d - jointZ f w h d := by
  have hβ : 0 ≤ 2 * criticalBeta := mul_nonneg (by norm_num) criticalBeta_nonneg
  have hd : sectorZ f (disK f w d) ≤ sectorZ f (disK f (fun _ _ => false) d) := by
    refine (le_abs_self _).trans (num_bound_le _ _ _ _ ?_ _)
    rintro (⟨x, i⟩ | x) _
    · cases hd : d x <;> cases he : d (f x i) <;> cases hw : w x i <;>
        simp [disK, hd, he, hw, abs_of_nonneg hβ]
    · simp [disK]
  have hg : sectorZ f (agrK f 0 d) ≤ sectorZ f (agrK f h d) := by
    refine (le_abs_self _).trans (num_bound_le _ _ _ _ ?_ _)
    rintro (⟨x, i⟩ | x) _
    · cases hd : d x <;> cases he : d (f x i) <;>
        simp [agrK, hd, he, abs_of_nonneg hβ]
    · cases hd : d x <;> simp [agrK, hd, hh]
  unfold jointZ
  rw [← sub_mul, ← sub_mul]
  exact mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hd)

theorem lift_gap (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (h : ℝ) :
    bondZ f 0 ^ 2 - bondZ (liftShift f w) 0 ≤
    bondZ f h ^ 2 - bondZ (liftShift f w) h := by
  have hg := Finset.sum_le_sum (s := Finset.univ)
    (fun d _ => joint_gap f w (abs_nonneg h) d)
  simp only [Finset.sum_sub_distrib, jointZ_sum, trivial_cover, ← mul_sub] at hg
  have hu := (mul_le_mul_iff_right₀ (count_pos V)).mp hg
  rcases le_total 0 h with hp | hn
  · rwa [abs_of_nonneg hp] at hu
  · rwa [abs_of_nonpos hn, bondZ_neg, bondZ_neg] at hu

end Ising3D.Per
