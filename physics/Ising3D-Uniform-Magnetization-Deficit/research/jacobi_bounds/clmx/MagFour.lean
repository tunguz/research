import MagPair
import MagSector

/-! A four-functions inequality for the weights of disagreement sets. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open private coverTerm from PerLift

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem sector_pair (f : V → Fin 3 → V) (x y z t : (V × Fin 3) ⊕ V → ℝ)
    (h : ∀ i, |x i| ≤ y i ∧ |z i - x i| ≤ t i - y i) :
    sectorZ f z * sectorZ f y ≤ sectorZ f x * sectorZ f t := by
  simpa only [sectorZ, add_sub_cancel] using
    signed_pair (coverTerm f) x y (z - x) (t - y) (fun i => (h i).1) (fun i => (h i).2)

/-- The crossed bonds stay on the intersection of disagreement sets.
The larger field acts on its complement, the union of agreement sets. -/
theorem jointZ_four (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (d e : V → Bool) :
    jointZ f w a d * jointZ f (fun _ _ => false) b e ≤
      jointZ f w b (d ⊓ e) * jointZ f (fun _ _ => false) a (d ⊔ e) := by
  have hβ : 0 ≤ 2 * criticalBeta := mul_nonneg (by norm_num) criticalBeta_nonneg
  unfold jointZ
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm, mul_comm (sectorZ f (agrK f b (d ⊓ e)))]
  refine mul_le_mul ?_ ?_ (mul_nonneg (sectorZ_pos _ _).le (sectorZ_pos _ _).le)
    (mul_nonneg (sectorZ_pos _ _).le (sectorZ_pos _ _).le)
  · apply sector_pair
    rintro (⟨x, i⟩ | x)
    · have hs : |if w x i then -(2 * criticalBeta) else 2 * criticalBeta| =
          2 * criticalBeta := by split <;> simp [abs_of_nonneg hβ]
      cases hd : d x <;> cases hd' : d (f x i) <;>
        cases he : e x <;> cases he' : e (f x i) <;>
        simp [disK, hd, hd', he, he', hs, hβ]
    · simp [disK]
  · apply sector_pair
    rintro (⟨x, i⟩ | x)
    · cases hd : d x <;> cases hd' : d (f x i) <;>
        cases he : e x <;> cases he' : e (f x i) <;>
        simp [agrK, hd, hd', he, he', abs_of_nonneg hβ, hβ]
    · have ha' : 0 ≤ 2 * a := by positivity
      have hb' : 0 ≤ 2 * b := by have := ha.trans hab; positivity
      cases hd : d x <;> cases he : e x <;>
        simp [agrK, hd, he, abs_of_nonneg ha', hb', hab]

end Ising3D.Per
