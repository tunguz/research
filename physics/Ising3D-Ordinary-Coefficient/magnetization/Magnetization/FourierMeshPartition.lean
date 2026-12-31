import Magnetization.FourierMeshCells

/-!
# The Fourier mesh partitions the Brillouin zone

Using half-open coordinate intervals makes the cell index unique. Only
the upper faces of the zone are omitted, and these have zero volume.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Real Set

theorem meshCell_measurable (N : ℕ) (m : Fin 3 → Fin N) :
    MeasurableSet (meshCell N m) :=
  MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico

theorem meshCell_volume {N : ℕ} (hN : 0 < N) (m : Fin 3 → Fin N) :
    volume.real (meshCell N m) = (meshWidth N)^3 := by
  have hw := meshWidth_pos hN
  unfold meshCell
  simp only [mul_add, mul_one, ← add_assoc]
  rw [measureReal_def, Real.volume_pi_Ico_toReal (fun _ ↦ le_add_of_nonneg_right hw.le)]
  simp

private theorem meshCell_index {N : ℕ} {m : Fin 3 → Fin N} {k : Momentum}
    (h : k ∈ meshCell N m) (i : Fin 3) :
    ⌊(k i + π) / meshWidth N⌋₊ = (m i).val := by
  have hw := meshWidth_pos ((Nat.zero_le _).trans_lt (m i).isLt)
  obtain ⟨h₁, h₂⟩ := mem_univ_pi.mp h i
  have hl : ((m i).val : ℝ) ≤ (k i + π) / meshWidth N :=
    (le_div_iff₀ hw).mpr (by linarith)
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr
    ⟨hl, (div_lt_iff₀ hw).mpr (by linarith)⟩

theorem meshCell_unique {N : ℕ} {m n : Fin 3 → Fin N} {k : Momentum}
    (hm : k ∈ meshCell N m) (hn : k ∈ meshCell N n) : m = n := by
  funext i
  exact Fin.ext ((meshCell_index hm i).symm.trans (meshCell_index hn i))

theorem meshCell_subset {N : ℕ} (hN : 0 < N) (m : Fin 3 → Fin N) :
    meshCell N m ⊆ zone := by
  have hw := meshWidth_pos hN
  intro k hk
  constructor
  · intro i
    exact (le_add_of_nonneg_right (mul_nonneg hw.le (Nat.cast_nonneg _))).trans
      (mem_univ_pi.mp hk i).1
  · intro i
    have hi : ((m i).val : ℝ) + 1 ≤ N := by exact_mod_cast (m i).isLt
    change k i ≤ π
    linarith [(mem_univ_pi.mp hk i).2, mul_le_mul_of_nonneg_left hi hw.le,
      meshWidth_mul N hN]

/-- Almost every momentum in the zone belongs to a mesh cell. -/
theorem ae_mem_meshCell {N : ℕ} (hN : 0 < N) :
    ∀ᵐ k ∂(volume.restrict zone), ∃ m : Fin 3 → Fin N, k ∈ meshCell N m := by
  have hw := meshWidth_pos hN
  have hbox : (univ.pi fun _ : Fin 3 ↦ Ico (-π) π) =ᵐ[volume] zone :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ ↦ volume)
  rw [ae_restrict_iff' (show MeasurableSet zone from measurableSet_Icc)]
  filter_upwards [hbox] with k hk hk'
  have hk₀ := mem_univ_pi.mp (hk.mpr hk')
  let ratio (i : Fin 3) := (k i + π) / meshWidth N
  have hn (i : Fin 3) : 0 ≤ ratio i :=
    div_nonneg (by linarith [(hk₀ i).1]) hw.le
  have hl (i : Fin 3) : ⌊ratio i⌋₊ < N :=
    (Nat.floor_lt (hn i)).mpr <| (div_lt_iff₀ hw).mpr (by
      linarith [(hk₀ i).2, meshWidth_mul N hN])
  refine ⟨fun i ↦ ⟨_, hl i⟩, mem_univ_pi.mpr fun i ↦ ?_⟩
  have h₁ := (le_div_iff₀ hw).mp (Nat.floor_le (hn i))
  have h₂ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (ratio i))
  constructor <;> dsimp <;> linarith

end Magnetization.Fourier
