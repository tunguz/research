import Magnetization.FourierMeshCells

/-!
# Geometry of the centered Fourier mesh

Each sample is in the closure of its own cell, and the only sample
closer to the origin than the mesh width is the zero frequency.
-/

namespace Magnetization.Fourier

open Real

private theorem mesh_coord_bounds {N : ℕ} (hN : 0 < N) (m : Fin 3 → Fin N) (i : Fin 3) :
    -π + meshWidth N * ((m i).val : ℝ) ≤ mesh N m i ∧
    mesh N m i ≤ -π + meshWidth N * (((m i).val : ℝ) + 1) := by
  have hl : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
  have hu : (N : ℝ) ≤ 2 * (((N / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show N ≤ 2 * (N / 2 + 1) by omega)
  have hw := (meshWidth_pos hN).le
  rw [mesh_apply]
  constructor
  · linarith only [meshWidth_mul N hN, mul_le_mul_of_nonneg_left hl hw]
  · linarith only [meshWidth_mul N hN, mul_le_mul_of_nonneg_left hu hw]

/-- All centered representatives belong to the closed Brillouin zone. -/
theorem mesh_mem {N : ℕ} (hN : 0 < N) (m : Fin 3 → Fin N) : mesh N m ∈ zone := by
  have hw := (meshWidth_pos hN).le
  constructor
  · intro i
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hw (Nat.cast_nonneg _)))
      (mesh_coord_bounds hN m i).1
  · intro i
    have hi : ((m i).val : ℝ) + 1 ≤ N := by exact_mod_cast (m i).isLt
    apply (mesh_coord_bounds hN m i).2.trans
    change _ ≤ π
    linarith only [meshWidth_mul N hN, mul_le_mul_of_nonneg_left hi hw]

/-- Every nonzero mode has supremum norm at least one mesh width. -/
theorem mesh_ge_width {N : ℕ} (hN : 0 < N) (m : Fin 3 → Fin N) (hm : mesh N m ≠ 0) :
    meshWidth N ≤ ‖mesh N m‖ := by
  by_contra! h
  apply hm
  funext i
  have hw := meshWidth_pos hN
  have hi := (norm_le_pi_norm (mesh N m) i).trans_lt h
  rw [Real.norm_eq_abs, mesh_apply, abs_mul, abs_of_pos hw, mul_lt_iff_lt_one_right hw,
    abs_lt] at hi
  have hl : N / 2 < (m i).val + 1 := by
    exact_mod_cast (show ((N / 2 : ℕ) : ℝ) < ((m i).val : ℝ) + 1 by linarith)
  have hu : (m i).val < N / 2 + 1 := by
    exact_mod_cast (show ((m i).val : ℝ) < ((N / 2 : ℕ) : ℝ) + 1 by linarith)
  simp [mesh_apply, show (m i).val = N / 2 by omega]

/-- The supremum distance to the sample is bounded by the side length. -/
theorem dist_mesh_le {N : ℕ} (hN : 0 < N) {m : Fin 3 → Fin N} {k : Momentum}
    (hk : k ∈ meshCell N m) : dist (mesh N m) k ≤ meshWidth N := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (meshWidth_pos hN).le]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  obtain ⟨hl, hu⟩ := Set.mem_Ico.mp (hk i (Set.mem_univ _))
  obtain ⟨hml, hmu⟩ := mesh_coord_bounds hN m i
  constructor <;> linarith only [hl, hu, hml, hmu]

/-- On a nonzero cell the sample controls the radius throughout the cell. -/
theorem norm_le_two_mul_mesh {N : ℕ} (hN : 0 < N) {m : Fin 3 → Fin N} {k : Momentum}
    (hk : k ∈ meshCell N m) (hm : mesh N m ≠ 0) : ‖k‖ ≤ 2 * ‖mesh N m‖ := by
  have h := (dist_mesh_le hN hk).trans (mesh_ge_width hN m hm)
  rw [dist_comm, dist_eq_norm] at h
  linarith only [h, norm_sub_norm_le k (mesh N m)]

end Magnetization.Fourier
