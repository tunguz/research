import DoroPilot.D4RankSymmetry
import DoroPilot.D4WallDet

/-!
# The norm-one case of the Wall determinant formula

A reflection in a moved vector u of norm one cuts out a hyperplane
orthogonal to u on the right for the Wall form. The old form restricts to
the new one on the hyperplane. This triangular block decomposition gives
the determinant comparison. For rank increase we reverse the operation.
-/

namespace Doro.D4

variable {F : Type*} [Field F] {u : Vector F} {L M : Vector F →ₗ[F] Vector F}

private theorem moved_space_le (e : ∀ v, M v = symmetry u (L v))
    (hr : u ∈ movedSpace L) : movedSpace M ≤ movedSpace L := by
  rintro _ ⟨x,rfl⟩
  change M x - x ∈ movedSpace L
  have h : M x - x = (L x - x) - pairing F u (L x) • u := by
    rw [e, symmetry_apply]
    abel
  rw [h]
  exact (movedSpace L).sub_mem ⟨x,rfl⟩ ((movedSpace L).smul_mem _ hr)

/-- A triangular orthogonal decomposition of the Wall form in the rank-dropping case. -/
theorem wall_decomposition (hu : form u = 1) (h : ∀ v, form (L v) = form v)
    (e : ∀ v, M v = symmetry u (L v)) (hr : u ∈ movedSpace L) :
    ∃ i : movedSpace M →ₗ[F] movedSpace L, Function.Injective i ∧
      (∀ v w, wallForm L (i v) (i w) = wallForm M v w) ∧
      (∀ v, wallForm L (i v) ⟨u,hr⟩ = 0) := by
  let i := Submodule.inclusion (moved_space_le e hr)
  let d := (L - LinearMap.id).rangeRestrict
  let f := (M - LinearMap.id).rangeRestrict
  let a : movedSpace L := ⟨u,hr⟩
  have decomp (x : Vector F) : i (f x) = d x - pairing F u (L x) • a := by
    apply Subtype.ext
    change M x - x = (L x - x) - pairing F u (L x) • u
    rw [e, symmetry_apply]
    abel
  have right (v : movedSpace M) : wallForm L (i v) a = 0 := by
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp (M - LinearMap.id).range_rangeRestrict v
    change wallForm L (i (f x)) a = 0
    obtain ⟨y,hy⟩ := hr
    change L y - y = u at hy
    have adj : pairing F (L x) (L y) = pairing F x y := by
      rw [pairing_def, ← map_add, h, h, h, pairing_def]
    rw [decomp, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      wallForm_diag h, wallForm_eval h _ _ y hy]
    change -pairing F (L x - x) y - pairing F u (L x) * form u = 0
    rw [hu, ← hy, map_sub (pairing F), LinearMap.sub_apply,
      pairing_comm (L y - y), map_sub, adj]
    ring
  refine ⟨i, Submodule.inclusion_injective _, ?_, right⟩
  intro v w
  obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp (M - LinearMap.id).range_rangeRestrict w
  have hM : ∀ v, form (M v) = form v := by intro z; rw [e, symmetry_form hu, h]
  change wallForm L (i v) (i (f x)) = wallForm M v (f x)
  rw [decomp, map_sub, map_smul, right, smul_zero, sub_zero,
    wallForm_eval h _ _ x rfl, wallForm_eval hM _ _ x rfl]
  rfl


private theorem squareDet_drop (hu : form u = 1) (h : ∀ v, form (L v) = form v)
    (e : ∀ v, M v = symmetry u (L v)) (hr : u ∈ movedSpace L) :
    SquareDet (wallForm M) ↔ SquareDet (wallForm L) := by
  obtain ⟨i,hi,hp,ho⟩ := wall_decomposition hu h e hr
  exact squareDet_augment _ _ i hi (rank_drop hu h e hr) hp ⟨u,hr⟩
    ((wallForm_diag h _).trans hu) ho

/-- A symmetry in a unit vector preserves the square class of the Wall determinant. -/
theorem wallSpinor (F : Type*) [Field F] : WallSpinor F := by
  intro u L hu h sq
  let M := (symmetry u).comp L
  have e (v) : M v = symmetry u (L v) := rfl
  by_cases hf : ∀ v, L v = v → pairing F u v = 0
  · exact (squareDet_drop hu h e (range_of_annihilates h hf)).mpr sq
  push Not at hf
  obtain ⟨v,hv,hne⟩ := hf
  have hm : ∀ v, form (M v) = form v := by intro z; rw [e, symmetry_form hu, h]
  have back (z) : L z = symmetry u (M z) := by rw [e, symmetry_involutive hu]
  have hr : u ∈ movedSpace M := by
    refine ⟨(-(pairing F u v))⁻¹ • v, ?_⟩
    rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply, e, hv, symmetry_apply,
      show v - pairing F u v • u - v = -(pairing F u v) • u by rw [neg_smul]; abel,
      inv_smul_smul₀ (neg_ne_zero.mpr hne)]
  exact (squareDet_drop hu hm back hr).mp sq

end Doro.D4
