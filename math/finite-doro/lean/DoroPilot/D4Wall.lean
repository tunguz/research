import DoroPilot.D4VectorSymmetry

/-!
# Wall's form of an orthogonal involution

The image of L−1 carries a nonsingular symmetric bilinear form with
diagonal the restricted quadratic form. An isometry of two such spaces,
extended to the ambient quadratic space, conjugates the involutions.
-/

namespace Doro.D4

variable {F : Type*} [Field F]
variable {L M : Vector F →ₗ[F] Vector F}

abbrev movedSpace (L : Vector F →ₗ[F] Vector F) :=
  LinearMap.range (L - LinearMap.id)

private noncomputable def sectionOf (L : Vector F →ₗ[F] Vector F) :
    movedSpace L →ₗ[F] Vector F :=
  ((L - LinearMap.id).rangeRestrict.exists_rightInverse_of_surjective
    (L - LinearMap.id).range_rangeRestrict).choose

private theorem sectionOf_spec (u : movedSpace L) :
    L (sectionOf L u) - sectionOf L u = u.val := by
  have e := ((L - LinearMap.id).rangeRestrict.exists_rightInverse_of_surjective
    (L - LinearMap.id).range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (DFunLike.congr_fun e u)

/-- The Wall form is normalized to have the original quadratic form as diagonal. -/
noncomputable def wallForm (L : Vector F →ₗ[F] Vector F) :
    LinearMap.BilinForm F (movedSpace L) :=
  -((pairing F).domRestrict (movedSpace L)).compl₂ (sectionOf L)

private theorem adjoint (iso : ∀ v, form (L v) = form v)
    (inv : ∀ v, L (L v) = v) (v w : Vector F) :
    pairing F (L v) w = pairing F v (L w) := by
  calc
    _ = pairing F (L v) (L (L w)) := by rw [inv]
    _ = _ := by rw [pairing_def, ← map_add, iso, iso, iso, pairing_def]

theorem wallForm_eval (iso : ∀ v, form (L v) = form v)
    (u v : movedSpace L) (w : Vector F) (hw : L w - w = v.val) :
    wallForm L u v = -pairing F u.val w := by
  let d := sectionOf L v - w
  have fix : L d = d := by
    unfold d
    rw [map_sub]
    have e := (sectionOf_spec v).trans hw.symm
    rw [sub_eq_iff_eq_add.mp e]
    abel
  have ann : pairing F u.val d = 0 := by
    rw [← sectionOf_spec u, map_sub (pairing F), LinearMap.sub_apply, sub_eq_zero]
    calc
      _ = pairing F (L (sectionOf L u)) (L d) := by rw [fix]
      _ = _ := by rw [pairing_def, ← map_add, iso, iso, iso, pairing_def]
  change -pairing F u.val (sectionOf L v) = _
  unfold d at ann
  rw [map_sub, sub_eq_zero] at ann
  rw [ann]

theorem wallForm_symm (iso : ∀ v, form (L v) = form v) (inv : ∀ v, L (L v) = v) :
    (wallForm L).IsSymm := by
  constructor
  intro u v
  change -pairing F u.val (sectionOf L v) = -pairing F v.val (sectionOf L u)
  rw [← sectionOf_spec u, map_sub, LinearMap.sub_apply, adjoint iso inv,
    ← map_sub, sectionOf_spec v, pairing_comm]

theorem wallForm_diag (iso : ∀ v, form (L v) = form v) (u : movedSpace L) :
    wallForm L u u = form u.val := by
  change -pairing F u.val (sectionOf L u) = _
  rw [← sectionOf_spec u, form_sub, map_sub, LinearMap.sub_apply, pairing_self, iso]
  ring

theorem wallForm_nondegenerate (iso : ∀ v, form (L v) = form v) : (wallForm L).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u h
  apply Subtype.ext
  funext i
  have a (w : Vector F) : pairing F u.val w = 0 := by
    have e := h ((L - LinearMap.id).rangeRestrict w)
    rw [wallForm_eval iso _ _ w rfl, neg_eq_zero] at e
    exact e
  exact (pairing_coord _ i).symm.trans (a _)


/-- An ambient extension of a Wall isometry intertwines the original maps.
This step uses preservation of the quadratic form but no involution hypothesis. -/
theorem wallForm_intertwine (iso : ∀ v, form (L v) = form v)
    (iso' : ∀ v, form (M v) = form v)
    (e : (wallForm L).IsometryEquiv (wallForm M)) (g : Vector F ≃ₗ[F] Vector F)
    (hg : ∀ v, form (g v) = form v) (he : ∀ u, g u.val = (e u).val) (w : Vector F) :
    g (L w) = M (g w) := by
  let u := (L - LinearMap.id).rangeRestrict w
  let v := (M - LinearMap.id).rangeRestrict (g w)
  have eq : e u = v := by
    apply sub_eq_zero.mp
    apply (wallForm_nondegenerate iso').2
    intro t
    obtain ⟨a,rfl⟩ := e.toLinearEquiv.surjective t
    change wallForm M (e a) (e u - v) = 0
    rw [map_sub, e.map_app, wallForm_eval iso _ _ w rfl,
      wallForm_eval iso' _ _ (g w) rfl, ← he a, pairing_def, pairing_def, ← map_add,
      hg, hg, hg, sub_self]
  have result := he u
  rw [eq] at result
  change g (L w - w) = M (g w) - g w at result
  rw [map_sub] at result
  simpa using congrArg (· + g w) result

end Doro.D4
