import DoroPilot.D4VectorSymmetry
import DoroPilot.D4FixedNorm

/-!
# Four symmetries for an elementary step

The product of two symmetries in u and u+v is an Eichler transformation
when u has norm one and v is isotropic and perpendicular to u. Taking a
second such pair for w−u and w−u+v produces the step in the plane of v,w.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private theorem pair_symmetries (u v x : Vector F) (hu : form u = 1)
    (hv : pairing F v u = 0) :
    symmetry (u+v) (symmetry u x) =
      x + (pairing F u x - pairing F v x) • v - pairing F v x • u := by
  rw [symmetry_apply, symmetry_apply, map_add, LinearMap.add_apply, map_sub, map_smul,
    map_sub, map_smul, hv, pairing_self, hu, smul_eq_mul, smul_eq_mul]
  module

theorem four_symmetries (u v w x : Vector F) (hu : form u = 1)
    (hv : form v = 0) (hw : form w = 0) (hvu : pairing F v u = 0)
    (hwu : pairing F w u = 0) (hvw : pairing F v w = 0) :
    symmetry (w-u+v) (symmetry (w-u) (symmetry (u+v) (symmetry u x))) =
      x + pairing F w x • v - pairing F v x • w := by
  have h1 : form (w-u) = 1 := by rw [form_sub,hw,hu,hwu,zero_add,sub_zero]
  have h2 : pairing F v (w-u) = 0 := by rw [map_sub, hvw, hvu, sub_zero]
  have h3 : pairing F (w-u) u = -2 := by
    rw [map_sub, LinearMap.sub_apply, hwu, pairing_self, hu, mul_one, zero_sub]
  rw [pair_symmetries _ _ _ h1 h2, pair_symmetries _ _ _ hu hvu, map_sub, map_add,
    map_smul, map_smul, h3, pairing_comm (w-u) v, h2,
    map_sub (pairing F v), map_add, map_smul, map_smul, hvu, pairing_self, hv,
    map_sub (pairing F), LinearMap.sub_apply]
  simp only [smul_eq_mul]
  module

private def axis (i : Fin 8) : Vector F := Pi.single i 1

private theorem axis_form (i : Fin 8) : form (axis i : Vector F) = 0 := by
  fin_cases i <;> simp [axis, form]

private theorem axis_pairing (i : Fin 8) (x : Vector F) : pairing F (axis i) x = x (mate i) := by
  rw [pairing_comm]
  simpa only [axis, mate_mate] using pairing_coord x (mate i)

/-- A product expression by norm-one symmetries in any totally singular plane. -/
theorem eichler_four_symmetries (v w : Vector F) (hv : form v = 0) (hw : form w = 0)
    (hvw : pairing F v w = 0) :
    ∃ a b c d : Vector F, form a = 1 ∧ form b = 1 ∧ form c = 1 ∧ form d = 1 ∧
      ∀ x, symmetry a (symmetry b (symmetry c (symmetry d x))) =
        x + pairing F w x • v - pairing F v x • w := by
  obtain ⟨u,hu,hvu,hwu⟩ := exists_unit_perp v w
  have hsub : form (w-u) = 1 := by rw [form_sub,hw,hu,hwu,zero_add,sub_zero]
  refine ⟨w-u+v, w-u, u+v, u, ?_, hsub, ?_, hu, ?_⟩
  · have e := pairing_def (w-u) v
    rw [pairing_comm, map_sub, hvw, hvu, hsub, hv] at e
    linear_combination -e
  · have e := pairing_def u v
    rw [pairing_comm, hvu, hu, hv] at e
    linear_combination -e
  · exact fun x => four_symmetries u v w x hu hv hw hvu hwu hvw

/-- Every nontrivial root step is a product of four norm-one symmetries. -/
theorem step_four_symmetries (i j : Fin 8) (t : F) (hn : i.val % 4 ≠ j.val % 4) :
    ∃ a b c d : Vector F, form a = 1 ∧ form b = 1 ∧ form c = 1 ∧ form d = 1 ∧
      ∀ x, step i j t x = symmetry a (symmetry b (symmetry c (symmetry d x))) := by
  let v : Vector F := axis i
  let w : Vector F := t • axis (mate j)
  have e1 : i ≠ j := by rintro rfl; exact hn rfl
  have e3 : i ≠ mate j := by rintro rfl; exact hn (by fin_cases j <;> rfl)
  have hv : form v = 0 := axis_form _
  have hw : form w = 0 := by rw [show w = t • axis (mate j) from rfl, form_smul, axis_form, mul_zero]
  have eq (x : Vector F) : pairing F w x = t * x j := by
    simp [w, axis_pairing, mate_mate]
  have hvw : pairing F v w = 0 := by rw [pairing_comm, eq]; simp [v,axis,e1.symm]
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := eichler_four_symmetries v w hv hw hvw
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
  intro x
  rw [h, eq, show v = axis i from rfl, axis_pairing]
  funext k
  by_cases hk : k = i
  · subst k; simp [step, hn, w, axis, e3]
  · by_cases h : k = mate j
    · subst k; simp [step, hn, w, axis, hk, mul_comm]
    · simp [step, hn, w, axis, hk, h]

end Doro.D4
