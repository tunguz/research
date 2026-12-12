import HopfBase

/- Euclidean and contact forms on the cone of the homogeneous cover.
Both are real bilinear. No preferred Hopf coordinates are imposed on
the map that will preserve these forms. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace PC3461.Cone
open Hopf

abbrev C := ℂ × ℂ
abbrev Endo := C →L[ℝ] C
def dot (u w : C) : ℝ := (herm u w).re
def mulI (u : C) := Complex.I • u
def bar : Endo := (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst _ _ _)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd _ _ _))

theorem dot_flip (u v : C) : dot u v = dot v u := by
  simp [dot,herm,mul_comm]
theorem dot_add (u v w : C) : dot (u+v) w = dot u w+dot v w := by
  simp [dot,herm,add_mul]
  ring
theorem dot_sub (u v w : C) : dot (u-v) w = dot u w-dot v w := by
  simp [dot,herm,sub_mul]
  ring
theorem dot_scale (a : ℝ) (u w : C) : dot (a • u) w = a*dot u w := by
  simp [dot,herm,Complex.real_smul]
  ring
theorem dot_self (u : C) : dot u u = normSq u := by
  simp [dot,herm,normSq,Complex.sq_norm,Complex.normSq_apply]
theorem dot_zero (u : C) : dot 0 u = 0 := by simp [dot,herm]
theorem norm_zero (u : C) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro e
    unfold normSq at e
    apply Prod.ext
    · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.2‖] : ‖u.1‖=0)
    · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1‖] : ‖u.2‖=0)
  · rintro rfl
    simp [normSq]
theorem norm_add (u v : C) : normSq (u+v) = normSq u + 2 * dot u v + normSq v := by
  rw [← dot_self,dot_add,dot_flip u _,dot_add,dot_flip v (u+v),dot_add,
    dot_self,dot_self,dot_flip v u]
  ring
theorem nondegenerate {u v : C} (h : ∀ w, dot u w = dot v w) : u=v := by
  apply sub_eq_zero.mp
  apply (norm_zero _).mp
  rw [← dot_self,dot_sub,h,sub_self]
theorem contact_dot (u v : C) : contact u v = dot (mulI u) v := by
  simp [mulI,contact,dot,herm,sub_eq_add_neg]
theorem contact_sub (u v w : C) : contact (u-v) w = contact u w-contact v w := by
  simp [contact,herm,sub_mul]
  ring
theorem contact_scale (a : ℝ) (u w : C) : contact (a • u) w = a*contact u w := by
  simp [contact,herm,Complex.real_smul]
  ring
theorem I_inj : Function.Injective mulI :=
  fun _ _ e => smul_right_injective _ Complex.I_ne_zero e
theorem bar_val (u : C) : bar u = (conj u.1,conj u.2) := rfl
theorem bar_bar (u : C) : bar (bar u) = u := by simp [bar_val]

structure Unitary (M : Endo) (j : ℝ) : Prop where
  sign : j^2 = 1
  length : ∀ u, normSq (M u) = normSq u
  skew : ∀ u v, contact (M u) (M v) = j * contact u v

variable {j k : ℝ} {M N : Endo}
theorem bij (h : ∀ u, normSq (M u) = normSq u) : Function.Bijective M := by
  have i : Function.Injective M := by
    intro u v e
    apply sub_eq_zero.mp
    rw [← norm_zero,← h,map_sub,e,sub_self,norm_zero]
  exact ⟨i,LinearMap.surjective_of_injective (f := M.toLinearMap) i⟩

theorem Unitary.bijective (h : Unitary M j) : Function.Bijective M := bij h.length
theorem Unitary.real (h : Unitary M j) (u v : C) : dot (M u) (M v) = dot u v := by
  have e := h.length (u+v)
  rw [map_add,norm_add,norm_add,h.length,h.length] at e
  linarith
theorem Unitary.complex (h : Unitary M j) (u : C) : mulI (M u) = j • M (mulI u) := by
  apply nondegenerate
  intro v
  obtain ⟨p,rfl⟩ := h.bijective.2 v
  rw [← contact_dot,h.skew,contact_dot,dot_scale,h.real]
theorem Unitary.compose (h : Unitary M j) (g : Unitary N k) : Unitary (M.comp N) (j*k) :=
  ⟨by rw [mul_pow,h.sign,g.sign,one_mul],
   fun u => (h.length _).trans (g.length u),
   fun u v => by rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.skew,
     g.skew,mul_assoc]⟩
theorem identity : Unitary (ContinuousLinearMap.id ℝ C) 1 :=
  ⟨by norm_num,fun _ => rfl,fun _ _ => (one_mul _).symm⟩
theorem conjugation : Unitary bar (-1) :=
  ⟨by norm_num,fun _ => by simp [normSq,bar_val],fun _ _ => by
    simp [contact,herm,bar_val]; ring⟩

#print axioms Unitary.complex
#print axioms Unitary.compose
#print axioms conjugation
end PC3461.Cone
end
