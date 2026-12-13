import DoroPilot.D4Wall
import DoroPilot.D4StepSymmetry

/-!
# The spinor norm in the norm-one reflection coset

The Wall formula says the determinant of the Wall form gives the spinor
norm modulo squares. Here only its invariance under left multiplication
by a symmetry in a norm-one vector is needed. Elementary generators are
products of four such symmetries.
-/

namespace Doro.D4

open Module

variable {F : Type*} [Field F]

/-- Square determinant in the chosen basis of a finite-dimensional space. -/
def SquareDet {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) : Prop :=
  IsSquare (LinearMap.BilinForm.toMatrix (finBasis F V) B).det

/-- The norm-one instance of the Wall determinant formula. -/
def WallSpinor (F : Type*) [Field F] : Prop :=
  ∀ (u : Vector F) (L : Vector F →ₗ[F] Vector F), form u = 1 → (∀ v, form (L v) = form v) →
    SquareDet (wallForm L) → SquareDet (wallForm ((symmetry u).comp L))

private theorem id_squareDet (F : Type*) [Field F] :
    SquareDet (wallForm (LinearMap.id : Vector F →ₗ[F] Vector F)) := by
  let L : Vector F →ₗ[F] Vector F := LinearMap.id
  have h : finrank F (movedSpace L) = 0 := by
    rw [movedSpace, show L = LinearMap.id from rfl, sub_self, LinearMap.range_zero, finrank_bot]
  let : IsEmpty (Fin (finrank F (movedSpace L))) := by rw [h]; infer_instance
  unfold SquareDet
  rw [Matrix.det_isEmpty]
  exact ⟨1, (one_mul _).symm⟩

private theorem spin_step (sp : WallSpinor F) (u : Vector F) (hu : form u = 1)
    (L : Vector F →ₗ[F] Vector F)
    (h : (∀ v, form (L v) = form v) ∧ SquareDet (wallForm L)) :
    (∀ v, form ((symmetry u).comp L v) = form v) ∧
      SquareDet (wallForm ((symmetry u).comp L)) :=
  ⟨fun v => (symmetry_form hu _).trans (h.1 v), sp u L hu h.1 h.2⟩

private def HasSquareDet (p : Equiv.Perm (Vector F)) : Prop :=
  ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = (p * signedSwap F) v) ∧
    (∀ v, form (L v) = form v) ∧ SquareDet (wallForm L)

private theorem spin_root (sp : WallSpinor F) (i j : Fin 8) (t : F)
    (p : Equiv.Perm (Vector F)) (hp : HasSquareDet p) : HasSquareDet (stepPerm i j t * p) := by
  by_cases h : i.val % 4 = j.val % 4
  · have e : stepPerm i j t = 1 := Equiv.ext fun x => by
      change step i j t x = x
      simp [step, h]
    rwa [e, one_mul]
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := step_four_symmetries i j t h
  obtain ⟨L,eq,hh⟩ := hp
  refine ⟨_, ?_, spin_step sp a ha _ (spin_step sp b hb _
    (spin_step sp c hc _ (spin_step sp d hd L hh)))⟩
  intro v
  rw [mul_assoc]
  change symmetry a (symmetry b (symmetry c (symmetry d (L v)))) = step i j t _
  rw [e, eq]

private theorem spin_coset (sp : WallSpinor F) (p : Equiv.Perm (Vector F))
    (hp : p ∈ elementary F) : HasSquareDet p := by
  induction hp using Subgroup.closure_induction_left with
  | one =>
    have hu : form (base : Vector F) = 1 := by simp [form,base]
    refine ⟨_, ?_, spin_step sp base hu LinearMap.id ⟨fun _ => rfl,id_squareDet F⟩⟩
    intro v
    rw [one_mul, LinearMap.comp_apply, LinearMap.id_apply, symmetry_base]
  | mul_left x hx p _ ih =>
    obtain ⟨i,j,t,rfl⟩ := hx
    exact spin_root sp i j t p ih
  | inv_mul_cancel x hx p _ ih =>
    obtain ⟨i,j,t,rfl⟩ := hx
    have inv : (stepPerm i j t)⁻¹ = stepPerm i j (-t) := Equiv.ext fun _ => rfl
    rw [inv]
    exact spin_root sp i j (-t) p ih

/-- The entire coset has square Wall determinant. -/
theorem coset_squareDet (sp : WallSpinor F) (x : elementary F) :
    SquareDet (wallForm (elementary_signedSwap_det x).choose) := by
  obtain ⟨L,h,_,sq⟩ := spin_coset sp x.val x.property
  have e : (elementary_signedSwap_det x).choose = L :=
    LinearMap.ext fun v => ((elementary_signedSwap_det x).choose_spec.1 v).trans (h v).symm
  rw [e]
  exact sq

end Doro.D4
