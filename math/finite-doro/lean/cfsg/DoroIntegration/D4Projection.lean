import DoroIntegration.D4Normal
import DoroIntegration.D4Rigidity

/-! # Projections from the outer group of split D₄

The parameters are read on a representative preserving simple pairs.
The inner rigidity lemma shows that the two coordinates descend jointly.
-/

noncomputable section

namespace Doro.Imported.Split

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Lang.D4Three

local notation "S₃" => Equiv.Perm (Fin 3)
local notation "G" => adjointGroup Tag.D4
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner congr_conj)
local notation "Q" K:arg => Outer (G K)

variable {F : Type} [Field F]


abbrev quotient (F : Type) [Field F] : MulAut (G F) →* Q F := QuotientGroup.mk' (inner _)

theorem quotient_conj (g : G F) : quotient F (MulAut.conj g) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

def proj (e : Projective F ≃* G F) : MulAut (Projective F) →* Q F :=
  (quotient F).comp (MulAut.congr e).toMonoidHom

theorem proj_onto (e : Projective F ≃* G F) : Function.Surjective (proj e) :=
  (QuotientGroup.mk'_surjective (inner _)).comp (MulAut.congr e).surjective

theorem proj_ker (e : Projective F ≃* G F) :
    (proj e).ker = (MulAut.conj : Projective F →* _).range := by
  ext a
  change quotient F (MulAut.congr e a) = 1 ↔ _
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨e.symm g, (MulAut.congr e).injective ?_⟩
    rw [congr_conj, e.apply_symm_apply, hg]
  · rintro ⟨g,rfl⟩
    exact ⟨e g,(congr_conj e g).symm⟩

def Represents (x : Q F) (v : S₃ × RingAut F) : Prop :=
  ∃ a, quotient F a = x ∧ Shape a v.1 v.2

variable [Finite F] {e : Projective F ≃* G F}

theorem Represents.unique {x : Q F} {v w : S₃ × RingAut F}
    (hv : Represents x v) (hw : Represents x w) : v = w := by
  obtain ⟨a, ha, sa⟩ := hv
  obtain ⟨b, hb, sb⟩ := hw
  have he : quotient F (a*b⁻¹) = 1 := by rw [map_mul, map_inv, ha, hb, mul_inv_cancel]
  obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).mp he
  have s := sa.mul sb.inv
  rw [← hg] at s
  obtain ⟨hp,hσ⟩ := s.inner g
  exact Prod.ext (mul_inv_eq_one.mp hp) (mul_inv_eq_one.mp hσ)

theorem Pins.total (h : Pins e) (x : Q F) : ∃ v, Represents x v := by
  obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective (inner (G F)) x
  obtain ⟨g,a,p,σ,rfl,hs⟩ := h.normal α
  exact ⟨(p,σ), a, (show quotient F (MulAut.conj g * a) = quotient F a by
    rw [map_mul, quotient_conj, one_mul]).symm, hs⟩

def parts (h : Pins e) : Q F →* S₃ × RingAut F :=
  MonoidHom.mk' (fun x => (h.total x).choose) (by
    intro x y
    apply (h.total (x*y)).choose_spec.unique
    obtain ⟨a,ha,sa⟩ := (h.total x).choose_spec
    obtain ⟨b,hb,sb⟩ := (h.total y).choose_spec
    exact ⟨a*b, by rw [map_mul,ha,hb], sa.mul sb⟩)

theorem parts_spec (h : Pins e) (x : Q F) : Represents x (parts h x) :=
  (h.total x).choose_spec

theorem parts_shape (h : Pins e) {a : MulAut (G F)} {p : S₃} {σ : RingAut F}
    (s : Shape a p σ) : parts h (quotient F a) = (p,σ) :=
  (parts_spec h _).unique ⟨a,rfl,s⟩

theorem parts_graph (h : Pins e) (p : S₃) :
    parts h (proj e (diagramHom F p)) = (p,1) :=
  parts_shape h (h.graph_shape p)

theorem parts_field (h : Pins e) (f : MulAut (Projective F)) (σ : RingAut F)
    (hf : ∀ n o t, f (projectivePin n o t) = projectivePin n o (σ t)) :
    parts h (proj e f) = (1,σ) :=
  parts_shape h (h.field_shape f hf)

theorem parts_ker (h : Pins e) (x : Q F) :
    parts h x = 1 ↔ ∃ d, quotient F (rootDiagAut .D4 F d) = x := by
  constructor
  · intro hx
    have hrep := parts_spec h x
    rw [hx] at hrep
    obtain ⟨a,ha,sa⟩ := hrep
    obtain ⟨d,rfl⟩ := Shape.diag sa
    exact ⟨d,ha⟩
  · rintro ⟨d,rfl⟩
    exact parts_shape h (shape_diag d)

end Doro.Imported.Split
