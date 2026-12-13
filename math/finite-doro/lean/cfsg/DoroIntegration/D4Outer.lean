import DoroIntegration.D4Projection
import DoroIntegration.D4FieldSection
import DoroIntegration.D4DiagonalKernel

/-! # The two sections and the inner-diagonal subgroup

The outer quotient is that of the adjoint model. The field factor in
Doro's interface is the image of the field action on projective pins.
The joint kernel has representatives acting by reciprocal scalars.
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


variable [Finite F] {e : Projective F ≃* G F}
variable (h : Pins e) (L : RingAut F →* MulAut (Projective F))
    (hL : ∀ σ n o t, L σ (projectivePin n o t) = projectivePin n o (σ t))

def diagramPart : Q F →* S₃ := (MonoidHom.fst _ _).comp (parts h)

def fieldPart : Q F →* L.range :=
  L.rangeRestrict.comp ((MonoidHom.snd _ _).comp (parts h))

include h hL in
theorem field_faithful : Function.Injective L := by
  intro σ τ he
  have s := parts_field h _ σ (hL σ)
  rw [he, parts_field h _ τ (hL τ)] at s
  exact (congrArg Prod.snd s).symm

include hL in
theorem joint_ker (x : Q F) :
    diagramPart h x = 1 ∧ fieldPart h L x = 1 ↔ parts h x = 1 := by
  change (parts h x).1 = 1 ∧ L.rangeRestrict (parts h x).2 = 1 ↔ _
  constructor
  · rintro ⟨hp,hf⟩
    refine Prod.ext hp ((field_faithful h L hL) ?_)
    exact (congrArg Subtype.val hf).trans (map_one L).symm
  · intro hx
    rw [hx]
    exact ⟨rfl, map_one L.rangeRestrict⟩

theorem lift_parts (x : Q F) (hx : parts h x = 1) :
    ∃ t, proj e t = x ∧ PairedToral t := by
  obtain ⟨d,rfl⟩ := (parts_ker h x).mp hx
  refine ⟨_, ?_, paired_rootDiag e h.x h.y d⟩
  change quotient F (MulAut.congr e ((MulAut.congr e).symm _)) = _
  rw [MulEquiv.apply_symm_apply]

def outer : OuterData F L.range where
  Out := Q F
  π := proj e
  onto := proj_onto e
  kernel := proj_ker e
  diagram := diagramPart h
  fieldMap := fieldPart h L
  field_action := by
    rintro f ⟨σ,rfl⟩
    exact ⟨σ, hL σ⟩
  graph_section p := congrArg Prod.fst (parts_graph h p)
  graph_field p := by
    change L.rangeRestrict (parts h (proj e (diagramHom F p))).2 = 1
    rw [parts_graph]
    exact map_one _
  field_section := by
    rintro ⟨f,σ,rfl⟩
    change L.rangeRestrict (parts h (proj e (L σ))).2 = _
    rw [parts_field h _ σ (hL σ)]
    rfl
  field_diagram := by
    rintro ⟨f,σ,rfl⟩
    exact congrArg Prod.fst (parts_field h _ σ (hL σ))
  diagonal_sq x hd hf := by
    obtain ⟨t,rfl,ht⟩ := lift_parts h x ((joint_ker h L hL _).mp ⟨hd,hf⟩)
    exact ht.square _ (proj_ker e)
  diagonal_fixed x hd hf hc := by
    obtain ⟨t,rfl,ht⟩ := lift_parts h x ((joint_ker h L hL _).mp ⟨hd,hf⟩)
    exact ht.fixed _ (proj_ker e) hc

theorem torus : TorusLifts (outer h L hL) := by
  intro x hx
  obtain ⟨t,ht,hs⟩ := lift_parts h x ((joint_ker h L hL _).mp hx)
  exact ⟨t,ht,hs.toral⟩

theorem inndiag_iff (a : MulAut (Projective F)) :
    a ∈ (outer h L hL).inndiag ↔ ∃ g d,
      MulAut.congr e a = MulAut.conj g * rootDiagAut .D4 F d := by
  change (diagramPart h (proj e a) = 1 ∧ fieldPart h L (proj e a) = 1) ↔ _
  rw [joint_ker h L hL, parts_ker]
  change (∃ d, quotient F (rootDiagAut .D4 F d) = quotient F (MulAut.congr e a)) ↔ _
  constructor
  · rintro ⟨d,hd⟩
    have he : quotient F (MulAut.congr e a * (rootDiagAut .D4 F d)⁻¹) = 1 := by
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).mp he
    exact ⟨g,d,by rw [hg, inv_mul_cancel_right]⟩
  · rintro ⟨g,d,ha⟩
    exact ⟨d,by rw [ha, map_mul, quotient_conj, one_mul]⟩

end Doro.Imported.Split
