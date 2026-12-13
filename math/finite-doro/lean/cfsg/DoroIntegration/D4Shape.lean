import DoroIntegration.D4Arms

/-! # Diagram and field parameters on signed simple roots

A representative acts on each opposite pair by reciprocal scalings, a
common field map, and a permutation of the arms. We record the two
parameters that must survive passage to outer automorphisms.
-/

noncomputable section

namespace Doro.Imported.Split

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Lang.D4Three

local notation "S₃" => Equiv.Perm (Fin 3)
local notation "G" => adjointGroup Tag.D4
local notation "X" => adjX Tag.D4
local notation "Y" => adjY Tag.D4

variable {F : Type} [Field F]


abbrev armPerm : S₃ →* Equiv.Perm (Fin Tag.D4.rank) := arms

def Shape (a : MulAut (G F)) (p : S₃) (σ : RingAut F) : Prop :=
  ∃ d : Fin Tag.D4.rank → Fˣ, ∀ i t,
    a (X F i t) = X F (armPerm p i) ((d i : F) * σ t) ∧
    a (Y F i t) = Y F (armPerm p i) (((d i)⁻¹ : Fˣ).val * σ t)

variable {a b : MulAut (G F)} {p q : S₃} {σ τ : RingAut F}

theorem Shape.mul (ha : Shape a p σ) (hb : Shape b q τ) :
    Shape (a*b) (p*q) (σ*τ) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨c,hc⟩ := hb
  refine ⟨fun i => d (armPerm q i) * Units.map σ.toMonoidHom (c i), fun i t => ?_⟩
  have hs : (σ * τ) t = σ (τ t) := rfl
  rw [map_mul, Equiv.Perm.mul_apply, MulAut.mul_apply, MulAut.mul_apply,
    (hc i t).1, (hc i t).2, (hd _ _).1, (hd _ _).2, hs, mul_inv, ← map_inv]
  simp only [map_mul, Units.val_mul, Units.coe_map, mul_assoc]
  exact ⟨rfl,rfl⟩

theorem Shape.inv (ha : Shape a p σ) : Shape a⁻¹ p⁻¹ σ⁻¹ := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun i => Units.map σ.symm.toMonoidHom ((d (armPerm p⁻¹ i))⁻¹), fun i t => ?_⟩
  rw [← map_inv, inv_inv]
  constructor
  · apply a.injective
    rw [MulAut.apply_inv_self, (hd _ _).1, map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    change X F i t = X F i (_ * σ (σ.symm _ * σ.symm t))
    rw [map_mul, σ.apply_symm_apply, σ.apply_symm_apply, ← mul_assoc,
      Units.mul_inv, one_mul]
  · apply a.injective
    rw [MulAut.apply_inv_self, (hd _ _).2, map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    change Y F i t = Y F i (_ * σ (σ.symm _ * σ.symm t))
    rw [map_mul, σ.apply_symm_apply, σ.apply_symm_apply, ← mul_assoc,
      Units.inv_mul, one_mul]

theorem shape_diag (d : Fin Tag.D4.rank → Fˣ) : Shape (rootDiagAut .D4 F d) 1 1 := by
  rw [rootDiagAut_eq_exactNormalAut]
  refine ⟨d, fun i t => ?_⟩
  rw [exactNormalAut_adjX, exactNormalAut_adjY, map_one]
  exact ⟨rfl,rfl⟩

theorem Shape.diag (ha : Shape a 1 1) : ∃ d, a = rootDiagAut .D4 F d := by
  obtain ⟨d, hd⟩ := ha
  refine ⟨d, ?_⟩
  rw [rootDiagAut_eq_exactNormalAut]
  apply mulAut_ext_adjX_adjY <;> intro i t
  · rw [(hd _ _).1, map_one, exactNormalAut_adjX]; rfl
  · rw [(hd _ _).2, map_one, exactNormalAut_adjY]; rfl

structure Pins (e : Projective F ≃* G F) : Prop where
  x : ∀ n t, e (projectivePin n false t) = X F (pinIndex n) t
  y : ∀ n t, e (projectivePin n true t) = Y F (pinIndex n) t

variable {e : Projective F ≃* G F}

def graph (e : Projective F ≃* G F) (p : S₃) := MulAut.congr e (diagramHom F p)

theorem Pins.graphX (h : Pins e) (p : S₃) (i : Fin Tag.D4.rank) (t : F) :
    graph e p (X F i t) = X F (armPerm p i) t := by
  obtain ⟨n, rfl⟩ := pinIndex.surjective i
  erw [arms_apply, ← h.x, ← h.x]
  change e (diagramHom F p (e.symm (e _))) = _
  rw [e.symm_apply_apply, move_pin]

theorem Pins.graphY (h : Pins e) (p : S₃) (i : Fin Tag.D4.rank) (t : F) :
    graph e p (Y F i t) = Y F (armPerm p i) t := by
  obtain ⟨n, rfl⟩ := pinIndex.surjective i
  erw [arms_apply, ← h.y, ← h.y]
  change e (diagramHom F p (e.symm (e _))) = _
  rw [e.symm_apply_apply, move_pin]

theorem Pins.graph_shape (h : Pins e) (p : S₃) : Shape (graph e p) p 1 := by
  refine ⟨1, fun i t => ?_⟩
  rw [h.graphX, h.graphY, Pi.one_apply, inv_one, Units.val_one, one_mul]
  exact ⟨rfl,rfl⟩

theorem Pins.field_shape (h : Pins e) (f : MulAut (Projective F))
    (hf : ∀ n o t, f (projectivePin n o t) = projectivePin n o (σ t)) :
    Shape (MulAut.congr e f) 1 σ := by
  refine ⟨1, fun i t => ?_⟩
  rw [Pi.one_apply, inv_one, Units.val_one, one_mul, map_one, Equiv.Perm.one_apply]
  obtain ⟨n, rfl⟩ := pinIndex.surjective i
  rw [← h.x, ← h.x, ← h.y, ← h.y]
  change e (f (e.symm (e _))) = _ ∧ e (f (e.symm (e _))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, hf, hf]
  exact ⟨rfl,rfl⟩

end Doro.Imported.Split
