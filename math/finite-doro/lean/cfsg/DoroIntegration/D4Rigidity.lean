import DoroIntegration.D4Shape

/-! # Uniqueness of the two outer parameters

The pinned rotation preserves the two opposite unipotent groups.
For an inner automorphism with a possible diagram transposition, multiply
it by its rotate. The diagram of the product is a power of the rotation,
and is nontrivial for every nonidentity permutation of the three arms.
This reduces the uniqueness test to the rotation subgroup.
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


variable {a : MulAut (G F)} {p : S₃} {σ : RingAut F}

theorem Shape.pos (h : Shape a p σ) (i : Fin Tag.D4.rank) :
    (simplePosSubgroup .D4 F i).map a.toMonoidHom =
    simplePosSubgroup .D4 F (armPerm p i) := by
  obtain ⟨d,hd⟩ := h
  exact map_simplePosSubgroup_of_adjX (f := fun c => (d i : F) * σ c)
    (fun z => ⟨σ.symm (((d i)⁻¹ : Fˣ).val * z), by simp⟩) (fun c => (hd i c).1)

theorem Shape.neg (h : Shape a p σ) (i : Fin Tag.D4.rank) :
    (simpleNegSubgroup .D4 F i).map a.toMonoidHom =
    simpleNegSubgroup .D4 F (armPerm p i) := by
  obtain ⟨d,hd⟩ := h
  exact map_simpleNegSubgroup_of_adjY (f := fun c => ((d i)⁻¹ : Fˣ).val * σ c)
    (fun z => ⟨σ.symm ((d i : F) * z), by simp⟩) (fun c => (hd i c).2)

variable [Finite F]

private theorem inner_power (g : G F) (h : Shape (MulAut.conj g) p σ)
    (hp : ∃ k : ℕ, p = s3PermFrame.ρ ^ k) : p = 1 ∧ σ = 1 := by
  obtain ⟨k,hk⟩ := hp
  have hπ : armPerm p = d4Rho ^ k := by
    rw [hk, map_pow, show armPerm s3PermFrame.ρ = d4Rho from arms_rho]
  have hm : MulAut.conj g ∈ unipotentPairAut .D4 F := by
    obtain ⟨b,δ,he⟩ := exists_normalAut_mul_graph (β := MulAut.conj g) (ε := k)
      (fun i => by rw [← hπ]; exact ⟨h.pos i,h.neg i⟩)
    rw [he]
    exact Subgroup.mul_mem _ (exactNormalAut_mem _ _ _) (d4Graph_mem k)
  obtain ⟨b,hb⟩ := exists_conj_eq_exactNormalAut_diag hm
  have hp' : p = 1 := by
    apply arms_inj
    change armPerm p = armPerm 1
    rw [map_one]
    apply Equiv.Perm.ext
    intro i
    have hi := h.pos i
    rw [hb, map_simplePosSubgroup_exactNormalAut, exactPerm_zero] at hi
    exact simplePosSubgroup_injective hi.symm
  refine ⟨hp', ?_⟩
  rw [hp'] at h
  obtain ⟨d,hd⟩ := h
  let i : Fin Tag.D4.rank := pinIndex .central
  have eq (t : F) : (b i : F) * t = (d i : F) * σ t := by
    have hxt := (hd i t).1
    rw [hb, exactNormalAut_adjX, exactPerm_zero, map_one] at hxt
    exact adjX_injective i hxt
  have he := eq 1
  rw [map_one, mul_one, mul_one] at he
  apply RingEquiv.ext
  intro t
  exact (mul_left_cancel₀ (d i).ne_zero (by simpa only [he] using eq t : (d i : F) * t = (d i : F) * σ t)).symm

private theorem rotate_product (p : S₃) :
    (∃ k : ℕ, p * (s3PermFrame.ρ * p * s3PermFrame.ρ⁻¹) = s3PermFrame.ρ ^ k) ∧
    (p * (s3PermFrame.ρ * p * s3PermFrame.ρ⁻¹) = 1 → p = 1) := by
  suffices h : ∀ q : S₃,
      (∃ k : Fin 3, q * (s3PermFrame.ρ * q * s3PermFrame.ρ⁻¹) = s3PermFrame.ρ ^ (k : ℕ)) ∧
      (q * (s3PermFrame.ρ * q * s3PermFrame.ρ⁻¹) = 1 → q = 1) by
    obtain ⟨⟨k,hk⟩,h1⟩ := h p
    exact ⟨⟨k,hk⟩,h1⟩
  decide +kernel

theorem Shape.inner (g : G F) (h : Shape (MulAut.conj g) p σ) : p = 1 ∧ σ = 1 := by
  let r := d4Graph F 1
  have hr : Shape r s3PermFrame.ρ 1 := by
    refine ⟨1, fun i t => ?_⟩
    rw [show armPerm s3PermFrame.ρ = d4Rho from arms_rho, Pi.one_apply,
      inv_one, Units.val_one, one_mul]
    exact ⟨by simpa only [pow_one] using! d4Graph_adjX (K := F) 1 i t,
      by simpa only [pow_one] using! d4Graph_adjY (K := F) 1 i t⟩
  have hprod := h.mul ((hr.mul h).mul hr.inv)
  have hc : r * MulAut.conj g * r⁻¹ = MulAut.conj (r g) := by
    apply MulEquiv.ext
    intro x
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]
  rw [hc, ← map_mul] at hprod
  have hp := (rotate_product p).2 (inner_power _ hprod (rotate_product p).1).1
  exact inner_power g h ⟨0, by rw [pow_zero, hp]⟩

end Doro.Imported.Split
