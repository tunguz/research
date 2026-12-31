import Turns.LeadingBridge
import Turns.CyclicReduction

/-!
# The one-unit cyclic transformation over an ultrametric field

The change of variables is performed inside the closed unit ball. Its
determinant stays a unit and its six coordinates stay in the maximal
ideal. No bound on the ramification index or completeness assumption
enters the argument.
-/

noncomputable section
namespace Turns.CyclicAlgebra

section BaseChange
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_M (a b u v c d : R) :
    f.mapMatrix (M a b u v c d) = M (f a) (f b) (f u) (f v) (f c) (f d) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, M, D, H, K]

theorem map_U₀ (z : R) : f.mapMatrix (U₀ z) = U₀ (f z) := by
  ext (i | i) (j | j) <;>
    simp [RingHom.mapMatrix_apply, U₀, Matrix.one_apply, apply_ite] <;> split_ifs <;> simp_all

theorem map_transform {U A : Full R} (hu : IsUnit (1 - U * A).det) :
    f.mapMatrix (transform U A) = transform (f.mapMatrix U) (f.mapMatrix A) := by
  have h := congrArg f.mapMatrix (Matrix.mul_nonsing_inv (1 - U * A) hu)
  rw [map_mul, map_sub, map_one, map_mul] at h
  rw [transform, transform, map_mul, Matrix.inv_eq_right_inv h]

end BaseChange

section Normed
open IsUltrametricDist IsLocalRing
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- The integral subring for the given norm. -/
def disc (F : Type*) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' := fun {x y} hx hy => (norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := fun {x y} hx hy => by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx
  neg_mem' := fun {x} hx => by change ‖-x‖ ≤ 1; rwa [norm_neg]
  zero_mem' := by change ‖(0 : F)‖ ≤ 1; simp
  one_mem' := norm_one.le

theorem norm_sub_one (x : F) (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  have he : ‖-x‖ < ‖(1 : F)‖ := by simpa using hx
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm he.ne', max_eq_left he.le, norm_one]

theorem disc_unit (x : disc F) : IsUnit x ↔ ‖(x : F)‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h.exists_right_inv
    have hp : (x : F) * (y : F) = 1 := congrArg Subtype.val hy
    exact le_antisymm x.property (by
      simpa only [← norm_mul, hp, norm_one] using
        mul_le_of_le_one_right (norm_nonneg (x : F)) (show ‖(y : F)‖ ≤ 1 from y.property))
  · intro h
    have h0 : (x : F) ≠ 0 := by
      intro hx
      rw [hx, norm_zero] at h
      exact zero_ne_one h
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, ?_⟩, ?_⟩
    · change ‖(x : F)⁻¹‖ ≤ 1
      rw [norm_inv, h, inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ h0)

instance disc_local (F : Type*) [NormedField F] [IsUltrametricDist F] : IsLocalRing (disc F) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [disc_unit, disc_unit]
  rcases (show ‖(x : F)‖ ≤ 1 from x.property).eq_or_lt with he | hl
  · exact .inl he
  · exact .inr (norm_sub_one (x : F) hl)

theorem disc_small (x : disc F) : x ∈ maximalIdeal (disc F) ↔ ‖(x : F)‖ < 1 := by
  rw [← not_iff_not, notMem_maximalIdeal, disc_unit, not_lt]
  exact ⟨fun he => he.ge, fun hl => le_antisymm x.property hl⟩

theorem bounded_h₀ {δ : F} (hδ : ‖δ‖ < 1) : ‖2 / (1 - δ)‖ ≤ 1 := by
  rw [norm_div, norm_sub_one δ hδ, div_one]
  simpa using norm_natCast_le_one F 2

theorem transform_small {U A : Full F}
    (hu : ∀ i j, ‖U i j‖ ≤ 1) (ha : ∀ i j, ‖A i j‖ < 1) :
    IsUnit (1 - U * A).det ∧ ∀ i j, ‖transform U A i j‖ < 1 := by
  let f := (disc F).subtype
  let V : Full (disc F) := Matrix.of fun i j => ⟨U i j, hu i j⟩
  let B : Full (disc F) := Matrix.of fun i j => ⟨A i j, (ha i j).le⟩
  have hB : (residue (disc F)).mapMatrix B = 0 := by
    ext i j
    exact (residue_eq_zero_iff _).mpr ((disc_small _).mpr (ha i j))
  have hi : IsUnit (1 - V * B).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, map_sub, map_one, map_mul,
      hB, Matrix.mul_zero, sub_zero, Matrix.det_one]
    exact one_ne_zero
  have hi' := hi.map f
  rw [RingHom.map_det, map_sub, map_one, map_mul] at hi'
  have hC : (residue (disc F)).mapMatrix (transform V B) = 0 := by
    rw [transform, map_mul, hB, Matrix.zero_mul]
  refine ⟨hi', fun i j => ?_⟩
  change ‖transform (f.mapMatrix V) (f.mapMatrix B) i j‖ < 1
  rw [← map_transform f hi]
  exact (disc_small _).mp ((residue_eq_zero_iff _).mp
    (congrArg (fun X : Full (ResidueField (disc F)) => X i j) hC))

end Normed
end Turns.CyclicAlgebra

namespace Turns.Leading
open CyclicAlgebra
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- The analytic hypotheses at the transformed point follow from smallness
of the scaled original entries alone. -/
theorem exists_transform {δ a b u v c d : F}
    (hδ : ‖δ‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1)
    (hv : ‖v‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    IsUnit (1 - U₀ (2 / (1 - δ)) * M a b u v c d).det ∧
      ∃ x : Parameters F, x.δ = δ ∧
        transform (U₀ (2 / (1 - δ))) (M a b u v c d) = x.block ∧ x.Small := by
  let f := (disc F).subtype
  let h₀ : disc F := ⟨2 / (1 - δ), bounded_h₀ hδ⟩
  have h : Small (R := disc F) ⟨a,ha.le⟩ ⟨b,hb.le⟩ ⟨u,hu.le⟩ ⟨v,hv.le⟩
      ⟨c,hc.le⟩ ⟨d,hd.le⟩ := by
    simp only [CyclicAlgebra.Small, disc_small]
    exact ⟨ha,hb,hu,hv,hc,hd⟩
  have hi := h.unit_det (U₀ h₀)
  have hi' := hi.map f
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_U₀, map_M] at hi'
  obtain ⟨α,γ,ξ,η,u₃,u₄,ht,hx⟩ := h.transform (U₀_mem h₀)
  have ht' := congrArg f.mapMatrix ht
  rw [map_transform f hi, map_U₀, map_M, map_M] at ht'
  simp only [CyclicAlgebra.Small, disc_small] at hx
  obtain ⟨hα,hγ,hξ,hη,h₃,h₄⟩ := hx
  exact ⟨hi', ⟨f α,f γ,f ξ,f η,f u₃,f u₄,δ⟩, rfl, ht', hα,hγ,hξ,hη,h₃,h₄,hδ⟩

end Turns.Leading
