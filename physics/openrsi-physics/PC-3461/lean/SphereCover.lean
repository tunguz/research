import SphereHomeo

/- For every label the universal cover is the simply connected S³
and the actual fundamental group is cyclic of the stated order. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open Global LensTorus

variable {n : ℕ} [NeZero n] (q : (ZMod n)ˣ)

def encode : ZMod n →+ (deck q) where
  toFun z := ⟨torsion n (z,z*q.val),⟨_,show (z,z*q.val) ∈ NegativeLens.graph q from rfl,rfl⟩⟩
  map_zero' := by apply Subtype.ext; simp; exact map_zero (torsion n)
  map_add' := by
    intro u w
    apply Subtype.ext
    change torsion n (u+w,(u+w)*q.val) =
      torsion n (u,u*q.val)+torsion n (w,w*q.val)
    rw [← map_add,add_mul]
    rfl

theorem bijective : Function.Bijective (encode q) := by
  have inj : Function.Injective (encode q) := by
    intro z w eq
    exact congrArg Prod.fst (torsion_injective n
      (show torsion n (z,z*q.val) = torsion n (w,w*q.val) from congrArg Subtype.val eq))
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [order,Nat.card_eq_fintype_card,ZMod.card]⟩

def reverse (G : Type) [CommGroup G] : Gᵐᵒᵖ ≃* G where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' u w := mul_comm w.unop u.unop

theorem fundamental (y : Horizon q) :
    Nonempty (FundamentalGroup (Horizon q) y ≃* Multiplicative (ZMod n)) := by
  have := simple
  obtain ⟨z,rfl⟩ := orbit_surj q y
  have cov : IsAddQuotientCoveringMap (orbit q) (deck q) :=
    isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
  have e := cov.fundamentalGroupEquiv (x:=orbit q z) ⟨z,rfl⟩
  exact ⟨(e.trans (reverse _)).trans
    (AddEquiv.toMultiplicative (AddEquiv.ofBijective (encode q) (bijective q)).symm)⟩

theorem topology :
    CompactSpace (Horizon q) ∧ PathConnectedSpace (Horizon q) ∧
    LocallyPathConnectedSpace (Horizon q) ∧ SimplyConnectedSpace S3 ∧
    IsCoveringMap (orbit q) ∧ Function.Surjective (orbit q) ∧
    ∀ y : Horizon q, Nonempty (FundamentalGroup (Horizon q) y ≃* Multiplicative (ZMod n)) := by
  have := simple
  have := compact
  have := local_paths
  exact ⟨(orbit_surj q).compactSpace (orbit_cont q),
    (orbit_surj q).pathConnectedSpace (orbit_cont q),
    ((covering q).isQuotientMap (orbit_surj q)).locallyPathConnectedSpace,simple,
    covering q,orbit_surj q,fundamental q⟩

#print axioms bijective
#print axioms fundamental
#print axioms topology
end PC3461.Spherical
end
