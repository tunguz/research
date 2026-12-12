import SphereSlice

/- The descended effective rotations preserve both tensors in every
solid-torus chart, also for homogeneous profiles. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open LensTorus Orbit Global
variable {n : ℕ} [NeZero n] (q : (ZMod n)ˣ)

def rotation (t : Torus) : Horizon q ≃ₜ Horizon q where
  toFun y := t +ᵥ y
  invFun y := (-t) +ᵥ y
  left_inv _ := by dsimp; rw [← add_vadd,neg_add_cancel,zero_vadd]
  right_inv _ := by dsimp; rw [← add_vadd,add_neg_cancel,zero_vadd]
  continuous_toFun := (joint q).comp ((continuous_const (y:=t)).prodMk continuous_id)
  continuous_invFun := (joint q).comp ((continuous_const (y:= -t)).prodMk continuous_id)

theorem rotation_preserves {a : Space} (fa : Full a) (ha : Twisted a) (t : Torus) :
    Pair.Preserves a a q q (rotation q t) ∧
      Atlas.Preserves a a q q (Pair.promote (rotation q t)) := by
  rw [Pair.product_iff fa fa ha ha,and_self]
  obtain ⟨s,rfl⟩ := surj q t
  have id : Same 1 a.G a.P a.Q a.G a.P a.Q := fun _ _ => by simp
  apply Atlas.extend fa fa ha ha
  apply Nonhom.converse (θ:=s) (d:=0) fa fa ha ha rfl one_ne_zero (by norm_num) id
  intro V R z
  change (V,R,wind q s +ᵥ orbit q z) = _
  rw [acts]
  norm_num [exchange,swap]

theorem torus {a : Space} (fa : Full a) (ha : Twisted a) :
    ContinuousVAdd Torus (Horizon q) ∧
      (∀ t : Torus, (∀ y : Horizon q, t +ᵥ y = y) → t = 0) ∧
      Nonempty (Slice (P q) Q (Horizon q)) ∧
      (turns (P q) Q).ker = deck q ∧ periods (P q) Q = LensLattice.lattice q ∧
      (∀ t : Torus, Pair.Preserves a a q q (rotation q t) ∧
        Atlas.Preserves a a q q (Pair.promote (rotation q t))) :=
  ⟨continuous q,effective q,⟨slice q⟩,kernel q,lattice (kernel q),rotation_preserves q fa ha⟩

#print axioms rotation_preserves
#print axioms torus
end PC3461.Spherical
end
