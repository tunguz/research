import KerrResult
import PairLocal

/- No compact-leaf assumption is needed to rule out a local Kerr
isometry. Arbitrarily small open subsets of the completed atlas suffice,
even if the chosen base point or its image lies on an axis. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry
variable {m n : ℕ} [NeZero m] [NeZero n] {Λ : ℝ} {a b : Space}
  {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

/-- Reflection of the profile is allowed independently of the labels
when the neighborhood need not contain any complete leaf. -/
theorem local_profiles (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    {φ : Throat.Map q w} (nonempty : φ.source.Nonempty) (iso : Throat.AtlasTest a b φ) :
    a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q := by
  obtain ⟨p,hp,rp⟩ := (Global.ambient ha q).dense.inter_open_nonempty φ.source
    φ.open_source nonempty
  let A := φ.source ∩ projection a q '' band
  have na : (φ '' A).Nonempty := ⟨_,_,⟨hp,rp⟩,rfl⟩
  have oa : IsOpen (φ '' A) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter (Global.ambient ha q).isOpen)
      inter_subset_left
  obtain ⟨_,⟨z,⟨hz,⟨x,hx,rfl⟩⟩,rfl⟩,h⟩ :=
    (Global.ambient hb w).dense.inter_open_nonempty (φ '' A) oa na
  obtain ⟨s,f,_,e,_⟩ := (iso.restrict fa fb ha hb).local_lifts fa fb ha hb x hx hz h
  obtain ⟨kk,u,sg,same,_⟩ := rigid e (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  exact ⟨kk,u,sg,same⟩

theorem local_necessary (fa : Full a) (ha : Twisted a) (p : Horizon)
    {φ : Throat.Map q w} (nonempty : φ.source.Nonempty)
    (iso : Throat.AtlasTest a p.frame.space φ) : ∃ μ s : ℝ, EqOn a.G (G μ s) I := by
  obtain ⟨kk,u,sg,same⟩ := local_profiles fa p.frame.full ha p.frame.twisted nonempty iso
  let l := if swap u then q⁻¹ else q
  obtain ⟨ψ,e⟩ := (Atlas.classification q l fa p.frame.full ha p.frame.twisted).mpr
    ⟨rfl,kk,u,sg,same,HEq.rfl⟩
  exact necessary fa ha p (φ:=ψ) e

theorem local_iff (hl : Λ < 0) (fa : Full a) (ha : Twisted a) (q : (ZMod n)ˣ) :
    (∃ μ s : ℝ, EqOn a.G (G μ s) I) ↔
      ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Throat.Map q q, φ.source.Nonempty ∧
        Throat.AtlasTest a p.frame.space φ := by
  constructor
  · intro h
    obtain ⟨p,e,φ,hφ,iso⟩ := (compact_leaf hl fa ha q 0 0).mp h
    exact ⟨p,e,φ,⟨_,hφ (orbit q (initial 0))⟩,iso⟩
  rintro ⟨p,_,φ,src,e⟩
  exact local_necessary fa ha p src e

theorem horizon_iff (hl : Λ < 0) (fa : Full a) (ha : Twisted a) (q : (ZMod n)ˣ) :
    (∃ μ s : ℝ, EqOn a.G (G μ s) I) ↔
      ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Global.Horizon q ≃ₜ Global.Horizon q,
        Pair.Preserves a p.frame.space q q φ := by
  rw [isometric hl fa ha q]
  exact exists_congr fun p => and_congr_right fun _ =>
    (Pair.isometry_iff q q fa p.frame.full ha p.frame.twisted).symm

#print axioms local_profiles
#print axioms local_necessary
#print axioms local_iff
#print axioms horizon_iff
end PC3461.Kerr
end
