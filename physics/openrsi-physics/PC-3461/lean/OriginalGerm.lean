import OriginalPresent

/- The lens label is invisible to an arbitrarily small neighborhood, including one centered at a collapsed circle. Matching profiles give local isometries at every source point. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable {J : Type*} [TopologicalSpace J] [AddAction Torus J]
    {A' : MetricAtlas J} {F' : J → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

def SameProfile (M N : Space) :=
  M.K = N.K ∧ ∃ u : ℝ, u^2=1 ∧ Same u M.G M.P M.Q N.G N.P N.Q

theorem partial_iff {φ : Throat.Map q w} :
    Throat.AtlasTest M N φ ↔ CarriesOn (disks M q) (disks N w) φ 1 := by
  constructor
  · rintro h _ ⟨s,ψ,D,hs,rfl⟩ _ ⟨t,χ,B,ht,rfl⟩ x hx src f cf hf e
    obtain ⟨a,m⟩ := h _ _ _ _ hs ht D B x hx src f cf hf e
    exact ⟨a,fun u => (m u).symm.trans (one_mul _).symm⟩
  intro h s ψ t χ hs ht D B x hx src f cf hf e
  obtain ⟨a,m⟩ := h _ ⟨s,ψ,D,hs,rfl⟩ _ ⟨t,χ,B,ht,rfl⟩ x hx src f cf hf e
  exact ⟨a,fun u => ((m u).trans (one_mul _)).symm⟩

theorem local_label (fa : Full M) (ha : Twisted M) (w : (ZMod n)ˣ) (x : Spacetime q) :
    ∃ ψ : Throat.Map q w, x ∈ ψ.source ∧ CarriesOn (disks M q) (disks M w) ψ 1 := by
  obtain ⟨s,θ,hs,y,hy,eq⟩ := Atlas.surj x
  let D := Atlas.resolve ha hs
  obtain ⟨i,hi,pi,_,bi⟩ := present (P:=disk q s θ D)
    (atlas_iff.mp (Atlas.consistent fa ha q)) ⟨s,θ,D,hs,rfl⟩ (x:=y) hy
  obtain ⟨j,hj,_,aj,_⟩ := present (P:=disk w s θ D)
    (atlas_iff.mp (Atlas.consistent fa ha w)) ⟨s,θ,D,hs,rfl⟩ (x:=y) hy
  have yi : i y=x := by rw [← pi]; exact eq
  refine ⟨i.symm.trans j,?_,?_⟩
  · rw [← yi,OpenPartialHomeomorph.trans_source]
    exact ⟨i.map_source hi,show i.symm (i y) ∈ j.source by rw [i.left_inv hi]; exact hj⟩
  have a : CarriesOn {flat D.field} (disks M w) j 1 := aj
  have b : CarriesOn (disks M q) {flat D.field} i.symm 1 := bi
  simpa only [one_mul] using b.trans a (single_cover _)

theorem germ (fa : Full M) (fb : Full N) (ha : Twisted M) (hb : Twisted N)
    (w : (ZMod n)ˣ) (x : Spacetime q) (h : SameProfile M N) :
    ∃ φ : Throat.Map q w, x ∈ φ.source ∧ CarriesOn (disks M q) (disks N w) φ 1 := by
  obtain ⟨kk,u,sg,s⟩ := h
  let l := if swap u then q⁻¹ else q
  obtain ⟨φ,k⟩ := (Atlas.classification q l fa fb ha hb).mpr ⟨rfl,kk,u,sg,s,HEq.rfl⟩
  obtain ⟨ψ,e,t⟩ := local_label fb hb w (φ x)
  refine ⟨φ.toOpenPartialHomeomorph.trans ψ,⟨trivial,e⟩,?_⟩
  simpa only [one_mul] using (atlas_iff.mp k).partial_map.trans t (disks_cover hb l)

#print axioms partial_iff
#print axioms local_label
#print axioms germ
end PC3461.Original
end
