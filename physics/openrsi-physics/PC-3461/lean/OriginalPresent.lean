import OriginalPartial

/- Realize a single local chart and its inverse as metric comparisons. This will allow local comparison of arbitrary cyclic labels, even at the axes. -/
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

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {𝒜 : Set (Patch X)} {ℬ : Set (Patch Y)} {𝒞 : Set (Patch Z)}
    {P : Patch X} {Q : Patch Y} {R : Patch Z} {x y : E} {f g : E → E}
    {φ : OpenPartialHomeomorph X Y} {ψ : OpenPartialHomeomorph Y Z} {c t : ℝ}

def flat (B : E → E → ℝ) : Patch E :=
  ⟨univ,id,B,isOpen_univ,fun _ _ => ⟨(Homeomorph.refl E).toOpenPartialHomeomorph,trivial,rfl⟩⟩

theorem single_cover (B : E → E → ℝ) : Covers {flat B} :=
  fun x => ⟨flat B,rfl,x,trivial,rfl⟩

theorem present (h : Carries 𝒜 𝒜 (Homeomorph.refl _) 1) (p : P ∈ 𝒜)
    (hx : x ∈ P.dom) :
    ∃ i : OpenPartialHomeomorph E X, x ∈ i.source ∧ P.proj=i ∧
      CarriesOn {flat P.sq} 𝒜 i 1 ∧ CarriesOn 𝒜 {flat P.sq} i.symm 1 := by
  obtain ⟨u,m,e⟩ := P.chart _ hx
  let i := u.restrOpen P.dom P.opened
  have inc : i.source ⊆ P.dom := inter_subset_right
  have eq : P.proj=i := e
  refine ⟨i,⟨m,hx⟩,eq,?_,?_⟩
  · rintro _ rfl R hr y _ hy f cf hf l
    refine h P p R hr y (inc hy) f cf hf ?_
    filter_upwards [l] with z hz
    rw [eq]
    exact hz
  rintro R hr _ rfl y hy sy f cf _ l
  have q : ∀ᶠ z in 𝓝 y, f z=i.symm (R.proj z) := l
  have b : f y ∈ P.dom := q.self_of_nhds.symm ▸ inc (i.map_target sy)
  refine h R hr P p y hy f cf b ?_
  filter_upwards [q,(R.chart.continuousAt hy).eventually (i.open_target.eventually_mem sy)]
    with z hz iz
  rw [eq,hz]
  exact i.right_inv iz

#print axioms single_cover
#print axioms present
end PC3461.Original
end
