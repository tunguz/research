import CatalogComponents

/- Shooting topology of global and local classes, with discrete lens labels. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


instance : TopologicalSpace Label := ⊥
instance : DiscreteTopology Label := ⟨rfl⟩
instance : Countable Label := by
  let g : Label → ℕ × ℕ := fun x => (x.order,x.residue.val.val)
  have i : Function.Injective g := by
    rintro ⟨m,s,q⟩ ⟨n,t,w⟩ e
    change (m,q.val.val)=(n,w.val.val) at e
    obtain ⟨rfl,r⟩ := Prod.mk.inj e
    have a : q=w := Units.ext (ZMod.val_injective _ r)
    subst w
    rfl
  exact i.countable

theorem continuous_exchange : Continuous exchange := by
  have a : Continuous Label.inverse := continuous_of_discreteTopology
  exact (continuous_flip.comp continuous_fst).prodMk (a.comp continuous_snd)

theorem local_topology : T2Space (Quotient unordered) ∧
    SecondCountableTopology (Quotient unordered) ∧ LocallyCompactSpace (Quotient unordered) ∧
    IsOpenQuotientMap (Quotient.mk unordered) ∧ IsProperMap (Quotient.mk unordered) := by
  obtain ⟨t,s,l⟩ := regular_orbits _ Point.twice continuous_flip
  exact ⟨t,s,l,open_orbit _ Point.twice continuous_flip,proper_orbit _ Point.twice continuous_flip⟩

theorem global_topology : T2Space (Quotient synchronized) ∧
    SecondCountableTopology (Quotient synchronized) ∧ LocallyCompactSpace (Quotient synchronized) ∧
    IsOpenQuotientMap (Quotient.mk synchronized) ∧ IsProperMap (Quotient.mk synchronized) := by
  obtain ⟨t,s,l⟩ := regular_orbits _ exchange_twice continuous_exchange
  exact ⟨t,s,l,open_orbit _ exchange_twice continuous_exchange,
    proper_orbit _ exchange_twice continuous_exchange⟩

def labelled (S : Set Point) : Set Entry := Prod.fst ⁻¹' S

theorem labels {S : Set Point} {X : Point} (p : X ∈ S) (q : Label) :
    connectedComponentIn (labelled S) (X,q) = (fun Y => (Y,q)) '' connectedComponentIn S X := by
  have d : (X,q) ∈ labelled S := p
  have k : Continuous (fun Y : Point => (Y,q)) := continuous_id.prodMk continuous_const
  have l : (fun Y => (Y,q)) '' S ⊆ labelled S := by rintro _ ⟨y,g,rfl⟩; exact g
  refine Subset.antisymm ?_ ((k.continuousOn.image_connectedComponentIn_subset p).trans
    (connectedComponentIn_mono (X,q) l))
  rintro ⟨Y,w⟩ h
  have r : w=q := (isPreconnected_connectedComponentIn.image Prod.snd continuous_snd.continuousOn).subsingleton
    (mem_image_of_mem Prod.snd h) (mem_image_of_mem Prod.snd (mem_connectedComponentIn d))
  subst w
  exact ⟨Y,connectedComponentIn_mono X (image_preimage_subset Prod.fst S)
    (continuous_fst.continuousOn.mapsTo_connectedComponentIn d h),rfl⟩

theorem member_label {S : Set Point} {X : Point} (p : X ∈ S) (Y : Point) (q w : Label) :
    (Y,w) ∈ connectedComponentIn (labelled S) (X,q) ↔
      Y ∈ connectedComponentIn S X ∧ w=q := by
  rw [labels p]
  simp [eq_comm]

#print axioms continuous_exchange
#print axioms local_topology
#print axioms global_topology
#print axioms labels
#print axioms member_label
end PC3461.Catalog
end
