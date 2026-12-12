import CatalogCharts

/- Topological properties of the involution quotients in the shooting parametrization. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


section
variable {A : Type*} (f : A → A) (h : Function.Involutive f)

abbrev orbit := Quotient.mk (upTo f h)

theorem fibers (x y : A) : orbit f h x = orbit f h y ↔ x=y ∨ x=f y :=
  Quotient.eq

theorem collapsed (x : A) : orbit f h (f x)=orbit f h x := Quotient.sound (.inr rfl)

theorem saturation (U : Set A) : orbit f h ⁻¹' (orbit f h '' U) = U ∪ f ⁻¹' U := by
  ext x
  change (∃ z ∈ U,orbit f h z=orbit f h x) ↔ x ∈ U ∨ f x ∈ U
  simp only [fibers]
  constructor
  · rintro ⟨z,a,rfl|rfl⟩
    exact .inl a
    exact .inr a
  rintro (a|a)
  exact ⟨x,a,.inl rfl⟩
  exact ⟨f x,a,.inr rfl⟩

variable [TopologicalSpace A] (c : Continuous f)
include c

theorem open_orbit : IsOpenQuotientMap (orbit f h) := by
  have a : IsQuotientMap (orbit f h) := isQuotientMap_quotient_mk'
  refine ⟨a.surjective,a.continuous,fun U o => ?_⟩
  rw [← a.isCoinducing.isOpen_preimage,saturation]
  exact o.union (o.preimage c)

theorem proper_orbit : IsProperMap (orbit f h) := by
  have a : IsQuotientMap (orbit f h) := isQuotientMap_quotient_mk'
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨a.continuous,fun U o => ?_,fun y => ?_⟩
  · rw [← a.isCoinducing.isClosed_preimage,saturation]
    exact o.union (o.preimage c)
  obtain ⟨x,rfl⟩ := a.surjective y
  have e : orbit f h ⁻¹' {orbit f h x} = {x,f x} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,fibers,mem_insert_iff]
  rw [e]
  exact (finite_singleton _).insert _ |>.isCompact

theorem orbit_closure (S : Set A) :
    closure (orbit f h '' S) = orbit f h '' closure S :=
  (proper_orbit f h c).isClosedMap.closure_image_eq_of_continuous
    (open_orbit f h c).continuous S

theorem separated [T2Space A] : T2Space (Quotient (upTo f h)) := by
  rw [t2Space_iff_of_isOpenQuotientMap (open_orbit f h c)]
  simp only [fibers]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (c.comp continuous_snd))

theorem regular_orbits [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A] :
    T2Space (Quotient (upTo f h)) ∧ SecondCountableTopology (Quotient (upTo f h)) ∧
    LocallyCompactSpace (Quotient (upTo f h)) :=
  ⟨separated f h c,(open_orbit f h c).secondCountableTopology,(open_orbit f h c).locallyCompactSpace⟩
end

#print axioms fibers
#print axioms collapsed
#print axioms saturation
#print axioms open_orbit
#print axioms proper_orbit
#print axioms orbit_closure
#print axioms separated
#print axioms regular_orbits
end PC3461.Catalog
end
