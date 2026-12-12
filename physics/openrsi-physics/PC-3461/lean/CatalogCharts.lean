import CatalogResolution
import MatchResult

/- The intrinsic topology in the normalized shooting variables, and the exact analytic charts for both ends. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


def parameters : Point ≃ Match.Root where
  toFun X := ⟨(X.axis.1,X.axis.2,X.K),X.ok⟩
  invFun x := ⟨x.val.2.2,(x.val.1,x.val.2.1),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace Point := TopologicalSpace.induced parameters inferInstance

def shooting : Point ≃ₜ Match.Root where
  toEquiv := parameters
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (parameters ∘ parameters.symm)
    simpa only [Equiv.self_comp_symm] using (continuous_id : Continuous (id : Match.Root → Match.Root)))

instance : T2Space Point := shooting.symm.t2Space
instance : SecondCountableTopology Point := shooting.secondCountableTopology
instance : LocallyCompactSpace Point := by
  let : LocallyCompactSpace Match.Root := Match.locally_closed.locallyCompactSpace
  exact shooting.symm.isOpenQuotientMap.locallyCompactSpace

theorem coordinates (X : Point) : shooting X.flip = Match.exchangeHomeo (shooting X) := by
  have e : X.other = Match.other (shooting X) :=
    Point.other_eq (Match.exchange (shooting X))
  apply Subtype.ext
  change (X.other.1,X.other.2,X.K)=((Match.other (shooting X)).1,(Match.other (shooting X)).2,X.K)
  rw [e]

theorem continuous_flip : Continuous Point.flip := by
  apply shooting.isInducing.continuous_iff.mpr
  exact (Match.exchangeHomeo.continuous.comp shooting.continuous).congr
    fun X => (coordinates X).symm

theorem closed_kerr : IsClosed {X : Point | X.onKerr} := by
  have h : Continuous (fun X : Point => (X.axis.1,X.axis.2,X.K)) :=
    continuous_subtype_val.comp shooting.continuous
  exact isClosed_eq h.snd.snd (((((continuous_const.mul h.fst).mul h.snd.fst).mul
    (continuous_const.sub h.fst))).mul (h.snd.fst.sub h.fst))

theorem open_nonKerr : IsOpen {X : Point | ¬X.onKerr} := closed_kerr.isOpen_compl

theorem closed_symmetric : IsClosed {X : Point | X=X.flip} :=
  isClosed_eq continuous_id continuous_flip

theorem chart (X : Point) :
    ∃ (i : Match.Index) (U : Set Match.Triple), IsOpen U ∧ (shooting X).val ∈ U ∧ U ⊆ Match.domain i ∧
      (∀ z ∈ U, (Admissible z.1 z.2.1 z.2.2 ↔ Match.residual i z=0) ∧ Match.Decodes i z) ∧
      ∀ Y : Point, (shooting Y).val ∈ U → Match.oppositeData i (shooting Y).val=Y.flip.axis := by
  obtain ⟨i,U,o,e,s,f⟩ := Match.neighborhood _ _ _ X.ok
  refine ⟨i,U,o,e,s,fun z h => ⟨(f z h).1,(f z h).2.2⟩,fun Y h => ?_⟩
  exact (((f _ h).2.1 _).mp Y.opposite).2


#print axioms shooting
#print axioms coordinates
#print axioms continuous_flip
#print axioms closed_kerr
#print axioms open_nonKerr
#print axioms closed_symmetric
#print axioms chart
end PC3461.Catalog
end
