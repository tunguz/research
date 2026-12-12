import MatchLocal

/- The exact local matching equations make the admissible set locally
closed and identify the opposite-axis involution locally with restrictions
of analytic maps in the three ambient variables. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open Negative

def roots : Set Triple := {a | Admissible a.1 a.2.1 a.2.2}
abbrev Root := ↥roots

theorem locally_closed : IsLocallyClosed roots := by
  apply isLocallyClosed_iff_isLocallyClosedAt.mpr
  intro x hx
  obtain ⟨i,h⟩ := local_test (a:=x) hx
  let U := interior {a | Exact i a}
  refine ⟨U,mem_interior_iff_mem_nhds.mpr h |> isOpen_interior.mem_nhds,
    closure roots,isClosed_closure,Subset.antisymm (inter_subset_inter_right _ subset_closure) ?_⟩
  rintro y ⟨hy,cy⟩
  have e : Exact i y := interior_subset (s:={a | Exact i a}) hy
  have f : ContinuousAt (residual i) y := ((analytic i).2.1 y e.1).continuousAt
  refine ⟨hy,e.2.1.mpr ?_⟩
  by_contra n
  have m := (isOpen_interior.eventually_mem hy).and (f.eventually (isOpen_ne.eventually_mem n))
  obtain ⟨z,⟨j,k⟩,r⟩ := mem_closure_iff_nhds.mp cy _ m
  exact k ((show Exact i z from interior_subset (s:={a | Exact i a}) j).2.1.mp r)

theorem unique_end (x : Root) :
    ∃! b, Opposite x.val.2.2 (x.val.1,x.val.2.1) b :=
  (opposite_iff _).mp x.property

def other (x : Root) : ℝ × ℝ := (unique_end x).exists.choose

theorem exchange (x : Root) : Opposite x.val.2.2 (x.val.1,x.val.2.1) (other x) :=
  (unique_end x).exists.choose_spec

def swap (x : Root) : Root :=
  ⟨((other x).1,(other x).2,x.val.2.2),by
    obtain ⟨k,r,g,p,q,h,s,l,_⟩ := (exchange x).symm
    exact ⟨k,r,g,p,q,h,congrArg Prod.fst l,congrArg Prod.snd l,s⟩⟩

theorem twice (x : Root) : swap (swap x) = x := by
  have h : other (swap x) = (x.val.1,x.val.2.1) :=
    (unique_end (swap x)).unique (exchange (swap x)) (exchange x).symm
  apply Subtype.ext
  change ((other (swap x)).1,(other (swap x)).2,x.val.2.2) = x.val
  rw [h]

def flipMap (i : Index) (z : Triple) : Triple :=
  ((oppositeData i z).1,(oppositeData i z).2,z.2.2)

theorem local_extension (x : Root) : ∃ i, AnalyticAt ℝ (flipMap i) x.val ∧
    (∀ᶠ z in 𝓝 x.val, Exact i z) ∧ ∀ᶠ y in 𝓝 x, (swap y).val=flipMap i y.val := by
  obtain ⟨i,e⟩ := local_test (a:=x.val) x.property
  have j := (analytic i).2.2 x.val e.self_of_nhds.1
  refine ⟨i,(analyticAt_fst.comp j).prod ((analyticAt_snd.comp j).prod
    (analyticAt_snd.comp analyticAt_snd)),e,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually e] with y hy
  have k : oppositeData i y.val=other y := ((hy.2.2 _).mp (exchange y)).2
  rw [flipMap,k]
  rfl

theorem swap_cont : Continuous swap := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,h,_,e⟩ := local_extension x
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (h.continuousAt.comp (continuous_subtype_val.continuousAt (x:=x))).congr_of_eventuallyEq e

def exchangeHomeo : Root ≃ₜ Root where
  toFun := swap
  invFun := swap
  left_inv := twice
  right_inv := twice
  continuous_toFun := swap_cont
  continuous_invFun := swap_cont

#print axioms locally_closed
#print axioms local_extension
#print axioms exchangeHomeo
end PC3461.Match
end
