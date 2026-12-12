import Comparison

/- A circle-valued function lifts through a compact simply connected space. The maximum of the lifts on each fiber is continuous for an open surjection. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

def Lifts (X : Type*) [TopologicalSpace X] :=
  ∀ f : X → UnitAddCircle, Continuous f → ∀ (x : X) (s : ℝ), (s : UnitAddCircle) = f x →
    ∃ g : X → ℝ, Continuous g ∧ g x = s ∧ ∀ y, (g y : UnitAddCircle) = f y

variable [T2Space X] {W : Type*} [TopologicalSpace W] [CompactSpace W]

private theorem maximum {π : W → X} (c : Continuous π) (o : IsOpenMap π)
    (s : Function.Surjective π) (f : W → ℝ) (h : Continuous f) :
    ∃ p : X → W, Function.RightInverse p π ∧ Continuous (f ∘ p) := by
  have e x : ∃ a ∈ π ⁻¹' {x}, IsMaxOn f (π ⁻¹' {x}) a := by
    obtain ⟨b,hb⟩ := s x
    exact ((isClosed_singleton.preimage c).isCompact).exists_isMaxOn
      ⟨b,hb⟩ h.continuousOn
  choose p hp hm using e
  have r (x : X) : π (p x) = x := hp x
  refine ⟨p,r,continuous_iff_continuousAt.mpr fun x => ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have u := o _ (isOpen_lt (continuous_const (y:=a)) h)
    filter_upwards [u.mem_nhds (show x ∈ π '' {w | a < f w} from ⟨p x,ha,r x⟩)] with y hy
    obtain ⟨z,hz,ez⟩ := hy
    exact lt_of_lt_of_le hz (hm y ez)
  · intro b hb
    have cl := ((isClosed_le (continuous_const (y:=b)) h).isCompact.image c).isClosed
    have n : x ∉ π '' {w | b ≤ f w} := by
      rintro ⟨w,hw,ew⟩
      exact (not_le_of_gt hb) (le_trans hw (hm x ew))
    filter_upwards [cl.isOpen_compl.mem_nhds n] with y hy
    exact lt_of_not_ge (fun h => hy ⟨p y,h,r y⟩)

theorem descends [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    {π : W → X} (c : Continuous π) (o : IsOpenMap π) (s : Function.Surjective π) :
    Lifts X := by
  intro f cf x b e
  let exp := ((↑) : ℝ → UnitAddCircle)
  have cover : IsCoveringMap exp := AddCircle.isCoveringMap_coe 1
  obtain ⟨a,ha⟩ := s x
  let F : C(W,UnitAddCircle) := ⟨f ∘ π,cf.comp c⟩
  have h : exp b = F a := e.trans (congrArg f ha.symm)
  obtain ⟨G,⟨_,eg⟩,_⟩ := cover.existsUnique_continuousMap_lifts F a b h
  obtain ⟨p,hp,cp⟩ := maximum c o s G G.continuous
  have val (y) : (G (p y) : UnitAddCircle) = f y :=
    (congrFun eg (p y)).trans (congrArg f (hp y))
  refine ⟨fun y => G (p y) - G (p x) + b,(cp.sub continuous_const).add continuous_const,
    by simp,?_⟩
  intro y
  rw [AddCircle.coe_add,AddCircle.coe_sub,val,val,e,sub_add_cancel]

#print axioms descends
end PC3461.Line
end
