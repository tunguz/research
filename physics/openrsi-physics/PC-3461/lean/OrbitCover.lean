import OrbitSlice

/- A compact simply connected universal cover rules out parallel
stabilizers. In that case an integer character would descend to a
circle retraction, contradicting boundedness of its real lift. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

variable {H : Type*} [TopologicalSpace H]

theorem no_circle {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    {π : W → H} (cov : IsCoveringMap π) (surj : Function.Surjective π)
    {F : H → UnitAddCircle} {s : UnitAddCircle → H}
    (cf : Continuous F) (cs : Continuous s) (eq : ∀ y, F (s y) = y) : False := by
  let exp := ((↑) : ℝ → UnitAddCircle)
  have cover : IsCoveringMap exp := AddCircle.isCoveringMap_coe 1
  let b : C(ℝ,H) := ⟨s ∘ exp,cs.comp cover.continuous⟩
  obtain ⟨x,hx⟩ := surj (b 0)
  obtain ⟨u,⟨u0,eu⟩,_⟩ := cov.existsUnique_continuousMap_lifts b 0 x hx
  let g : C(W,UnitAddCircle) := ⟨F ∘ π,cf.comp cov.continuous⟩
  have zero : exp 0 = g x := by
    change exp 0 = F (π x)
    rw [hx]
    exact (eq _).symm
  obtain ⟨G,⟨g0,eg⟩,_⟩ := cover.existsUnique_continuousMap_lifts g x 0 zero
  have main : exp ∘ (G ∘ u) = exp ∘ id := by
    rw [← Function.comp_assoc,eg]
    change (F ∘ π) ∘ _ = _
    rw [Function.comp_assoc,eu]
    exact funext fun t => eq (exp t)
  have e := cover.eq_of_comp_eq (G.continuous.comp u.continuous) continuous_id main 0
    (by rw [Function.comp_apply,u0,g0]; rfl)
  obtain ⟨B,hB⟩ := (isCompact_range G.continuous).bddAbove
  have upper := hB (show (B+1) ∈ Set.range G from ⟨u (B+1),congrFun e _⟩)
  linarith

variable {P Q : Rod}

def character (P : Rod) : Torus →+ UnitAddCircle where
  toFun t := P.1 • t.2-P.2 • t.1
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]; abel

theorem character_cont (P : Rod) : Continuous (character P) := by
  change Continuous (fun t : Torus => P.1 • t.2-P.2 • t.1)
  fun_prop

theorem character_circle (P Q : Rod) (s : UnitAddCircle) :
    character P (circle Q s) = det P Q • s := by
  change P.1 • Q.2 • s-P.2 • Q.1 • s = _
  unfold det
  module

namespace Diagram
variable [AddAction Torus H] (h : Diagram P Q H)

def orbitMap (z : Cylinder) := z.2 +ᵥ h.path z.1

theorem annihilator (hd : det P Q = 0) (x : Segment) (t : Torus)
    (ht : t +ᵥ h.path x = h.path x) : character P t = 0 := by
  by_cases hl : x.val = -1
  · obtain ⟨s,rfl⟩ := (h.left x hl t).mp ht
    rw [character_circle,show det P P = 0 by unfold det; ring,zero_smul]
  by_cases hr : x.val = 1
  · obtain ⟨s,rfl⟩ := (h.right x hr t).mp ht
    rw [character_circle,hd,zero_smul]
  have hi : x.val ∈ J := ⟨x.property.1.lt_of_ne (Ne.symm hl),x.property.2.lt_of_ne hr⟩
  rw [h.interior x hi _ ht,map_zero]

variable [T2Space H] [ContinuousVAdd Torus H]
include h in
theorem retract (hd : det P Q = 0) :
    ∃ (F : H → UnitAddCircle) (s : UnitAddCircle → H), Continuous F ∧ Continuous s ∧
      ∀ y, F (s y) = y := by
  have co : Continuous h.orbitMap := continuous_snd.vadd (h.cont.comp continuous_fst)
  have so : Function.Surjective h.orbitMap := by
    intro y
    obtain ⟨x,t,rfl⟩ := h.meets y
    exact ⟨(x,t),rfl⟩
  have quo := Topology.IsQuotientMap.of_surjective_continuous so co
  choose p hp using so
  let F (y : H) := character P (p y).2
  have onOrbit (z : Cylinder) : F (h.orbitMap z) = character P z.2 := by
    let u := p (h.orbitMap z)
    have e : u.2 +ᵥ h.path u.1 = z.2 +ᵥ h.path z.1 := hp _
    have r : (u.2-z.2) +ᵥ h.path u.1 = h.path z.1 := by
      rw [sub_eq_neg_add,add_vadd,neg_vadd_eq_iff]
      exact e
    have a := h.separates _ _ _ r
    rw [← a] at r
    have k := h.annihilator hd _ _ r
    rw [map_sub,sub_eq_zero] at k
    exact k
  have cf : Continuous F := quo.continuous_iff.mpr
    (((character_cont P).comp continuous_snd).congr (fun z => (onOrbit z).symm))
  obtain ⟨a,b,e⟩ := h.prim₁
  let Q' : Rod := (-b,a)
  have d : det P Q' = 1 := by unfold det Q'; dsimp; linear_combination e
  let o : Segment := ⟨0,by constructor <;> norm_num⟩
  let s := fun y => h.orbitMap (o,circle Q' y)
  have cs : Continuous s := co.comp (continuous_const.prodMk (by unfold circle; fun_prop))
  refine ⟨F,s,cf,cs,fun y => ?_⟩
  unfold s
  rw [onOrbit]
  change character P (circle Q' y) = _
  rw [character_circle,d,one_smul]

variable {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

include h in
theorem independent (cov : IsCoveringMap π) (surj : Function.Surjective π) : det P Q ≠ 0 := by
  intro hd
  obtain ⟨_,_,cf,cs,e⟩ := h.retract hd
  exact no_circle cov surj cf cs e

def slice (cov : IsCoveringMap π) (surj : Function.Surjective π) : Slice P Q H :=
  ⟨h,h.independent cov surj⟩

#print axioms retract
#print axioms independent
end Diagram
#print axioms no_circle
end PC3461.Orbit
end
