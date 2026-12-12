import GlobalTurns

/- The only global input for an orbit is a family of local lifts. No
lift to the whole angular plane, gluing of lifts, or a priori action on
the periods is assumed. The projections need describe the regular part
only, with no constraints on the equivalence relation at the axes. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {Y : Type*} {π : E → Y} {Γ : AddSubgroup Plane} {x y : E}

/-- The period equivalence relation in regular orbit coordinates. -/
def Projects (Γ : AddSubgroup Plane) (π : E → Y) : Prop :=
  ∀ x y, X x ∈ J → X y ∈ J → (π x = π y ↔ ∃ w ∈ Γ, y = shift x w)

theorem shift_X (x : E) (w : Plane) : X (shift x w) = X x := shift_x x w

theorem Projects.period (q : Projects Γ π) (hx : X x ∈ J) (w : Plane) :
    π x = π (shift x w) ↔ w ∈ Γ := by
  rw [q _ _ hx (by rwa [shift_X])]
  constructor
  · rintro ⟨v,hv,e⟩
    rwa [shift_inj _ e]
  exact fun hw => ⟨w,hw,rfl⟩

theorem Projects.translate (q : Projects Γ π) (hx : X x ∈ J) (hy : X y ∈ J) (w : Plane) :
    π (shift x w) = π (shift y w) ↔ π x = π y := by
  rw [q _ _ (by rwa [shift_X]) (by rwa [shift_X]), q _ _ hx hy]
  constructor
  · rintro ⟨v,hv,e⟩
    refine ⟨v,hv,?_⟩
    rw [shift_add,add_comm,← shift_add] at e
    exact add_right_cancel e
  rintro ⟨v,hv,rfl⟩
  exact ⟨v,hv,by rw [shift_add,shift_add,add_comm]⟩

variable {a b : Space} {s t : Set E} {f g : E → E} {j u l v' : ℝ} {Φ : E → Y}

/-- Local lifts around the complete angular fiber through one point. -/
def LocalLifts (a b : Space) (π Φ : E → Y) (x : E) : Prop :=
  ∀ w, ∃ s f, shift x w ∈ s ∧ PatchIso a b s f ∧ ∀ z ∈ s, π (f z) = Φ z

private theorem coordinate (q : Projects Γ π)
    (h : Angular a b s f j u) (k : Angular a b t g l v')
    (p : E →L[ℝ] ℝ) (hp : ∀ z w, p (shift z w) = p z)
    (hf : ∀ z ∈ s, π (f z) = Φ z) (hg : ∀ z ∈ t, π (g z) = Φ z)
    (hs : x ∈ s) (ht : x ∈ t) (w : E) :
    p (D f x w) = p (D g x w) := by
  have eq : (fun r => p (f (ray x w r))) =ᶠ[𝓝 0] fun r => p (g (ray x w r)) := by
    filter_upwards [ray_mem h.iso.dom hs w,ray_mem k.iso.dom ht w] with r hr hs'
    obtain ⟨v,_,hv⟩ := (q _ _ (h.iso.right _ hr) (k.iso.right _ hs')).mp
      ((hf _ hr).trans (hg _ hs').symm)
    rw [hv,hp]
  exact (proj p (along (h.iso.df hs) w)).unique
    ((proj p (along (k.iso.df ht) w)).congr_of_eventuallyEq eq)

theorem Angular.overlap (q : Projects Γ π)
    (h : Angular a b s f j u) (k : Angular a b t g l v')
    (hf : ∀ z ∈ s, π (f z) = Φ z) (hg : ∀ z ∈ t, π (g z) = Φ z)
    (hs : x ∈ s) (ht : x ∈ t) : (j,u) = (l,v') := by
  have dv := coordinate q h k v shift_v hf hg hs ht
  have dr := coordinate q h k r shift_r hf hg hs ht
  have dx := coordinate q h k ξ shift_x hf hg hs ht
  exact Prod.ext (by rw [← h.jacobian x hs,← k.jacobian x ht,jac,jac,dv,dv,dr,dr])
    (by rw [← h.interval x hs,← k.interval x ht,slope,slope,dx])

theorem LocalLifts.uniform (q : Projects Γ π) (ha : Twisted a) (hb : Twisted b)
    (vary : Varying a) (lifts : LocalLifts a b π Φ x) :
    ∃ j u, ∀ w, ∃ s f, shift x w ∈ s ∧ Angular a b s f j u ∧ ∀ z ∈ s, π (f z) = Φ z := by
  choose s f mem iso rep using lifts
  choose j u act using fun w => (iso w).angular ha hb vary
  let d : Plane → ℝ × ℝ := fun w => (j w,u w)
  have con : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    filter_upwards [(shift_deriv x w).continuousAt.eventually
      ((iso w).dom.eventually_mem (mem w))] with z hz
    exact (act z).overlap q (act w) (rep z) (rep w) (mem z) hz
  refine ⟨j 0,u 0,fun w => ⟨s w,f w,mem w,?_,rep w⟩⟩
  have eq : (j w,u w) = (j 0,u 0) := con.apply_eq_of_preconnectedSpace w 0
  rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2]
  exact act w

/-- The signed linear map acts on the entire angular orbit, even if
no single smooth lift has been chosen on the whole of that orbit. -/
theorem LocalLifts.action (q : Projects Γ π) (ha : Twisted a) (hb : Twisted b)
    (vary : Varying a) (lifts : LocalLifts a b π Φ x) :
    ∃ s f j u, x ∈ s ∧ ∃ h : Angular a b s f j u,
      ∀ w, Φ (shift x w) = π (shift (f x) (signed a b j u h.agree.1 w)) := by
  obtain ⟨j,u,all⟩ := lifts.uniform q ha hb vary
  choose s f mem act rep using all
  have hx : x ∈ s 0 := by simpa using mem 0
  let L := signed a b j u (act 0).agree.1
  let Good : Plane → Prop := fun w => Φ (shift x w) = π (shift (f 0 x) (L w))
  have con : IsLocallyConstant Good := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    filter_upwards [(shift_deriv x w).continuousAt.eventually
      ((act w).iso.dom.eventually_mem (mem w)), (act w).shiftEq (mem w)] with z hz eq
    apply propext
    change Φ (shift x z) = π (shift (f 0 x) (L z)) ↔
      Φ (shift x w) = π (shift (f 0 x) (L w))
    have move : shift (f 0 x) (L z) = shift (shift (f 0 x) (L w)) (L (z-w)) := by
      rw [shift_add,map_sub,add_sub_cancel]
    rw [← rep w _ hz,← rep w _ (mem w),eq,move]
    exact q.translate ((act w).iso.right _ (mem w))
      (by rw [shift_X]; exact (act 0).iso.right _ hx) _
  refine ⟨s 0,f 0,j,u,hx,act 0,?_⟩
  intro w
  change Good w
  rw [con.apply_eq_of_preconnectedSpace w 0]
  simp only [Good,shift_zero,map_zero]
  exact (rep 0 _ hx).symm

#print axioms Projects.period
#print axioms Angular.overlap
#print axioms LocalLifts.uniform
#print axioms LocalLifts.action
end PC3461.Global
end
