import ActionRank

/- Uniform control of returns near a rank-two orbit, allowing a
nontrivial normal reflection. The only new identifications on the
slice pair equal and opposite signed distances. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H X : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  [ContinuousVAdd Torus H] [T2Space H] [TopologicalSpace X] {q : H → X}
  {a : Normal p} {n : T}

theorem near_stabilizer {U : Set Plane} (u : IsOpen U) (z : 0 ∈ U) (F : ℝ → H)
    (c : ContinuousAt F 0) :
    ∃ V ∈ 𝓝 (0:ℝ), ∀ t : Torus, ∀ x ∈ V, ∀ y ∈ V, t +ᵥ F x=F y →
      ∃ s : Torus, s +ᵥ F 0=F 0 ∧ ∃ w ∈ U, t=LensLattice.reduce w+s := by
  let A := {t : Torus | ∃ s : Torus, s +ᵥ F 0=F 0 ∧ ∃ w ∈ U, t=LensLattice.reduce w+s}
  have o : IsOpen A := by
    have om : IsOpenMap LensLattice.reduce := (AddCircle.isCoveringMap_coe 1).isOpenMap.prodMap
      (AddCircle.isCoveringMap_coe 1).isOpenMap
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨s,hs,w,hw,rfl⟩
    have m := (om U u).preimage (show Continuous (fun t : Torus => t-s) by fun_prop)
    apply mem_of_superset (m.mem_nhds _)
    · rintro t ⟨v,hv,e⟩
      exact ⟨s,hs,v,hv,by rw [e,sub_add_cancel]⟩
    exact ⟨w,hw,(add_sub_cancel_right _ _).symm⟩
  let S : Set (Torus × ℝ × ℝ) := {x | x.1 +ᵥ F x.2.1 ≠ F x.2.2}
  have inc : Aᶜ ×ˢ {((0:ℝ),(0:ℝ))} ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x=((0:ℝ),(0:ℝ)) at hx
    subst x
    have i : ContinuousAt (fun z : Torus × ℝ × ℝ => z.1 +ᵥ F z.2.1) (t,(0,0)) :=
      continuousAt_fst.vadd (c.comp (x:=(t,(0,0))) (f:=fun z : Torus × ℝ × ℝ => z.2.1)
        (by fun_prop))
    have j : ContinuousAt (fun z : Torus × ℝ × ℝ => F z.2.2) (t,(0,0)) :=
      c.comp (x:=(t,(0,0))) (f:=fun z : Torus × ℝ × ℝ => z.2.2) (by fun_prop)
    rw [mem_interior_iff_mem_nhds]
    apply (i.ne_iff_eventually_ne j).mp
    exact fun h => ht ⟨t,h,0,z,by simp⟩
  obtain ⟨B,V,_,ov,hb,hv,sub⟩ := generalized_tube_lemma o.isClosed_compl.isCompact
    isCompact_singleton isOpen_interior inc
  obtain ⟨W,hw,Z,hz,lim⟩ := mem_nhds_prod_iff.mp (ov.mem_nhds (hv (mem_singleton _)))
  refine ⟨W ∩ Z,inter_mem hw hz,?_⟩
  intro t x hx y hy eq
  by_contra no
  have m : (t,(x,y)) ∈ B ×ˢ V := ⟨hb no,lim ⟨hx.1,hy.2⟩⟩
  exact (show (t,(x,y)) ∈ S from interior_subset (sub m)) eq

variable [PreconnectedSpace H]

theorem RankTwo.fold (d : RankTwo a n) (g : Geometry H) (h : Quotient q) :
    ∃ r : ℝ, 0 < r ∧ MapsTo (line n) (ball 0 r) a.chart.source ∧
      (∀ t : Torus, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, t +ᵥ a.chart (line n x)=a.chart (line n y) →
        (t=0 ∧ x=y) ∨ -x=y) ∧
      ∀ V : Set ℝ, IsOpen V → V ⊆ ball 0 r → IsOpen ((q ∘ a.chart ∘ line n) '' V) := by
  obtain ⟨U,V,u,u₀,v,v₀,m,i,o⟩ := d.transverse.box
  have c : ContinuousAt (a.chart ∘ line n) 0 :=
    (a.chart.continuousAt (m v₀)).comp (line n).continuous.continuousAt
  obtain ⟨W,w₀,ret⟩ := near_stabilizer u u₀ _ c
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (v.mem_nhds v₀) w₀)
  refine ⟨r,hr,fun _ hx => m (sub hx).1,?_,?_⟩
  · intro t x hx y hy eq
    have check (w : Plane) (hw : w ∈ U) (z : ℝ) (hz : z ∈ ball 0 r)
        (e : LensLattice.reduce w +ᵥ a.chart (line n z)=a.chart (line n y)) : w=0 ∧ z=y := by
      have j : patch a (ContinuousLinearMap.id ℝ Plane) (line n) (w,z)=
          patch a (ContinuousLinearMap.id ℝ Plane) (line n) (0,y) := by simpa [patch] using e
      have k := i ⟨hw,(sub hz).1⟩ ⟨u₀,(sub hy).1⟩ j
      exact ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩
    obtain ⟨s,hs,w,hw,rfl⟩ := ret t x (sub hx).2 y (sub hy).2 eq
    simp only [Function.comp_apply,map_zero,a.center] at hs
    by_cases ns : s=0
    · rw [ns,add_zero] at eq
      obtain ⟨e,k⟩ := check w hw x hx eq
      exact Or.inl ⟨by rw [e,ns]; simp,k⟩
    rw [add_vadd,d.reflect g hs ns (m (sub hx).1)] at eq
    exact Or.inr (check w hw (-x) (by simpa [mem_ball] using hx) eq).2
  intro Z oz sz
  have b := o (U ×ˢ Z) (u.prod oz) (prod_mono Subset.rfl (fun x hx => (sub (sz hx)).1))
  have e : (q ∘ a.chart ∘ line n) '' Z =
      q '' (patch a (ContinuousLinearMap.id ℝ Plane) (line n) '' (U ×ˢ Z)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨(0,x),⟨u₀,hx⟩,rfl⟩,by simp [patch]⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x.2,hx.2,(h.fibers _ _).mpr ⟨LensLattice.reduce x.1,rfl⟩⟩
  rw [e]
  exact Line.orbit_open h _ b

#print axioms near_stabilizer
#print axioms RankTwo.fold
end PC3461.Action
end
