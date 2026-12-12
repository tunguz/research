import ActionBox

/- Compactness separates all nonlocal angular returns uniformly.
The resulting tubes are product charts around entire orbits. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H Y B G : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [AddCommGroup G] [TopologicalSpace G]

structure Angular (p : H) (L : Y →L[ℝ] Plane) (e : Y → G) (u : G →+ Torus) : Prop where
  zero : e 0=0
  covers : ∀ y, u (e y) = LensLattice.reduce (L y)
  open_map : IsOpenMap e
  parameter : Continuous e
  group : Continuous u
  free : ∀ t, u t +ᵥ p=p → t=0

def tube (a : Normal p) (u : G →+ Torus) (N : B →L[ℝ] T) (w : G × B) : H :=
  u w.1 +ᵥ a.chart (N w.2)

structure Tube (a : Normal p) (u : G →+ Torus) (N : B →L[ℝ] T) (r : ℝ) : Prop where
  pos : 0 < r
  source : MapsTo N (ball 0 r) a.chart.source
  unique : ∀ t x y, x ∈ ball 0 r → y ∈ ball 0 r →
    u t +ᵥ a.chart (N x) = a.chart (N y) → t=0 ∧ x=y
  cont : ContinuousOn (tube a u N) (univ ×ˢ ball 0 r)
  opened : ∀ W : Set (G × B), IsOpen W → W ⊆ univ ×ˢ ball 0 r → IsOpen (tube a u N '' W)

variable {a : Normal p} {L : Y →L[ℝ] Plane} {N : B →L[ℝ] T} {e : Y → G} {u : G →+ Torus}
  {r : ℝ}

theorem Tube.inj (j : Tube a u N r) : InjOn (tube a u N) (univ ×ˢ ball 0 r) := by
  intro x hx y hy eq
  have i : u (-y.1+x.1) +ᵥ a.chart (N x.2) = a.chart (N y.2) := by
    rw [map_add,map_neg,add_vadd,show u x.1 +ᵥ a.chart (N x.2) = _ from eq]
    simp [tube]
  obtain ⟨f,g⟩ := j.unique _ _ _ hx.2 hy.2 i
  exact Prod.ext (neg_add_eq_zero.mp f).symm g

variable [ContinuousVAdd Torus H] [T2Space H] [CompactSpace G]

theorem Angular.far (f : Angular p L e u) (a : Normal p) (N : B →L[ℝ] T)
    {U : Set Y} (hU : IsOpen U) (h₀ : 0 ∈ U) :
    ∃ V ∈ 𝓝 (0:B), ∀ t x y, x ∈ V → y ∈ V →
      u t +ᵥ a.chart (N x) = a.chart (N y) → t ∈ e '' U := by
  let S : Set (G × B × B) := {z | u z.1 +ᵥ a.chart (N z.2.1) ≠ a.chart (N z.2.2)}
  have incl : (e '' U)ᶜ ×ˢ {((0:B),(0:B))} ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x=((0:B),(0:B)) at hx
    subst x
    have c : ContinuousAt (a.chart ∘ N) 0 :=
      (a.chart.continuousAt (by rw [map_zero]; exact a.at_zero)).comp N.continuous.continuousAt
    have i : ContinuousAt (fun z : G × B × B => u z.1 +ᵥ a.chart (N z.2.1)) (t,(0,0)) :=
      (f.group.comp continuous_fst).continuousAt.vadd
        (c.comp (x:=(t,(0,0))) (f:=fun z : G × B × B => z.2.1) (by fun_prop))
    have j : ContinuousAt (fun z : G × B × B => a.chart (N z.2.2)) (t,(0,0)) :=
      c.comp (x:=(t,(0,0))) (f:=fun z : G × B × B => z.2.2) (by fun_prop)
    rw [mem_interior_iff_mem_nhds]
    apply (i.ne_iff_eventually_ne j).mp
    simp only [map_zero,a.center]
    exact fun h => ht ⟨0,h₀,f.zero.trans (f.free _ h).symm⟩
  have cp := (f.open_map U hU).isClosed_compl.isCompact
  obtain ⟨A,V,_,o,ha,hv,sub⟩ := generalized_tube_lemma cp isCompact_singleton isOpen_interior incl
  obtain ⟨W,hw,Z,hz,lim⟩ := mem_nhds_prod_iff.mp (o.mem_nhds (hv (mem_singleton _)))
  refine ⟨W ∩ Z,inter_mem hw hz,?_⟩
  intro t x y hx hy eq
  by_contra no
  have q : (t,(x,y)) ∈ A ×ˢ V := ⟨ha no,lim ⟨hx.1,hy.2⟩⟩
  exact (show (t,(x,y)) ∈ S from interior_subset (sub q)) eq

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ B] [IsTopologicalAddGroup G]

theorem Transverse.tube_chart (d : Transverse a L N) (f : Angular p L e u) :
    ∃ r : ℝ, Tube a u N r := by
  obtain ⟨U,V,ou,zu,ov,zv,m,i,o⟩ := d.box
  obtain ⟨W,hw,back⟩ := f.far a N ou zu
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ov.mem_nhds zv) hw)
  have s : MapsTo N (ball 0 r) a.chart.source := fun _ hx => m (sub hx).1
  refine ⟨r,hr,s,?_,?_,?_⟩
  · intro t x y hx hy eq
    obtain ⟨v,hv,rfl⟩ := back t x y (sub hx).2 (sub hy).2 eq
    have h : patch a L N (v,x)=patch a L N (0,y) := by
      simpa [patch,f.covers] using eq
    have g := i ⟨hv,(sub hx).1⟩ ⟨zu,(sub hy).1⟩ h
    exact ⟨(congrArg e (congrArg Prod.fst g)).trans f.zero,congrArg Prod.snd g⟩
  · intro w hw
    apply ContinuousAt.continuousWithinAt
    exact (f.group.comp continuous_fst).continuousAt.vadd
      ((a.chart.continuousAt (s hw.2)).comp (f:=fun w : G × B => N w.2) (by fun_prop))
  intro S os ss
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨t,x⟩,ht,rfl⟩
  let v (w : Y × B) := (t+e w.1,w.2)
  have cv : Continuous v := (continuous_const.add (f.parameter.comp continuous_fst)).prodMk continuous_snd
  let A := (U ×ˢ V) ∩ v ⁻¹' S
  have a₀ : ((0:Y),x) ∈ A := ⟨⟨zu,(sub (ss ht).2).1⟩,by simpa [v,f.zero] using ht⟩
  have op := isOpenMap_vadd (u t) _ (o A ((ou.prod ov).inter (os.preimage cv)) inter_subset_left)
  apply mem_of_superset (op.mem_nhds _)
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    refine ⟨v w,hw.2,?_⟩
    simp only [tube,v,map_add,f.covers,add_vadd,patch]
  exact ⟨_,⟨_,a₀,rfl⟩,by simp [tube,patch]⟩

#print axioms Tube.inj
#print axioms Angular.far
#print axioms Transverse.tube_chart
end PC3461.Action
end
