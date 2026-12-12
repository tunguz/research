import BifurcationTest

/- Choose a common short section so that both the analytic metric
reader and the cleared mode test work for every nearby shoot. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {a : Triple} {b : Data} {i : Index} {r : ℝ}

theorem short {d : Reader} (p : positive b) (f : affine b) (l : b ∈ d.base) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      let z := d.F (y,b)
      pole (rev z) (rev z)≠0 ∧ multiplier (rev z) (rev z) (bend b y) (mode b y)≠0 := by
  have j : Ready b 0 := Or.inl ⟨rfl,p⟩
  have t : Tendsto (fun y => (y,b)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),b)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have c : Tendsto (fun y => d.F (y,b)) (𝓝[>] (0:ℝ)) (𝓝 (axis b)) := by
    rw [← d.initial b l.1]
    exact (d.analytic _ l.1).continuousAt.tendsto.comp t
  have e : Continuous rev := by unfold rev; fun_prop
  have m := (bend_half f j).smooth le_rfl
  have w := (mode_half f j).smooth le_rfl
  have bb := m.continuousWithinAt.tendsto.mono_left
    (nhdsWithin_mono _ (Ioi_subset_Ici_self (a:=(0:ℝ))))
  have ww := w.continuousWithinAt.tendsto.mono_left
    (nhdsWithin_mono _ (Ioi_subset_Ici_self (a:=(0:ℝ))))
  have k := ((e.tendsto _).comp c).prodMk_nhds (c.prodMk_nhds (bb.prodMk_nhds ww))
  exact k.eventually (clear_near p ((bend_axis p).trans_ne
    (div_ne_zero one_ne_zero (denom_pos p).ne')) _)

theorem choose_section (k : 0<a.2.2) (hk : a.2.2=b.2.2.2)
    (h : ∀ x ∈ Ioo 0 r, Can (input a) x ∧ Can b (r-x) ∧
      shot (input a) x=rev (shot b (r-x))) (hr : 0<r)
    (p : positive b) (f : affine b) (n : ℕ) (l : b ∈ (charts n).base) :
    ∃ i : Index, Clear i a ∧ (endData i a).2=b ∧ ∀ᶠ z in 𝓝 a, Exact i z ∧ Decodes i z := by
  have t := Local.approach hk h hr l
  have j := t.eventually (eventually_eventually_nhds.mpr (Local.guard_near p l))
  have v := Reader.recorded k hk h hr l
  have y : Tendsto (fun x => r-x) (𝓝[<] r) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Continuous (fun x => r-x) by fun_prop).tendsto r).mono_left
        (nhdsWithin_le_nhds (s:=Iio r))
    filter_upwards [self_mem_nhdsWithin] with x m
    exact sub_pos.mpr (mem_Iio.mp m)
  obtain ⟨s,hs,e⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    ((j.and v).and ((y.eventually (short p f l)).and (Ioo_mem_nhdsLT hr)))
  obtain ⟨x,u,w⟩ := exists_rat_btwn (show s<r from hs)
  obtain ⟨⟨m,q,_,g⟩,z,o⟩ := e (show (x:ℝ) ∈ Ico s r from ⟨u.le,w⟩)
  have c : ContinuousAt (Local.scene x) a := by
    have l' := (Reader.regularity q).1.continuousAt
    unfold Local.scene rev
    fun_prop
  have g' : endData (n,x) a=(r-x,b) := g
  refine ⟨(n,x),?_,congrArg Prod.snd g',?_⟩
  · have u' := (read (i:=(n,x)) (z:=a) q).2.2.2.1
    rw [g'] at u'
    have eq : left x a=rev (right (n,x) a) := (h _ o).2.2.trans (congrArg rev u')
    change pole (left x a) (rev (right (n,x) a))≠0 ∧
      multiplier (left x a) (rev (right (n,x) a)) (terminalB (n,x) a) (terminalW (n,x) a)≠0
    rw [eq]
    simp only [right,terminalB,terminalW,g']
    exact z
  filter_upwards [((charts n).domain_open x).eventually_mem q,c.eventually m] with z i t'
  exact ⟨Local.correct (n,x) i t',Local.recover (i:=(n,x)) i t'⟩

structure Chart (i : Index) (a : Triple) : Prop where
  analytic : AnalyticAt ℝ (determinant i) a
  near : ∀ᶠ z in 𝓝 a, Exact i z ∧ Decodes i z ∧
    (z ∈ roots ↔ gap (input z)=0 ∨ determinant i z=0)

theorem chart (h : affine (input a)) : ∃ i : Index, Chart i a := by
  let u : Root := ⟨a,h.1⟩
  have n : ¬Nodal.nonlinear u := fun j => j (sub_eq_zero.mp h.2)
  let B := Nodal.terminal u
  let L := Nodal.extent u
  have l := both (a:=input a) (Nodal.prof u).sys (Nodal.prof u).first (Nodal.prof u).second
    rfl (Nodal.prof u).slope
  have op : Opposite a.2.2 (a.1,a.2.1) (B.1,B.2.1) := by
    exact ⟨Nodal.twist u,_,_,_,_,(Nodal.prof u).sys,(Nodal.prof u).slope,
      Prod.ext (Nodal.prof u).first (Nodal.prof u).second,rfl⟩
  have j := (unique_end u).unique op (Match.exchange u)
  have j₁ := congrArg Prod.fst j
  have j₂ := congrArg Prod.snd j
  have e : triple B=(Match.swap u).val := Prod.ext j₁ (Prod.ext j₂ rfl)
  have m : ¬Nodal.nonlinear (Match.swap u) := by
    intro w
    have t := Nodal.nonlinear_reverse w
    rw [Match.twice] at t
    exact n t
  have w : affine B := by
    refine ⟨by rw [e]; exact (Match.swap u).property,?_⟩
    change (triple B).2.2-Nodal.kerr (triple B).1 (triple B).2.1=0
    rw [e]
    exact sub_eq_zero.mpr (not_not.mp m)
  obtain ⟨k,q⟩ := cover.choose_spec _ l.1
  obtain ⟨i,c,t,v⟩ := choose_section (a:=a) (b:=B) (r:=L) (Nodal.twist u) rfl l.2
    (Nodal.pos u) l.1 w k q
  have b : affine (endData i a).2 := t.symm ▸ w
  have j' := v.self_of_nhds.1.1
  obtain ⟨y,p⟩ := analytic_test j' h b
  refine ⟨i,y,?_⟩
  filter_upwards [v,p,clear_open j' b c] with z s r m'
  exact ⟨s.1,s.2,r s.1 m'⟩

#print axioms choose_section
#print axioms chart
end PC3461.Bifurcation
end
