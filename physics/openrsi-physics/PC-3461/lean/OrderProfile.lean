import OrderJoint

/- Actual functions on the physical interval and analytic variation
of its length and its two sets of axis data. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Profile (u : Root) where
  r : ℝ
  g : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  sys : System (-1) 1 u.val.2.2 0 r g p q
  first : g 0=u.val.1
  second : p 0=u.val.2.1
  slope : derivWithin q (Icc 0 r) 0=1

def prof (u : Root) : Profile u := Classical.choice (by
  obtain ⟨_,r,g,p,q,h,l,m,n⟩ := u.property
  exact ⟨⟨r,g,p,q,h,l,m,n⟩⟩)

def extent (u : Root) := (prof u).r
def segment (u : Root) := Icc 0 (extent u)
def warp (u : Root) := (prof u).g
def area (u : Root) := (prof u).q
def terminal (u : Root) : Data :=
  (warp u (extent u),(prof u).p (extent u),-derivWithin (area u) (segment u) (extent u),u.val.2.2)

variable (u : Root)

theorem pos : 0<extent u := (prof u).sys.ordered
theorem twist : 0<u.val.2.2 := u.property.1
theorem begin_pos : positive (input u.val) :=
  ⟨(Negative.range u.property).1,(Negative.range u.property).2.2.1,one_pos⟩
theorem end_pos : positive (terminal u) :=
  (both (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl (prof u).slope).1

def atStart (a : Data) (x : ℝ) := if x=0 then a.1 else (shot a x).1.1

theorem atStart_local {a : Data} (p : positive a) :
    ∃ F : Input → ℝ, AnalyticAt ℝ F (0,a) ∧
      ∀ᶠ q in 𝓝 ((0:ℝ),a), 0≤q.1 → F q=atStart q.2 q.1 := by
  obtain ⟨F,e,he,h⟩ := start p
  have j := (h a (mem_ball_self he)).2.2.1 0 ⟨neg_lt_zero.mpr he,he⟩
  refine ⟨fun q => (F q).1.1,analyticAt_fst.comp (analyticAt_fst.comp j),?_⟩
  filter_upwards [ball_mem_nhds ((0:ℝ),a) he] with q hq z
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq
  obtain ⟨i,_,_,l⟩ := h q.2 hq.2
  rcases z.eq_or_lt with e₀|p
  · have k : q=(0,q.2) := Prod.ext e₀.symm rfl
    exact (congrArg (fun t => (F t).1.1) k).trans (by simp [i,atStart,← e₀,axis])
  have m : q.1<e := by simpa [Real.dist_eq,abs_of_pos p] using hq.1
  simp only [atStart,ite_eq_right p.ne',(l q.1 ⟨p,m⟩).shot]

theorem from_left {x : ℝ} (hx : x ∈ Ico 0 (extent u)) :
    warp u x=atStart (input u.val) x := by
  rcases hx.1.eq_or_lt with rfl|l
  · rw [atStart,ite_eq_left rfl]; exact (prof u).first
  have b := original (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl
    (prof u).slope ⟨l,hx.2⟩
  rw [atStart,ite_eq_right l.ne',b.2]
  rfl

theorem from_right {x : ℝ} (hx : x ∈ Ioc 0 (extent u)) :
    warp u x=atStart (terminal u) (extent u-x) := by
  rcases hx.2.eq_or_lt with e|l
  · rw [e,sub_self,atStart,ite_eq_left rfl]; rfl
  have h := both (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl (prof u).slope
  rw [from_left u ⟨hx.1.le,l⟩,atStart,atStart,ite_eq_right hx.1.ne',
    ite_eq_right (sub_pos.mpr l).ne',(h.2 x ⟨hx.1,l⟩).2.2]
  rfl

def endOf (i : Index) (z : Triple) : Data :=
  ((oppositeData i z).1,(oppositeData i z).2,slope i z,z.2.2)

theorem ends :
    ∃ (l : Triple → ℝ) (b : Triple → Data), AnalyticAt ℝ l u.val ∧ AnalyticAt ℝ b u.val ∧
      ∀ᶠ v in 𝓝 u, l v.val=extent v ∧ b v.val=terminal v := by
  obtain ⟨i,h⟩ := Match.Local.refined (a:=u.val) u.property
  have m := h.self_of_nhds.1.1
  have j := (analytic i).2.2 _ m
  have a := (measurements i).2 _ m
  refine ⟨length i,endOf i,(measurements i).1 _ m,(analyticAt_fst.comp j).prod
    ((analyticAt_snd.comp j).prod (a.prod (analyticAt_snd.comp analyticAt_snd))),?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with v d
  obtain ⟨l,e,b⟩ := d.2 _ _ _ _ (prof v).sys (prof v).first (prof v).second (prof v).slope
  exact ⟨l,by rw [endOf,e,b]; rfl⟩

theorem continuous_extent : Continuous extent := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨l,_,b,_,h⟩ := ends u
  exact (b.continuousAt.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
    (h.mono fun _ e => e.1.symm)

#print axioms from_right
#print axioms ends
#print axioms continuous_extent
end PC3461.Nodal
end
