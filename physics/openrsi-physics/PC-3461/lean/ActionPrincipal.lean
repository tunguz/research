import ActionTube
import LineHausdorff

/- A principal orbit has a two-sided normal interval. The coordinate
curve is induced by a unit vector orthogonal to both orbit directions. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Action
open LensTorus Orbit
variable {H X B G : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  [TopologicalSpace X] {q : H → X}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [AddCommGroup G] [TopologicalSpace G]
  {a : Normal p} {N : B →L[ℝ] T} {u : G →+ Torus} {r : ℝ}

theorem Tube.quotient_open [ContinuousVAdd Torus H] (k : Tube a u N r) (h : Quotient q)
    {V : Set B} (o : IsOpen V) (sub : V ⊆ ball 0 r) :
    IsOpen ((q ∘ a.chart ∘ N) '' V) := by
  have b := k.opened _ (isOpen_univ.prod o) (prod_mono Subset.rfl sub)
  have e : (q ∘ a.chart ∘ N) '' V = q '' (tube a u N '' (univ ×ˢ V)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨(0,z),⟨trivial,hz⟩,rfl⟩,by simp [tube]⟩
    rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w.2,hw.2,(h.fibers _ _).mpr ⟨u w.1,rfl⟩⟩
  rw [e]
  exact Line.orbit_open h _ b

theorem unit_transverse (a : Normal p) (i : Function.Injective (velocity a.chart)) :
    ∃ n : T, dot n n=1 ∧ (∀ v, dot n (velocity a.chart v)=0) ∧
      Transverse a (ContinuousLinearMap.id ℝ Plane) (ContinuousLinearMap.toSpanSingleton ℝ n) := by
  let V := velocity a.chart
  let x : Plane := (1,0)
  let y : Plane := (0,1)
  have hv : V x ≠ 0 := fun e => (show x ≠ 0 by simp [x]) (i (e.trans (map_zero V).symm))
  have hc : cross (V x) (V y) ≠ 0 := by
    intro z
    have e := cross_cross (V x) (V y)
    rw [z,show cross (V x) 0=0 by simp [cross]; rfl] at e
    have d : V (dot (V x) (V y) • x-dot (V x) (V x) • y)=V 0 := by
      rw [map_sub,map_smul,map_smul,map_zero,e.symm]
    have h := congrArg Prod.snd (i d)
    simp [x,y] at h
    exact (dot_pos hv).ne' h
  let n := unit (cross (V x) (V y))
  have m : dot n n=1 := unit_norm hc
  have s (v : Plane) : dot n (V v)=0 := by
    have e : v=v.1 • x+v.2 • y := by ext <;> simp [x,y]
    rw [show V v=v.1 • V x+v.2 • V y from (congrArg V e).trans (by
      rw [map_add,map_smul,map_smul]),dot_add,dot_smul,dot_smul]
    simp [n,unit,dot_smul',dot_comm (cross _ _),cross_left,cross_right]
  refine ⟨n,m,s,⟨?_,?_⟩⟩
  · simp [T,Plane,Module.finrank_prod,Complex.finrank_real_complex]
  intro v z hz
  change V v+z • n=0 at hz
  have h := congrArg (dot n) hz
  rw [dot_add,dot_smul,s,m,mul_one,zero_add,show dot n 0=0 by simp [dot]] at h
  rw [h,zero_smul,add_zero] at hz
  exact ⟨i (hz.trans (map_zero V).symm),h⟩

omit [TopologicalSpace H] in
theorem principal_angles (f : ∀ t : Torus, t +ᵥ p=p → t=0) :
    Angular p (ContinuousLinearMap.id ℝ Plane) LensLattice.reduce (AddMonoidHom.id Torus) where
  zero := map_zero _
  covers := fun _ => rfl
  open_map := (AddCircle.isCoveringMap_coe 1).isOpenMap.prodMap
    (AddCircle.isCoveringMap_coe 1).isOpenMap
  parameter := reduce_cont
  group := continuous_id
  free := f

variable [T2Space H] [ContinuousVAdd Torus H]

theorem principal_tube (a : Normal p) (i : Function.Injective (velocity a.chart))
    (f : ∀ t : Torus, t +ᵥ p=p → t=0) :
    ∃ (n : T) (r : ℝ), dot n n=1 ∧ (∀ v, dot n (velocity a.chart v)=0) ∧
      Tube a (AddMonoidHom.id Torus) (ContinuousLinearMap.toSpanSingleton ℝ n) r := by
  obtain ⟨n,m,s,t⟩ := unit_transverse a i
  obtain ⟨r,k⟩ := t.tube_chart (principal_angles f)
  exact ⟨n,r,m,s,k⟩

theorem principal (h : Quotient q) (a : Normal p) (i : Function.Injective (velocity a.chart))
    (f : ∀ t : Torus, t +ᵥ p=p → t=0) : Local q p := by
  obtain ⟨n,r,_,_,j⟩ := principal_tube a i f
  let N := ContinuousLinearMap.toSpanSingleton ℝ n
  have eq : Ioo (-r) r = ball (0:ℝ) r := by simp [Real.ball_eq_Ioo]
  refine ⟨r,j.pos,a.chart ∘ N,by simp [a.center],Or.inl ?_⟩
  rw [eq]
  refine ⟨⟨a.chart.continuousOn.comp N.continuous.continuousOn j.source,?_,?_⟩,?_⟩
  · intro x hx y hy e
    obtain ⟨t,ht⟩ := (h.fibers _ _).mp e
    exact (j.unique t x y hx hy ht).2
  · intro W o
    exact j.quotient_open h (isOpen_ball.inter o) inter_subset_left
  intro x hx t ht
  exact (j.unique t x x hx hx ht).1

#print axioms Tube.quotient_open
#print axioms unit_transverse
#print axioms principal_tube
#print axioms principal
end PC3461.Action
end
