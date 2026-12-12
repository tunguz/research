import WalkData

/- Two increasing orthogonal sections with the same point and distance agree near every interior orbit. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}

theorem after {K : Segment → Prop} (l : x<y) (h : ∀ᶠ z in 𝓝 x, K z) :
    ∃ z ∈ Ioo x y, K z := by
  have c : x ∈ closure (Ioo x y) := by rw [closure_Ioo l.ne]; exact left_mem_Icc.mpr l.le
  obtain ⟨z,hk,hz⟩ := mem_closure_iff_nhds.mp c _ h
  exact ⟨z,hz,hk⟩

omit [TopologicalSpace H] [AddAction Torus H] in
theorem from_increment (a₁ : Increasing f x) (a₂ : Increasing g x)
    (v : x < right) {p q : ℝ} (hp : p^2=1) (hq : q^2=1)
    (at0 : f x=g x)
    (j : ∀ᶠ y in 𝓝 x, ((f y).1-(f x).1)*p=((g y).1-(g x).1)*q) :
    ∀ᶠ y in 𝓝 x, (f y).1=(g y).1 := by
  obtain ⟨y,hy,e,u,w⟩ := after v (j.and (a₁.and a₂))
  have e₁ := u.1 hy.1
  have e₂ := w.1 hy.1
  have same : p=q := by
    rcases sq_eq_one_iff.mp hp with rfl|rfl <;> rcases sq_eq_one_iff.mp hq with rfl|rfl
    all_goals linarith
  filter_upwards [j] with z hz
  rw [same,at0] at hz
  have e := mul_right_cancel₀ (show q ≠ 0 by intro b; simp [b] at hq) hz
  linarith

variable [ContinuousVAdd Torus H] [T2Space H]

theorem identical (l : Local a d f x) (r : Local a d g x)
    (i : x.val ∈ Global.J) (eq : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨p,n,z,b,t,b₁,h,⟨U,hU,inj⟩,e⟩ := l.interior i
  obtain ⟨q,m,s,c,u,c₁,j,_,k⟩ := r.interior i
  have hp : (f x).2=t +ᵥ a.coord p (z • n) := by simpa using e.self_of_nhds
  have hq : (g x).2=u +ᵥ a.coord q (s • m) := by simpa using k.self_of_nhds
  have R : Rel a p q (z • n) (s • m) (-u+t) :=
    ⟨h.self_of_nhds.inside,j.self_of_nhds.inside,by
      rw [add_vadd,← hp,eq,hq,neg_vadd_vadd]⟩
  obtain ⟨w,hw,coll⟩ := agreement h j R
  let P (y : Segment) := z+((f y).1-(f x).1)*b
  let Q (y : Segment) := s+((g y).1-(g x).1)*c
  let W (y : Segment) := z+(Q y-s)*w
  have sP : Tendsto P (𝓝 x) (𝓝 z) := by
    have t : ContinuousAt P x := by unfold P; have := l.cont; fun_prop
    simpa [P] using t.tendsto
  have sQ : Tendsto Q (𝓝 x) (𝓝 s) := by
    have t : ContinuousAt Q x := by unfold Q; have := r.cont; fun_prop
    simpa [Q] using t.tendsto
  have sW : Tendsto W (𝓝 x) (𝓝 z) := by
    have t : ContinuousAt W x := by unfold W Q; have := r.cont; fun_prop
    simpa [W,Q] using t.tendsto
  have both : ∀ᶠ y in 𝓝 x, ((f y).1-(f x).1)*b=((g y).1-(g x).1)*(c*w) ∧
      (f y).2=(g y).2 := by
    filter_upwards [e,k,sP hU,sW hU,sQ.eventually coll,l.section_at,r.section_at]
      with y ey ky py wy hy fy gy
    have j₁ : (g y).2 = t +ᵥ a.coord p (W y • n) := by
      rw [ky,← hy.eq,add_vadd, vadd_neg_vadd]
    have j₂ : radial a d p n (P y) = y :=
      ((d.quotient.fibers _ (f y).2).mpr ⟨t,ey.symm⟩).trans fy
    have j₃ : radial a d p n (W y) = y :=
      ((d.quotient.fibers _ (g y).2).mpr ⟨t,j₁.symm⟩).trans gy
    have same := inj py wy (j₂.trans j₃.symm)
    refine ⟨?_,?_⟩
    · simpa [P,W,Q,mul_assoc] using same
    change (f y).2 = t +ᵥ a.coord p (P y • n) at ey
    rw [ey,j₁,same]
  have he := from_increment l.order r.order i.2 b₁
    (show (c*w)^2=1 by rw [mul_pow,c₁,hw,one_mul]) eq (both.mono fun _ => And.left)
  filter_upwards [he,both] with y hy h using Prod.ext hy h.2

#print axioms after
#print axioms from_increment
#print axioms identical
end PC3461.Walk
end
