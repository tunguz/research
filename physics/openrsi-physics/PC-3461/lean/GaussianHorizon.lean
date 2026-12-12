import GaussianTime

/- Zero surface gravity in every chart follows from the order-two
zero of the squared norm and the constant-coordinate Killing field. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Gaussian
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
open Global Atlas Ricci
variable {a : Space} {s : ℝ} {x : E} (d : Filling a s)

theorem square (fa : Full a) (ha : Twisted a) (hs : s^2=1) (hx : x ∈ dom) (u : E) :
    (asChart d.field).g x u u = d.field x u := by
  have h := d.signature fa ha hs hx
  rw [polarized h]
  obtain ⟨A,B,C,D,F,_,_,_,_,_,eq⟩ := h
  simp only [eq,map_add]
  ring

theorem normal (fa : Full a) (ha : Twisted a) (hs : s^2=1) (hx : x ∈ dom)
    (hr : r x = 0) (u : E) :
    (asChart d.field).g x T u = Pair.warp d.field (Cone.tail x)*r u := by
  rw [polarized (d.signature fa ha hs hx)]
  have px : x = (v x,0,Cone.tail x) := by rw [← hr]; rfl
  have e₁ : T+u = (1+v u,r u,Cone.tail u) := by ext <;> simp [T,v,r,Cone.tail]
  have ez : d.field x T = 0 := by
    have hn := norm d (v x) (r x) (Cone.tail x)
    rw [hr] at hn
    exact px.symm ▸ (by simpa using hn : d.field (v x,0,Cone.tail x) T = 0)
  rw [ez,e₁]
  conv_lhs =>
    arg 1
    rw [px,coefficients]
    rhs
    change d.field (v x,0,Cone.tail x) (v u,r u,Cone.tail u)
    rw [coefficients]
  ring

theorem killing_deriv (fa : Full a) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ dom) (u w : E) : dg (asChart d.field) x T u w = 0 := by
  have eq : (fun t => (asChart d.field).g (ray x T t) u w) =ᶠ[𝓝 (0:ℝ)]
      fun _ => (asChart d.field).g x u w := by
    filter_upwards [ray_mem opened hx T] with t ht
    rw [polarized (d.signature fa ha hs ht),polarized (d.signature fa ha hs hx)]
    simp only [show ray x T t = time t x from rfl,invariant]
  rw [dg,eq.deriv_eq,deriv_const']

theorem double_zero (fa : Full a) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ dom) (hr : r x = 0) (u : E) : dg (asChart d.field) x u T T = 0 := by
  let p : ℝ → E × E := fun t => ((0,1,Cone.tail (ray x u t)),T)
  have e : (fun t => (asChart d.field).g (ray x u t) T T) =ᶠ[𝓝 (0:ℝ)]
      fun t => (r (ray x u t))^2*d.field (p t).1 (p t).2 := by
    filter_upwards [ray_mem opened hx u] with t ht
    rw [square d fa ha hs ht]
    exact norm d (v (ray x u t)) (r (ray x u t)) (Cone.tail (ray x u t))
  have hh : (p 0).1 ∈ dom := by simpa only [p,ray_zero] using! hx
  have dp : DifferentiableAt ℝ p 0 := (differentiableAt_const _ |>.prodMk
    ((differentiableAt_const _).prodMk (Cone.tail.differentiableAt.comp 0
      (ray_d x u).differentiableAt))).prodMk (differentiableAt_const _)
  have dh := ((d.smooth ha hs hh (p 0).2).differentiableAt (by simp)).comp 0 dp
  rw [dg,e.deriv_eq]
  refine (((proj r (ray_d x u)).pow 2).fun_mul dh.hasDerivAt).deriv.trans ?_
  simp [hr]

theorem degenerate (fa : Full a) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ dom) (hr : r x = 0) {t : ℝ} (ht : 0 < t) :
    let b := scaled t (asChart d.field)
    0 < t*Pair.warp d.field (Cone.tail x) ∧
      (∀ u, b.g x T u = t*Pair.warp d.field (Cone.tail x)*r u) ∧
      b.g x T T = 0 ∧ conn b x T T = 0 := by
  have n := polar_invertible (g:=d.field) (d.signature fa ha hs hx)
  have sa := disk_smooth d fa ha hs hx
  have nz (u : E) : (scaled t (asChart d.field)).g x T u =
      t*Pair.warp d.field (Cone.tail x)*r u := by rw [val,normal d fa ha hs hx hr,mul_assoc]
  refine ⟨mul_pos ht (Pair.warp_pos d hs (x:=Cone.tail x) hx),nz,by rw [nz,show r T=0 from rfl,mul_zero],?_⟩
  rw [scale_connection n sa ht.ne']
  apply n.ext
  intro z
  have e := (formula sa n).koszul T T z
  rw [killing_deriv d fa ha hs hx,double_zero d fa ha hs hx hr] at e
  rw [map_zero,LinearMap.zero_apply]
  linarith

#print axioms normal
#print axioms killing_deriv
#print axioms double_zero
#print axioms degenerate
end PC3461.Gaussian
end
