import KerrCartesian
import KerrResult

/- On punctured solid tori use the ordinary azimuth coordinates.
Every angular branch gives the same analytic expression. At ε=0
that expression equals the normalized throat on the whole disk. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry Atlas

def down (p : Horizon) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (v x,r x/p.c,ξ x,θ x/p.c,η x/p.frame.δ)
      map_add' := by intro x y; simp [add_div]
      map_smul' := by intro c x; simp [mul_div_assoc] }

def localMap (p : Horizon) (s χ ψ ε : ℝ) :=
  scale p ε ∘ down p ∘ reg p.frame.space s χ ψ

variable (p : Horizon)

theorem down_eq : (down p : E → E) = p.frame.undo := by
  funext x
  unfold Norm.Frame.undo
  rw [Horizon.centered]
  rfl

theorem down_left (x : E) : p.frame.tangent (down p x) = x := by
  change (v x,p.c*(r x/p.c),Norm.Frame.α (-1) 1*ξ x,
    p.c*(θ x/p.c),p.frame.δ*(η x/p.frame.δ)) = _
  rw [show Norm.Frame.α (-1) 1 = 1 by norm_num [Norm.Frame.α],one_mul,
    mul_div_cancel₀ _ p.pc.ne',mul_div_cancel₀ _ p.pc.ne',mul_div_cancel₀ _ p.frame.delta_ne]
  rfl

theorem down_metric {x : E} (hx : x ∈ band) (u : E) :
    p.frame.space.chart.g x u u =
    -p.Λ*Norm.metric p.data p.c (down p x) (down p u) (down p u) := by
  have hy : ξ (down p x) ∈ J := hx
  have h := p.frame.pullback hy (down p u) (down p u)
  rw [D,(p.frame.derivative _).fderiv,down_left,down_eq,p.frame.right_inverse] at h
  rw [down_eq]
  exact h

namespace Signs
variable {p} (d : Signs p) {x : E} {s χ : ℝ}

theorem physical (p : Horizon) (s : ℝ) (x u : E) :
    p.basis (angles (down p (Disk.speed p.frame.space s (v u) (r u) (plane x) (vel u)))) =
    azimuth p s (plane x) (vel u) := by
  apply congrArg p.basis
  ext i
  fin_cases i <;> rfl

theorem expression (hs : s^2=1) (hx : x ∈ dom) (hz : 0<Disk.t (plane x))
    (χ ψ ε : ℝ) (u : E) (ht : 0<T p (ε,x,u)) :
    let y := down p (reg p.frame.space s χ ψ x)
    let t := down p (Disk.speed p.frame.space s (v u) (r u) (plane x) (vel u))
    d.disk s (ε,x,u) =
      -p.Λ*p.regularized (ξ y) (r y) (v t) (r t) (ξ t) (p.basis (angles t)) ε := by
  intro y t
  have hi : X s (ε,x,u) ∈ J := Disk.maps' hs
    (show Disk.t (plane x) ∈ Disk.inside from ⟨hz,hx.1⟩)
  unfold disk F B
  dsimp only
  rw [d.moment hs hz,d.speed hs hz]
  change -p.Λ*regular p (X s (ε,x,u)) (U p (ε,x,u)) (v u) (r u/p.c) (Y s (ε,x,u))
    (first (X s (ε,x,u)) (azimuth p s (plane x) (vel u)))
    (second (X s (ε,x,u)) (Y s (ε,x,u)) (azimuth p s (plane x) (vel u))) ε = _
  rw [regular_eq p hi _ _ _ _ _ _ ht,← physical]
  rfl

theorem nonzero (hs : s^2=1) (hx : x ∈ dom) (hz : 0<Disk.t (plane x))
    (hc : Disk.moved χ (plane x) ∈ Complex.slitPlane) (ψ : ℝ) {ε : ℝ} (he : ε ≠ 0)
    (u : E) (ht : 0<T p (ε,x,u)) :
    let f := localMap p s χ ψ ε
    d.disk s (ε,x,u) = -p.Λ*ambient p (f x) (D f x u) := by
  intro f
  let y := reg p.frame.space s χ ψ x
  have hi : ξ (down p y) ∈ J := reg_band p.frame.space hs χ ψ hx hz
  have k : D f x u =
      D (scale p ε) (down p y) (down p (Disk.speed p.frame.space s (v u) (r u) (plane x) (vel u))) := by
    have dd := (reg_smooth p.frame.space s ψ hc).differentiableAt (by simp)
    have dx := (down p).differentiableAt.comp x dd
    unfold D f localMap
    rw [fderiv_comp x ((smooth p ε).1.contDiffAt.differentiableAt (by simp)) dx,
      fderiv_comp x (down p).differentiableAt dd,(down p).hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,dreg _ _ _ hc]
    rfl
  rw [k,d.expression hs hx hz χ ψ ε u ht]
  unfold f localMap
  rw [Function.comp_apply,Function.comp_apply,pullback_eq]
  exact congrArg (-p.Λ*·) (p.cancel (Ioo_subset_Icc_self hi) _ _ _ _ _ he ht).symm

theorem positive (p : Horizon) (x u : E) : 0<T p (0,x,u) := by
  rw [T,p.square_zero]
  exact p.pR

theorem punctured (hs : s^2=1) (A : Filling p.frame.space s)
    (hx : x ∈ dom) (hz : 0<Disk.t (plane x)) (u : E) :
    d.disk s (0,x,u) = A.field x u := by
  let χ := (Disk.cart (plane x)).arg
  have hc := Disk.slit hz
  have hi := reg_band p.frame.space hs χ 0 hx hz
  have hy : ξ (down p (reg p.frame.space s χ 0 x)) ∈ J := hi
  rw [A.regular p.frame.full hs 0 hx hz hc,dreg _ _ _ hc,down_metric p hi,
    d.expression hs hx hz χ 0 0 u (positive p x u)]
  rw [p.at_zero (Ioo_subset_Icc_self hy)]
  exact congrArg (-p.Λ*·) (p.metric hy _)

theorem at_zero (hs : s^2=1) (A : Filling p.frame.space s)
    (hx : x ∈ dom) (u : E) : d.disk s (0,x,u) = A.field x u := by
  have cf : ContinuousAt (fun y => d.disk s (0,y,u)) x :=
    (d.analytic hs (a:=(0,x,u)) hx (positive p x u)).continuousAt.comp
      (f:=fun y => ((0:ℝ),y,u)) (by fun_prop)
  have cg : ContinuousAt (fun y => A.field y u) x :=
    (A.smooth p.frame.twisted hs hx u).continuousAt.comp (f:=fun y => (y,u)) (by fun_prop)
  apply tendsto_nhds_unique_of_frequently_eq cf.tendsto cg.tendsto
  let q : (ZMod 1)ˣ := 1
  have fr := frequent p.frame.twisted p.frame.twisted (Homeomorph.refl (Spacetime q)) s 0 hx
  apply (fr.and_eventually (opened.eventually_mem hx)).mono
  rintro y ⟨⟨e,_⟩,h⟩
  exact d.punctured hs A h ((interior p.frame.twisted q hs 0 h).mp e) u

#print axioms expression
#print axioms nonzero
#print axioms at_zero
end Signs
end PC3461.Kerr
end
