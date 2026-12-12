import HomSmooth

/- The squared length in the full Lorentzian metric is expressed in
terms of the round differential, Hopf contact form and the two base
quantities r dv and dv dr. A unitary transformation preserves all
terms, including the cross term between contact and r dv. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Hom
open Global Hopf AdSGeometry

variable {a b : Space} {x : E} {μ c d : ℝ} {N : Cone.Endo} {f : E → E}

theorem angular (a : Space) (hx : x ∈ band) (u : E) :
    Dz a x (u-Cone.horizontal u) = Dz a x u := by
  have e : Dz a x (Cone.horizontal u) = 0 := by
    apply (along ((smooth a hx).differentiableAt (by norm_num)) (Cone.horizontal u)).unique
    apply (hasDerivAt_const (0:ℝ) (z a x)).congr_of_eventuallyEq
    refine Eventually.of_forall (fun t => Cone.z_eq a ?_)
    simp [ray,Cone.horizontal,show Cone.tail T = 0 from rfl,show Cone.tail M = 0 from rfl]
  rw [map_sub,e,sub_zero]

def quad (μ D C L H : ℝ) :=
  (-D^2 + 2*C)*μ + 4*μ/B μ*(L-H^2) + P μ*(2*scale μ*rate μ*H+D)^2

theorem formula (fa : Full a) (ha : Twisted a) (ma : Homogeneous a.K μ a.G a.P a.Q)
    (hx : x ∈ band) (w : E) :
    a.chart.g x w w =
      quad μ (r x*v w) (v w*r w) (normSq (Dz a x w)) (contact (z a x) (Dz a x w)) := by
  let y := w-Cone.horizontal w
  have hy : y ∈ V := by simp [memV,y,Cone.horizontal]
  have dec : w-hor x w = y + (r x*v w) • e := by
    unfold y hor L
    change w - (v w • (T-r x • e)+r w • M) =
      w-(v w • T+r w • M)+(r x*v w) • e
    module
  obtain ⟨eg,ep,_⟩ := ma.2 _ (Ioo_subset_Icc_self (show X x ∈ J from hx))
  have pe : a.chart.g x e e = P μ := (a.ee x).trans ep
  have dy : Dz a x y = Dz a x w := angular a hx w
  rw [form_split fa hx,eg,dec]
  simp only [map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
    pe,fa.sym hx y e,Hopf.metric ha ma hx hy,Hopf.generator ha ma hx hy,dy]
  unfold quad
  ring

theorem quadratic (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (nc : c ≠ 0) (un : Cone.Unitary N 1) (hx : x ∈ band) (hf : f x ∈ band)
    (df : DifferentiableAt ℝ f x)
    (rep : ∀ᶠ y in 𝓝 x, v (f y) = c*v y+d ∧ r (f y) = r y/c ∧ z b (f y) = N (z a y))
    (u : E) : a.chart.g x u u = b.chart.g (f x) (D f x u) (D f x u) := by
  have tr : Tendsto (ray x u) (𝓝 0) (𝓝 x) := by simpa only [ray_zero] using (ray_d x u).continuousAt.tendsto
  have dv : v (D f x u) = c*v u :=
    (proj v (along df u)).unique
      ((((proj v (ray_d x u)).const_mul c).add_const d).congr_of_eventuallyEq
        ((tr.eventually rep).mono (fun _ h => h.1)))
  have dr : r (D f x u) = r u/c :=
    (proj r (along df u)).unique
      (((proj r (ray_d x u)).div_const c).congr_of_eventuallyEq
        ((tr.eventually rep).mono (fun _ h => h.2.1)))
  have dz : Dz b (f x) (D f x u) = N (Dz a x u) := by
    have lhs := ((smooth b hf).differentiableAt (by norm_num)).hasFDerivAt.comp x df.hasFDerivAt
    have rhs := N.hasFDerivAt.comp x ((smooth a hx).differentiableAt (by norm_num)).hasFDerivAt
    have eq := lhs.unique (rhs.congr_of_eventuallyEq (rep.mono (fun _ h => h.2.2)))
    exact DFunLike.congr_fun eq u
  rw [formula fa ha ma hx,formula fb hb mb hf,rep.self_of_nhds.2.1,rep.self_of_nhds.2.2,
    dv,dr,dz,un.length,un.skew,one_mul]
  congr 1 <;> field_simp

theorem polarize (fa : Full a) (fb : Full b) (hx : x ∈ band) (hf : f x ∈ band)
    (h : ∀ u, a.chart.g x u u = b.chart.g (f x) (D f x u) (D f x u)) (u w : E) :
    a.chart.g x u w = b.chart.g (f x) (D f x u) (D f x w) := by
  have e := h (u+w)
  simp only [map_add,LinearMap.add_apply,h u,h w,fa.sym hx w u,fb.sym hf (D f x w) (D f x u)] at e
  linarith

#print axioms formula
#print axioms quadratic
#print axioms polarize
end PC3461.Hom
end
