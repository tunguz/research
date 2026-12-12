import AdSGeometryLeaves

/- Null frames and the mixed curvature obstruction on a twisting
biaxial chart. The normal connection formula and infinitesimal base
isotropy are the geometric inputs, with no nonvanishing assumption
on any curvature component. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSTwist
open AdSGeometry LensBoost

variable {a b : Chart} {x : E} {s : Set E} {f : E → E}

def offset (a : Chart) (x : E) := a.c*(r x)^2/2
def ell (a : Chart) (x : E) := L x + offset a x • M
def enn (a : Chart) (x : E) := (a.G x)⁻¹ • M

/-- The boost generator is the metric bivector ℓ ∧ n. -/
def boost (a : Chart) (x : E) : Module.End ℝ E :=
  (a.g x (enn a x)).smulRight (ell a x) - (a.g x (ell a x)).smulRight (enn a x)

/-- Construct the horizontal null frame and its infinitesimal boost
directly from L=∂v−r e, M=∂r and the horizontal metric entries. -/
theorem null_frame (h : Regular a x) (sym : ∀ u w, a.g x u w = a.g x w u) :
    a.g x (ell a x) (ell a x) = 0 ∧ a.g x (enn a x) (enn a x) = 0 ∧
    Frame (a.g x) V (ell a x) (enn a x) (boost a x) := by
  have hg := h.pos.ne'
  have ll : a.g x (ell a x) (ell a x) = 0 := by
    simp only [ell,offset,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,h.ll,h.lm,h.ml,h.mm]
    ring
  have nn : a.g x (enn a x) (enn a x) = 0 := by simp [enn,h.mm]
  have ln : a.g x (ell a x) (enn a x) = 1 := by simp [ell,enn,h.mm,h.lm,hg]
  have nl : a.g x (enn a x) (ell a x) = 1 := (sym _ _).trans ln
  have vl (u : E) (hu : u ∈ V) : a.g x (ell a x) u = 0 := by
    simp [ell,h.l u hu,h.m u hu]
  have vn (u : E) (hu : u ∈ V) : a.g x (enn a x) u = 0 := by simp [enn,h.m u hu]
  refine ⟨ll,nn,sym,ln,fun u hu => (sym _ _).trans (vl u hu),
    fun u hu => (sym _ _).trans (vn u hu),h.vp,?_,?_,?_,?_⟩
  · intro u
    have hv : u - hor x u ∈ V := by simp [memV,hor]
    have d : hor x u = v u • ell a x +
        (a.G x*(r u-offset a x*v u)) • enn a x := by
      unfold hor ell enn
      rw [smul_smul (a.G x * _) _ M, mul_comm (a.G x) _, mul_assoc, mul_inv_cancel₀ hg]
      module
    have hl := vl _ hv
    have hn := vn _ hv
    rw [map_sub,d,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ll,ln,
      mul_zero,zero_add,mul_one,sub_eq_zero] at hl
    rw [map_sub,d,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,nl,nn,
      mul_zero,add_zero,mul_one,sub_eq_zero] at hn
    refine ⟨u-hor x u,hv,?_⟩
    rw [sym u _,sym u _,hl,hn,← d,add_sub_cancel]
  · simp [boost,nl,ll]
  · simp [boost,nn,ln]
  · intro u hu
    simp [boost,vl u hu,vn u hu]

variable {G A P ω : ℝ → ℝ} {k : ℝ}

/-- Explicit source profile, with the individual functions named so
the angular equation and the chart metric use exactly the same data. -/
structure Biaxial (a : Chart) (G A P ω : ℝ → ℝ) : Prop where
  warp : ∀ x, a.G x = G (X x)
  vertical : ∀ x, ∀ u ∈ V, ∀ w ∈ V, a.g x u w =
    X u * X w / A (X x) + P (X x) * (α u + ω (X x)*β u) * (α w + ω (X x)*β w) +
      A (X x) / P (X x) * β u * β w

def radial : E := (0,0,1,0,0)
def transverse (c : ℝ) : E := (0,0,0,-c,1)
theorem radial_v : radial ∈ V := ⟨rfl,rfl⟩
theorem transverse_v (c : ℝ) : transverse c ∈ V := ⟨rfl,rfl⟩

/-- Exterior derivative of the angular part of h, evaluated on the
constant coordinate vector fields with values u and w. -/
def curl (a : Chart) (x u w : E) :=
  deriv (fun t => angular a (ray x u t) w) 0 - deriv (fun t => angular a (ray x w t) u) 0

def Normal (a : Chart) (x : E) (R : Tensor4 E) : Prop :=
  ∀ u ∈ V, ∀ w ∈ V, R (ell a x) (enn a x) u w = curl a x u w / 2

private theorem angular_eq (data : Biaxial a G A P ω) (x u : E) (hu : u ∈ V) :
    angular a x u = P (X x)/a.G x * (α u + ω (X x)*β u) := by
  unfold angular
  rw [data.vertical _ _ eV _ hu]
  simp only [show X e = 0 from rfl,show α e = 1 from rfl,show β e = 0 from rfl,
    zero_mul,zero_div,mul_zero,zero_add,add_zero,mul_one]
  ring

private theorem p_pos (h : Regular a x) (data : Biaxial a G A P ω) : 0 < P (X x) := by
  have he : e ≠ 0 := by simp [e]
  have hp := h.vp e eV he
  rw [data.vertical _ _ eV _ eV] at hp
  simpa [e,X,α,β] using hp

/-- Evaluate the mixed block on ∂x and ∂ψ−ω(x)∂φ. The derivative
of P/G drops out because the second vector kills dφ+ω(x)dψ. -/
theorem mixed {R : Tensor4 E} (reg : Regular a x) (data : Biaxial a G A P ω)
    (normal : Normal a x R) (dp : DifferentiableAt ℝ P (X x))
    (tw : HasDerivAt ω (k/(G (X x)*P (X x)^2)) (X x)) :
    R (ell a x) (enn a x) radial (transverse (ω (X x))) =
      k/(2*G (X x)^2*P (X x)) := by
  let y := fun t => X (ray x radial t)
  have ey : y 0 = X x := by simp [y]
  have dy : HasDerivAt y 1 0 := by
    simpa [y,ray,X,radial] using! (hasDerivAt_id' (0:ℝ)).const_add (X x)
  have dP := dp.hasDerivAt.comp_of_eq 0 dy ey.symm
  have dG := along reg.diff radial
  have dω := (tw.comp_of_eq 0 dy ey.symm).const_add (-ω (X x))
  have hg : 0 < G (X x) := reg.pos.trans_eq (data.warp x)
  have hp := p_pos reg data
  have d := (dP.fun_div dG (by rw [ray_zero]; exact reg.pos.ne')).fun_mul dω
  have first : (fun t => angular a (ray x radial t) (transverse (ω (X x)))) =
      (fun t => (P ∘ y) t/a.G (ray x radial t)*(-ω (X x)+(ω ∘ y) t)) := by
    funext t
    rw [angular_eq data _ _ (transverse_v _)]
    simp only [transverse,α,β,mul_one,y,Function.comp_apply]
  have second : (fun t => angular a (ray x (transverse (ω (X x))) t) radial) =
      (fun _ => (0:ℝ)) := by
    funext t
    rw [angular_eq data _ _ radial_v]
    simp [radial,α,β]
  rw [normal _ radial_v _ (transverse_v _), curl, first, second, d.deriv, deriv_const']
  simp only [Function.comp_apply,ey,neg_add_cancel,mul_zero,zero_add,ray_zero,
    data.warp,mul_one,sub_zero]
  field_simp

/-- The pair-isometry conclusion for a twisting source in adapted
coordinates. Besides the two metric profiles and the C² isometry,
the geometric inputs are curvature symmetries and compatibility, base
boost invariance, and the source normal connection identity. No frame,
dense set, nonzero mixed component, or target twist is postulated. -/
theorem pair (iso : AdSGeometry.Isometry a b s f) (conn : IsPreconnected s)
    (src : Biaxial a G A P ω) (tgt : Profile b)
    (sym : ∀ x ∈ s, ∀ u w, a.g x u w = a.g x w u)
    (hk : k ≠ 0) (dp : ∀ x ∈ s, DifferentiableAt ℝ P (X x))
    (tw : ∀ x ∈ s, HasDerivAt ω (k/(G (X x)*P (X x)^2)) (X x))
    (R S : E → Tensor4 E)
    (cur : ∀ x ∈ s, Curvature (R x))
    (map : ∀ x ∈ s, ∀ u w p q, R x u w p q =
      S (f x) (D f x u) (D f x w) (D f x p) (D f x q))
    (inv : ∀ x ∈ s, Preserves (R x) (boost a x))
    (inv' : ∀ x ∈ s, Preserves (S (f x)) (boost b (f x)))
    (normal : ∀ x ∈ s, Normal a x (R x)) :
    ∃ σ : ℝ, σ^2 = 1 ∧
    let F := angles σ ∘ f
    (∀ t ⊆ s, IsPreconnected t → (∀ x ∈ t, ∀ y ∈ t, y-x ∈ V) →
      ∀ x ∈ t, ∀ y ∈ t, F y - F x ∈ V) ∧
    ∀ x ∈ s, ∀ u ∈ V, D F x u ∈ V ∧
      (∀ w ∈ V, a.g x u w = b.g (F x) (D F x u) (D F x w)) ∧
      oneForm a x u = oneForm b (F x) (D F x u) := by
  apply AdSGeometry.pair iso conn _ tgt
  intro x hx
  have reg := iso.src x hx
  have sym' (u w : E) : b.g (f x) u w = b.g (f x) w u := by
    obtain ⟨y,rfl⟩ := (iso.bij x hx).2 u
    obtain ⟨z,rfl⟩ := (iso.bij x hx).2 w
    rw [← iso.met x hx, ← iso.met x hx, sym x hx y z]
  apply subset_closure
  refine ⟨hx,ell a x,enn a x,ell b (f x),enn b (f x),boost a x,boost b (f x),R x,S (f x),
    (null_frame reg (sym x hx)).2.2,(null_frame (iso.tgt x hx) sym').2.2,
    cur x hx,inv x hx,inv' x hx,⟨radial,radial_v,transverse (ω (X x)),transverse_v _,?_⟩,map x hx⟩
  have hg := reg.pos.trans_eq (src.warp x)
  have hp := p_pos reg src
  rw [mixed reg src (normal x hx) (dp x hx) (tw x hx)]
  exact div_ne_zero hk (by positivity)

#print axioms null_frame
#print axioms mixed
#print axioms pair
end PC3461.AdSTwist
end
