import AdSTwist

/- A coordinate curvature calculation for the normal two-plane.
   Every vector argument in a metric derivative is held constant,
   including the null vectors selected at the base point. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSNormal
open AdSGeometry LensBoost AdSTwist

def dg (a : Chart) (x d u w : E) :=
  deriv (fun t => a.g (ray x d t) u w) 0

def ddg (a : Chart) (x d p u w : E) :=
  deriv (fun t => dg a (ray x d t) p u w) 0

/-- The metric first-kind Koszul formula and the all-lowered coordinate
curvature formula for constant vector fields, in the order R(l,n,u,w). -/
structure Formula (a : Chart) (x : E) (R : Tensor4 E) (Γ : E → E → E) : Prop where
  koszul : ∀ b c d, 2 * a.g x (Γ b c) d =
    dg a x b c d + dg a x c b d - dg a x d b c
  curvature : ∀ l n u w, R l n u w =
    (ddg a x u n l w + ddg a x w l n u - ddg a x w n l u - ddg a x u l n w)/2 +
      a.g x (Γ l w) (Γ n u) - a.g x (Γ l u) (Γ n w)

variable {a : Chart} {s : Set E} {x y u w : E} {R : Tensor4 E} {Γ : E → E → E}
local notation "l" => ell a x
local notation "n" => enn a x

/-- The two horizontal null vectors span a nondegenerate plane and the
orthogonal complement is positive definite. -/
theorem nondegenerate (reg : Regular a x) (sym : ∀ b c, a.g x b c = a.g x c b)
    (h : ∀ w, a.g x u w = 0) : u = 0 := by
  obtain ⟨z,hz,dec⟩ := (null_frame reg sym).2.2.split u
  rw [h _,h _,zero_smul,zero_smul,zero_add,zero_add] at dec
  have hu : u ∈ V := dec.symm ▸ hz
  by_contra hn
  exact (reg.vp u hu hn).ne' (h u)

theorem sym_d (hs : IsOpen s) (hy : y ∈ s)
    (sym : ∀ z ∈ s, ∀ b c, a.g z b c = a.g z c b) (d b c : E) :
    dg a y d b c = dg a y d c b := by
  apply EventuallyEq.deriv_eq
  filter_upwards [ray_mem hs hy d] with t ht
  exact sym _ ht b c

theorem sym_dd (hs : IsOpen s) (hy : y ∈ s)
    (sym : ∀ z ∈ s, ∀ b c, a.g z b c = a.g z c b) (d p b c : E) :
    ddg a y d p b c = ddg a y d p c b := by
  apply EventuallyEq.deriv_eq
  filter_upwards [ray_mem hs hy d] with t ht
  exact sym_d hs ht sym p b c

private theorem nv (hs : IsOpen s) (hy : y ∈ s)
    (reg : ∀ z ∈ s, Regular a z) (hu : u ∈ V) (d : E) :
    dg a y d n u = 0 := by
  have e₀ : (fun t => a.g (ray y d t) n u) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [ray_mem hs hy d] with t ht
    simp [enn,(reg _ ht).m u hu]
  exact e₀.deriv_eq.trans (by rw [deriv_const'])

private theorem parallel (data : Profile a) (hu : u ∈ V) (hw : w ∈ V) (t : ℝ) :
    a.g (ray y n t) u w = a.g y u w := by
  obtain ⟨_,_,_,_,_,p⟩ := data
  have zero : X (ray y n t) = X y := by simp [X,ray,enn,M]
  rw [p _ u hu w hw,p y u hu w hw,zero]

private theorem vertical (data : Profile a) (hu : u ∈ V) (hw : w ∈ V) :
    dg a y n u w = 0 := by
  have e₀ : (fun t => a.g (ray y n t) u w) = (fun _ => a.g y u w) :=
    funext (parallel data hu hw)
  rw [dg, e₀, deriv_const']

/-- The coordinate vector ℓ at x differs from the horizontal lift at
the running point by a multiple of the vertical generator and of M. -/
private theorem nl (hs : IsOpen s) (hy : y ∈ s)
    (reg : ∀ z ∈ s, Regular a z) (data : Profile a) (hw : w ∈ V) :
    dg a y n l w = a.g y e w / a.G x := by
  have eq : (fun t => a.g (ray y n t) l w) =ᶠ[𝓝 0]
      (fun t => (r y - r x + t * (a.G x)⁻¹) * a.g y e w) := by
    filter_upwards [ray_mem hs hy n] with t ht
    have ext : l = L (ray y n t) + offset a x • M +
        (r y - r x + t * (a.G x)⁻¹) • e := by
      simp only [ell, L, ray, enn, map_add, map_smul, smul_eq_mul, rM]
      module
    rw [ext]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, (reg _ ht).l w hw, (reg _ ht).m w hw, parallel data eV hw,
      mul_zero,add_zero,zero_add]
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (a.G x)⁻¹).const_add
    (r y - r x)).mul_const (a.g y e w)
  exact eq.deriv_eq.trans (hd.deriv.trans (by ring))

private theorem ln (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ z ∈ s, Regular a z) (d : E) :
    dg a x d n l = fderiv ℝ a.G x d / a.G x := by
  have eq : (fun t => a.g (ray x d t) n l) =ᶠ[𝓝 0]
      (fun t => (a.G x)⁻¹ * a.G (ray x d t)) := by
    filter_upwards [ray_mem hs hx d] with t ht
    let y := ray x d t
    have ext : l = L y + offset a x • M + (r y - r x) • e := by
      unfold ell L
      module
    change a.g y n l = (a.G x)⁻¹ * a.G y
    rw [ext]
    simp [enn,(reg y ht).m e eV,(reg y ht).mm,(reg y ht).ml]
  exact eq.deriv_eq.trans (((along (reg x hx).diff d).const_mul (a.G x)⁻¹).deriv.trans
    (by ring))

private theorem nn (hs : IsOpen s) (hy : y ∈ s) (reg : ∀ z ∈ s, Regular a z) (d : E) :
    dg a y d n n = 0 := by
  have eq : (fun t => a.g (ray y d t) n n) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [ray_mem hs hy d] with t ht
    simp [enn,(reg _ ht).mm]
  exact eq.deriv_eq.trans (by rw [deriv_const'])

/-- The component Γ(n,u) is a pure multiple of n. Its vertical part
vanishes by positivity of the induced metric on V. -/
theorem connection_n (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ y ∈ s, Regular a y)
    (sym : ∀ y ∈ s, ∀ b c, a.g y b c = a.g y c b)
    (data : Profile a) (h : Formula a x R Γ) (hu : u ∈ V) :
    Γ n u = ((a.g x e u + fderiv ℝ a.G x u)/(2*a.G x)) • n := by
  have fr := (null_frame (reg _ hx) (sym _ hx)).2.2
  have gn : a.g x (Γ n u) n = 0 := by
    have h₁ := h.koszul n u n
    rw [sym_d hs hx sym n u n,nn hs hx reg u] at h₁
    linarith
  have gl : a.g x (Γ n u) l = (a.g x e u + fderiv ℝ a.G x u)/(2*a.G x) := by
    have h₁ := h.koszul n u l
    rw [sym_d hs hx sym n u l,nl hs hx reg data hu,ln hs hx reg u,
      nv hs hx reg hu l,sub_zero] at h₁
    rw [← add_div] at h₁
    rw [div_mul_eq_div_div,div_right_comm]
    linarith
  obtain ⟨z,hz,dec⟩ := fr.split (Γ n u)
  rw [gn,gl,zero_smul,zero_add] at dec
  have van : z = 0 := by
    by_contra hn
    have step := h.koszul n u z
    rw [vertical data hu hz,nv hs hx reg hz u,nv hs hx reg hu z,dec] at step
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,sym x hx n z,fr.nv z hz,mul_zero,zero_add] at step
    linarith [fr.pos z hz hn]
  rwa [van,add_zero] at dec

theorem connection_l (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ y ∈ s, Regular a y)
    (sym : ∀ y ∈ s, ∀ b c, a.g y b c = a.g y c b)
    (data : Profile a) (h : Formula a x R Γ) (hw : w ∈ V) :
    2 * a.g x (Γ l w) n = (fderiv ℝ a.G x w - a.g x e w) / a.G x := by
  rw [h.koszul, sym_d hs hx sym l w n, nv hs hx reg hw l, sym_d hs hx sym w l n,
    ln hs hx reg w, nl hs hx reg data hw, zero_add,sub_div]

private theorem second_zero (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ y ∈ s, Regular a y) (hu : u ∈ V) (d : E) :
    ddg a x d l n u = 0 := by
  have eq : (fun t => dg a (ray x d t) l n u) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [ray_mem hs hx d] with t ht
    exact nv hs ht reg hu l
  exact eq.deriv_eq.trans (by rw [deriv_const'])

private theorem second (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ y ∈ s, Regular a y) (data : Profile a)
    (d : ∀ b c, DifferentiableAt ℝ (fun y => a.g y b c) x)
    (hw : w ∈ V) (b : E) :
    ddg a x b n l w = fderiv ℝ (fun y => a.g y e w) x b / a.G x := by
  have eq : (fun t => dg a (ray x b t) n l w) =ᶠ[𝓝 0]
      (fun t => a.g (ray x b t) e w / a.G x) := by
    filter_upwards [ray_mem hs hx b] with t ht
    exact nl hs ht reg data hw
  exact eq.deriv_eq.trans ((along (d e w) b).div_const (a.G x)).deriv

private theorem angular_d (h : Regular a x)
    (d : ∀ b c, DifferentiableAt ℝ (fun y => a.g y b c) x) (p w : E) :
    deriv (fun t => angular a (ray x p t) w) 0 =
      (fderiv ℝ (fun y => a.g y e w) x p * a.G x -
        a.g x e w * fderiv ℝ a.G x p) / a.G x ^ 2 := by
  have hd := (along (d e w) p).fun_div (along h.diff p) (by rw [ray_zero]; exact h.pos.ne')
  simpa only [ray_zero,angular] using hd.deriv

/-- For the adapted chart, the normal curvature is exactly half
the curl of the angular one-form. No curvature component is supplied
as input beyond the general coordinate formula. -/
theorem normal (hs : IsOpen s) (hx : x ∈ s)
    (reg : ∀ y ∈ s, Regular a y)
    (sym : ∀ y ∈ s, ∀ u w, a.g y u w = a.g y w u)
    (data : Profile a)
    (d : ∀ u w, DifferentiableAt ℝ (fun y => a.g y u w) x)
    (h : Formula a x R Γ) : Normal a x R := by
  intro u hu w hw
  have lin (z : E) (hz : z ∈ V) :
      a.g x (Γ l z) n = (fderiv ℝ a.G x z - a.g x e z) / a.G x / 2 := by
    linarith only [connection_l hs hx reg sym data h hz]
  rw [h.curvature, second hs hx reg data d hw, second_zero hs hx reg hu,
    second hs hx reg data d hu, second_zero hs hx reg hw,
    connection_n hs hx reg sym data h hu, connection_n hs hx reg sym data h hw,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, lin u hu, lin w hw,
    curl,angular_d (reg _ hx) d,angular_d (reg _ hx) d]
  have nz := (reg x hx).pos.ne'
  field_simp
  ring

#print axioms nondegenerate
#print axioms sym_d
#print axioms sym_dd
#print axioms connection_n
#print axioms connection_l
#print axioms normal
end PC3461.AdSNormal
end
