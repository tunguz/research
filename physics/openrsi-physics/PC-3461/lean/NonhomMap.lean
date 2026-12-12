import NonhomResult

/- A translated angular map together with the affine base map
preserves the complete spacetime metric, including r dv in the
horizontal lift. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Nonhom
open Global AdSGeometry

variable {a b : Space} {c u : ℝ} {x t : E}

@[simp] theorem linear_v (x : E) : v (linear a b c u x) = c*v x := by
  simp [apply_linear]
  ring

@[simp] theorem linear_r (x : E) : r (linear a b c u x) = r x/c := by
  simp [apply_linear]
  ring

theorem linear_bij (a b : Space) (nc : c ≠ 0) (sg : u^2 = 1) :
    Function.Bijective (linear a b c u) := by
  have inj : Function.Injective (linear a b c u) := by
    intro x y eq
    have hv := congrArg v eq
    have hr := congrArg r eq
    rw [linear_v,linear_v,mul_right_inj' nc] at hv
    rw [linear_r,linear_r,div_left_inj' nc] at hr
    apply (push_bij a b (by norm_num : (1:ℝ)^2=1) sg).1
    rw [apply_linear,apply_linear,hv,hr,add_left_inj,add_left_inj] at eq
    exact eq
  exact ⟨inj,LinearMap.surjective_of_injective (f := (linear a b c u).toLinearMap) inj⟩

theorem translate_r (rt : r t = 0) : r (translate a b c u t x) = r x/c := by
  simp [translate,rt]

theorem translate_X (xt : ξ t = 0) : X (translate a b c u t x) = X (push a b 1 u x) := by
  change ξ (linear a b c u x+t) = ξ (push a b 1 u x)
  simp [xt]

theorem vert (a b : Space) (u : ℝ) (nc : c ≠ 0) (rt : r t = 0) (x z : E) :
    linear a b c u z - hor (translate a b c u t x) (linear a b c u z) =
      push a b 1 u z - hor (push a b 1 u x) (push a b 1 u z) := by
  simp only [hor,L,translate_r rt,push_r,push_v,linear_v,linear_r]
  have h : c * v z * (r x / c) = v z * r x := by field_simp
  rw [smul_sub,smul_smul,h,apply_linear,div_eq_mul_inv]
  module

theorem isometric (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (nc : c ≠ 0) (rt : r t = 0) (xt : ξ t = 0) (hx : x ∈ band) (z y : E) :
    a.chart.g x z y =
      b.chart.g (translate a b c u t x) (linear a b c u z) (linear a b c u y) := by
  rw [spacetime fa fb ha hb kk sg same hx,form_split fb (push_mem a b 1 sg hx),
    form_split fb (mem sg xt hx),vert _ _ _ nc rt,vert _ _ _ nc rt,translate_X xt]
  have hv (p : E) : push a b 1 u p - hor (push a b 1 u x) (push a b 1 u p) ∈ V := by
    simp [memV,hor]
  rw [b.metric.vertical _ _ (hv z) _ (hv y),b.metric.vertical _ _ (hv z) _ (hv y),translate_X xt]
  simp only [translate_r rt,linear_v,linear_r,push_r,push_v]
  field_simp

theorem chartIso (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (nc : c ≠ 0) (rt : r t = 0) (xt : ξ t = 0) :
    PatchIso a b band (translate a b c u t) := by
  have smooth : ContDiff ℝ 3 (translate a b c u t) :=
    (linear a b c u).contDiff.add contDiff_const
  have map (x) (hx : x ∈ band) : translate a b c u t x ∈ band := mem sg xt hx
  have der (x) : D (translate a b c u t) x = linear a b c u :=
    ((linear a b c u).hasFDerivAt.add_const t).fderiv
  refine ⟨⟨band_open,fun _ hx => fa.reg hx,fun x hx => fb.reg (map x hx),
    fun _ _ => (smooth.of_le (by norm_num)).contDiffAt,?_,?_⟩,band_connected,fun _ hx => hx,map,
    fun _ _ => smooth.contDiffAt,fa,fun x hx => fb _ (map x hx)⟩
  · intro x _
    rw [der]
    exact linear_bij a b nc sg
  intro x hx z y
  rw [der]
  exact isometric fa fb ha hb kk sg same nc rt xt hx z y

#print axioms linear_bij
#print axioms vert
#print axioms isometric
#print axioms chartIso
end PC3461.Nonhom
end
