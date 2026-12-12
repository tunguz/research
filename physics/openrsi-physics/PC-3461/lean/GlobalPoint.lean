import GlobalSphere

/- Volume coordinate and turns on the unit sphere. This parametrization
is continuous all the way to both circles, where one phase disappears. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open LensTorus

def radii (x : ℝ) : ℂ × ℂ :=
  ((Real.sqrt ((1+x)/2) : ℂ), (Real.sqrt ((1-x)/2) : ℂ))

theorem radii_mem {x : ℝ} (hx : x ∈ I) : radii x ∈ LensTorus.Sphere := by
  have h1 : 0 ≤ (1+x)/2 := by linarith [hx.1]
  have h2 : 0 ≤ (1-x)/2 := by linarith [hx.2]
  simp only [radii,LensTorus.Sphere,Set.mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h1,Real.sq_sqrt h2]
  ring

def initial (x : ℝ) : S3 :=
  if h : x ∈ I then ⟨radii x,radii_mem h⟩ else ⟨(1,0),by simp [LensTorus.Sphere]⟩

def point (x : ℝ) (w : ℝ × ℝ) := rotateS (LensLattice.reduce w) (initial x)

variable {x : ℝ} {z : S3}

theorem initial_val (hx : x ∈ I) : (initial x).val = radii x := by simp [initial,hx]

theorem point_val (hx : x ∈ I) (w : ℝ × ℝ) :
    (point x w).val =
      ((Real.sqrt ((1+x)/2) : ℂ)*Complex.exp (↑(2*Real.pi*w.1)*Complex.I),
       (Real.sqrt ((1-x)/2) : ℂ)*Complex.exp (↑(2*Real.pi*w.2)*Complex.I)) := by
  change rotate ((w.1 : UnitAddCircle),(w.2 : UnitAddCircle)) (initial x).val = _
  rw [initial_val hx]
  simp only [rotate,radii,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,mul_comm]

theorem point_radians (hx : x ∈ I) (s t : ℝ) :
    (point x (s/(2*Real.pi),t/(2*Real.pi))).val =
      ((Real.sqrt ((1+x)/2) : ℂ)*Complex.exp (s*Complex.I),
       (Real.sqrt ((1-x)/2) : ℂ)*Complex.exp (t*Complex.I)) := by
  rw [point_val hx]
  simp [mul_div_cancel₀ _ (show 2*Real.pi ≠ 0 from by positivity)]

theorem coord_point (hx : x ∈ I) (w : ℝ × ℝ) : coord (point x w) = x := by
  have h1 : 0 ≤ (1+x)/2 := by linarith [hx.1]
  have h2 : 0 ≤ (1-x)/2 := by linarith [hx.2]
  rw [point,coord_rotate,coord,initial_val hx]
  simp only [radii,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h1,Real.sq_sqrt h2]
  ring

theorem point_cont (w : ℝ × ℝ) : ContinuousOn (fun t => point t w) I := by
  have e : ContinuousOn initial I := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (show ContinuousOn radii I by unfold radii; fun_prop).congr
      (fun _ hx => initial_val hx)
  exact (continuous_const_vadd (LensLattice.reduce w)).comp_continuousOn e

theorem coord_mem (z : S3) : coord z ∈ I := by
  have hz : ‖z.val.1‖^2 + ‖z.val.2‖^2 = 1 := z.property
  unfold coord
  constructor <;> nlinarith [sq_nonneg ‖z.val.1‖,sq_nonneg ‖z.val.2‖]

theorem point_surj (z : S3) : ∃ w, point (coord z) w = z := by
  refine ⟨(Complex.arg z.val.1/(2*Real.pi),Complex.arg z.val.2/(2*Real.pi)),?_⟩
  apply Subtype.ext
  have hz : ‖z.val.1‖^2 + ‖z.val.2‖^2 = 1 := z.property
  have e1 : (1+coord z)/2 = ‖z.val.1‖^2 := by unfold coord; linarith
  have e2 : (1-coord z)/2 = ‖z.val.2‖^2 := by unfold coord; linarith
  rw [point_radians (coord_mem z),e1,e2,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Complex.norm_mul_exp_arg_mul_I,Complex.norm_mul_exp_arg_mul_I]

theorem initial_free (hx : x ∈ J) : Function.Injective (fun θ => rotateS θ (initial x)) := by
  have h1 : (initial x).val.1 ≠ 0 := by
    rw [initial_val (Ioo_subset_Icc_self hx)]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
  have h2 : (initial x).val.2 ≠ 0 := by
    rw [initial_val (Ioo_subset_Icc_self hx)]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hx.2])).ne'
  intro θ φ e
  have inj := AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  exact Prod.ext (inj (Circle.coe_injective (mul_right_cancel₀ h1
    (congrArg (fun z : S3 => z.val.1) e))))
    (inj (Circle.coe_injective (mul_right_cancel₀ h2
      (congrArg (fun z : S3 => z.val.2) e))))

theorem rotate_point (θ : Torus) (x : ℝ) (w : ℝ × ℝ) :
    rotateS θ (point x w) = rotateS (θ + LensLattice.reduce w) (initial x) :=
  Subtype.ext (rotate_add _ _ _).symm

theorem orbit_point {n : ℕ} [NeZero n] (q : (ZMod n)ˣ) (hx : x ∈ J) (w z : ℝ × ℝ) :
    orbit q (point x w) = orbit q (point x z) ↔ z-w ∈ LensLattice.lattice q := by
  rw [orbit_eq]
  change _ ↔ LensLattice.reduce (z-w) ∈ deck q
  rw [map_sub]
  constructor
  · rintro ⟨θ,hθ,e⟩
    rw [rotate_point] at e
    have eq := initial_free hx e
    rw [← eq,add_sub_cancel_right]
    exact hθ
  intro h
  exact ⟨_,h,by rw [rotate_point,sub_add_cancel]; rfl⟩

#print axioms point_radians
#print axioms point_cont
#print axioms point_surj
#print axioms orbit_point
end PC3461.Global
end
