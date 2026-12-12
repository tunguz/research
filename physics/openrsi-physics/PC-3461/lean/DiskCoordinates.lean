import DiskFilling
import GlobalPoint

/- Explicit solid-torus charts of the same unit sphere as the
period and deck-action calculations. The transverse complex coordinate
has squared norm (1+s*x)/2. -/
open Set Filter Topology
open scoped Real ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open Global

abbrev Coord := Base × ℝ
def cis (θ : ℝ) := Complex.exp ((θ:ℂ) * Complex.I)
def cart (z : Base) : ℂ := (z.1:ℂ) + z.2 * Complex.I
def transverse (z : Base) := cart z / Real.sqrt 2
def pol (w : ℂ) : Base := (((Real.sqrt 2:ℂ)*w).re, ((Real.sqrt 2:ℂ)*w).im)

def swap (s : ℝ) (z : ℂ × ℂ) := if s = 1 then z else z.swap
def size (z : Base) := Real.sqrt ((2-t z)/2)
def build (s φ : ℝ) (p : Coord) : ℂ × ℂ :=
  swap s (transverse p.1, (size p.1:ℂ) * cis (φ+p.2))
def unpack (s φ : ℝ) (z : ℂ × ℂ) : Coord :=
  (pol (swap s z).1,Complex.arg ((swap s z).2 * cis (-φ)))

theorem cis_add (u v : ℝ) : cis (u+v) = cis u*cis v := by
  simp [cis,add_mul,Complex.exp_add]
theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_norm (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_ne (u : ℝ) : cis u ≠ 0 := Complex.exp_ne_zero _
theorem cis_arg (u : ℝ) (hu : u ∈ Ioo (-π) π) : Complex.arg (cis u) = u := by
  rw [cis,Complex.arg_exp]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,
    mul_one,mul_zero,add_zero]
  rw [toIocMod_eq_self]
  simpa only [show -π+2*π=π by ring] using (show u ∈ Ioc (-π) π from ⟨hu.1,hu.2.le⟩)

theorem tt (z : Base) : 0 ≤ t z := by unfold t; positivity
theorem swap_twice (s : ℝ) (z : ℂ × ℂ) : swap s (swap s z) = z := by
  unfold swap
  split <;> simp
theorem sphere_swap (s : ℝ) (z : ℂ × ℂ) :
    swap s z ∈ LensTorus.Sphere ↔ z ∈ LensTorus.Sphere := by
  unfold swap
  split
  · exact Iff.rfl
  · simp only [LensTorus.Sphere,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap,add_comm]

theorem sq2 : 0 < Real.sqrt 2 := by positivity

theorem cart_sq (z : Base) : ‖cart z‖^2 = t z := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [cart,t,pow_two]

theorem transverse_sq (z : Base) : ‖transverse z‖^2 = t z/2 := by
  rw [transverse,norm_div,div_pow,cart_sq,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

theorem pol_transverse (z : Base) : pol (transverse z) = z := by
  have ne : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sq2.ne'
  simp [pol,transverse,mul_div_cancel₀ _ ne,cart]
theorem transverse_pol (w : ℂ) : transverse (pol w) = w := by
  have ne : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sq2.ne'
  rw [transverse,cart,pol]
  simp only [Complex.re_add_im]
  field_simp

theorem build_mem (s φ : ℝ) {p : Coord} (hp : t p.1 ≤ 2) :
    build s φ p ∈ LensTorus.Sphere := by
  rw [build,sphere_swap]
  simp only [LensTorus.Sphere,Set.mem_ofPred_eq,transverse_sq,norm_mul,cis_norm,mul_one,
    size,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by linarith : 0 ≤ (2-t p.1)/2)]
  ring

def domain : Set Coord := {p | t p.1 < 2 ∧ p.2 ∈ Ioo (-π) π}
def range (s φ : ℝ) : Set S3 :=
  {z | (swap s z.val).2*cis (-φ) ∈ Complex.slitPlane}
def embed (s φ : ℝ) (p : Coord) : S3 :=
  if h : t p.1 ≤ 2 then ⟨build s φ p, build_mem s φ h⟩ else initial 0

theorem embed_val (s φ : ℝ) {p : Coord} (hp : t p.1 ≤ 2) :
    (embed s φ p).val = build s φ p := by simp [embed,hp]

theorem recover (s φ : ℝ) {p : Coord} (hp : p ∈ domain) :
    unpack s φ (build s φ p) = p ∧ embed s φ p ∈ range s φ := by
  have hz : 0 < size p.1 := Real.sqrt_pos.mpr (by linarith [hp.1])
  have e : ((size p.1:ℂ)*cis (φ+p.2))*cis (-φ) = size p.1*cis p.2 := by
    rw [mul_assoc,← cis_add,show φ+p.2+ -φ=p.2 by ring]
  have ar : Complex.arg ((size p.1:ℂ)*cis p.2) = p.2 := by
    rw [Complex.arg_real_mul _ hz,cis_arg _ hp.2]
  constructor
  · rw [unpack,build,swap_twice]
    simp only [pol_transverse,e,ar]
  · change (swap s _).2 * cis (-φ) ∈ Complex.slitPlane
    rw [embed_val s φ hp.1.le,build,swap_twice]
    simp only [e,Complex.mem_slitPlane_iff_arg,ar]
    exact ⟨hp.2.2.ne,mul_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') (cis_ne _)⟩

#print axioms transverse_sq
#print axioms recover
end PC3461.Disk
end
