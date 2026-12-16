import ZeroFacePosition

/- Correct the six elapsed-time columns in the logarithmic time
coordinate. The first five use the same formulas as ZeroConeCorrect
with a different set of admissible initial data. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face
open Cone (shiftX shiftY shiftZ shiftS shiftR row₁ row₂ row₃ row₄ row₅)

variable {B : Band} {G A b U V X₀ x y z s r ξ l : ℝ → ℝ} {w₀ : ℝ}

set_option maxHeartbeats 2000000 in
theorem corrected_five (e : Cone.Elapsed G A b U V x y z s r l w₀)
    (h : Return B G A b U V w₀) :
    Cone.Linear G A b U V (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
      (shiftS s l U G V b) (shiftR r l U V b) w₀ := by
  constructor <;> intro w hw <;> have hb := (h.down w hw).ne'
  · refine ((e.dx w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul
      ((h.da w hw).fun_div (h.db w hw) hb))).congr_deriv ?_
    unfold row₁ shiftY shiftZ
    field_simp
    ring
  · have a := ((h.da w hw).neg.div_const 2).fun_add ((h.du w hw).fun_div (h.db w hw) hb)
    refine ((e.dy w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul a)).congr_deriv ?_
    simp only [row₂, shiftY, shiftZ, shiftS, Pi.neg_apply]
    field_simp
    ring
  · have d := h.db w hw
    have a := ((((d.fun_mul d).div_const 2).add_const 2).fun_sub
      ((h.dg w hw).const_mul 6)).fun_div d hb
    refine ((e.dz w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul a)).congr_deriv ?_
    unfold row₃ shiftX shiftZ
    field_simp
    ring
  · have a := (h.du w hw).neg.fun_add
      (((h.dg w hw).fun_mul (h.dv w hw)).fun_div (h.db w hw) hb)
    refine ((e.ds w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul a)).congr_deriv ?_
    simp only [row₄, shiftX, shiftZ, shiftS, shiftR, Pi.neg_apply]
    field_simp
    ring
  · have a := (((h.du w hw).const_mul (-10)).fun_div (h.db w hw) hb).fun_add
      (((h.dv w hw).const_mul 3).div_const 2)
    refine ((e.dr w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul a)).congr_deriv ?_
    unfold row₅ shiftZ shiftS shiftR
    field_simp
    ring

structure Elapsed (G A b U V X₀ x y z s r ξ l : ℝ → ℝ) (w₀ : ℝ) : Prop
    extends Cone.Elapsed G A b U V x y z s r l w₀ where
  position : ∀ w ≥ w₀, HasDerivAt X₀ (1/b w + X₀ w/2) w
  dξ : ∀ w ≥ w₀, HasDerivAt ξ (z w*X₀ w/(2*b w) + ξ w/2) w

def shiftξ (ξ l X₀ b : ℝ → ℝ) (w : ℝ) := ξ w + 2*l w*(1/b w + X₀ w/2)

theorem Elapsed.correct (e : Elapsed G A b U V X₀ x y z s r ξ l w₀)
    (h : Return B G A b U V w₀) :
    Linear G A b U V (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
      (shiftS s l U G V b) (shiftR r l U V b) (shiftξ ξ l X₀ b) w₀ := by
  refine ⟨corrected_five e.toElapsed h, ?_⟩
  intro w hw
  have hb := (h.down w hw).ne'
  have dp := sixth_row (h.db w hw) (e.position w hw) hb
  refine ((e.dξ w hw).fun_add (((e.dl w hw).const_mul 2).fun_mul dp)).congr_deriv ?_
  unfold row₆ shiftZ shiftξ
  field_simp
  ring

/-- The cut data and the limiting expansion at a regular cap are
explicit inputs. A fixed-slope tangent in the tested plane is impossible. -/
theorem terminal_test (h : Return B G A b U V w₀)
    (e : Elapsed G A b U V X₀ x y z s r ξ l w₀)
    {P Q : Vec} {a a' c d α β lo hi m k pos L : ℝ} {q tail : ℝ → ℝ}
    (g : Gram B.matrix (combine P Q a a') (combine P Q c d) lo hi m)
    (initial : (⟨shiftX x l A b w₀,shiftY y l A b U w₀,shiftZ z l b G w₀,
      shiftS s l U G V b w₀,shiftR r l U V b w₀,shiftξ ξ l X₀ b w₀⟩ : Vec) =
      combine P Q α β)
    (nz : α ≠ 0 ∨ β ≠ 0)
    (cap : Cone.Cap (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
      (shiftS s l U G V b) (shiftR r l U V b) k)
    (q₀ : Tendsto q atTop (𝓝 0)) (t₀ : Tendsto tail atTop (𝓝 L))
    (endpos : pos = -k ∨ pos = k/2)
    (expansion : ∀ᶠ w in atTop, shiftξ ξ l X₀ b w = pos / q w + q w * tail w) : k ≠ 0 := by
  intro hk
  have hp := fixed_position q₀ t₀ endpos hk expansion
  rw [hk] at cap
  exact plane_test h (e.correct h) g initial nz ⟨cap,hp⟩

#print axioms corrected_five
#print axioms Elapsed.correct
#print axioms terminal_test
end PC3461.Projection.Zero.Face
