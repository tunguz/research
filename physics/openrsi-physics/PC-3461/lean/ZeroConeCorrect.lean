import ZeroConeCap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/- From the tangent propagated at a fixed elapsed time to the fixed-Q
variation. We write w = −log Q and evaluate every propagated quantity
along the base solution, with dw/ds = b. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

variable {G A b U V x y z s r l : ℝ → ℝ} {w₀ : ℝ}

/-- Df·δY and the logarithmic scale equation, divided by b for the
reference time change. The first five components are variations at
fixed elapsed time. l = δ log √Q at fixed elapsed time. -/
structure Elapsed (G A b U V x y z s r l : ℝ → ℝ) (w₀ : ℝ) : Prop where
  dx : ∀ w ≥ w₀, HasDerivAt x (y w/b w) w
  dy : ∀ w ≥ w₀, HasDerivAt y ((-z w*A w/2 - b w*y w/2 + s w)/b w) w
  dz : ∀ w ≥ w₀, HasDerivAt z ((b w*z w-6*x w)/b w) w
  ds : ∀ w ≥ w₀, HasDerivAt s ((-z w*U w-b w*s w+x w*V w+G w*r w)/b w) w
  dr : ∀ w ≥ w₀, HasDerivAt r ((-10*s w+3*z w*V w/2+3*b w*r w/2)/b w) w
  dl : ∀ w ≥ w₀, HasDerivAt l (-z w / (2*b w)) w

def shiftX (x l A b : ℝ → ℝ) (w : ℝ) := x w + 2*l w*(A w/b w)
def shiftY (y l A b U : ℝ → ℝ) (w : ℝ) := y w + 2*l w*(-A w/2 + U w/b w)
def shiftZ (z l b G : ℝ → ℝ) (w : ℝ) := z w + 2*l w*((b w*b w/2 + 2 - 6*G w)/b w)
def shiftS (s l U G V b : ℝ → ℝ) (w : ℝ) := s w + 2*l w*(-U w + G w*V w/b w)
def shiftR (r l U V b : ℝ → ℝ) (w : ℝ) := r w + 2*l w*(-10*U w/b w + 3*V w/2)

set_option maxHeartbeats 2000000 in
theorem Elapsed.correct (e : Elapsed G A b U V x y z s r l w₀)
    (h : Return G A b U V w₀) :
    Linear G A b U V (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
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

/-- The terminal test is usable directly on the elapsed-time data of
the interval integrator. The regularity and rank implications are inputs. -/
theorem terminal_test (h : Return G A b U V w₀)
    (e : Elapsed G A b U V x y z s r l w₀)
    (init : 0 < value (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
      (shiftS s l U G V b) (shiftR r l U V b) w₀)
    {a d k j κ : ℝ}
    (regular : a = 0 → Cap (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
      (shiftS s l U G V b) (shiftR r l U V b) k)
    (rank : a = 0 → k = κ^2 * d * j) : a ≠ 0 ∨ d ≠ 0 :=
  fixed_slope_test h (e.correct h) init regular rank

#print axioms Elapsed.correct
#print axioms terminal_test
end PC3461.Projection.Zero.Cone
