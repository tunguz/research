import Turns.ReversalMomentAxisJet
import Turns.ReversalMomentAxisFaceSymbol

/-!
# Restriction to height at most one in the actual symbol

We preserve both weight and total parameter degree. All terms with
positive height share the same square-zero factor.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone.Jet
open PowerSeries LastPole.Tensor
open Face (cone_W cone_h cone_u cone_diag)

variable {R A : Type*} [CommRing R] [CommRing A] (f : Jet R A)

def eps : A⟦X⟧⟦X⟧ := C (C f.ε)

@[simp] theorem eps_sq : f.eps^2 = 0 := by
  rw [eps, ← map_pow, ← map_pow, f.nil, map_zero, map_zero]

def center (p : R) : A⟦X⟧⟦X⟧ := C (C (f.ι p)) * X

def inverse (_f : Jet R A) (i : Fin 3) (d : ℕ) : A⟦X⟧⟦X⟧ :=
  C (C (![(1:A), 0, 0] i) * X^d)

def inactive (i : Fin 3) : A⟦X⟧⟦X⟧ := C (C (![0,f.y,f.z] i))

theorem mark_scalar (a : R) : f.mark (scalar a) = f.center a := by
  rw [scalar, f.mark_mul (cone_C (good_single 0 _ (by decide))) cone_X, mark_X,
    mark_C, eval_zero]
  rfl

theorem mark_w : f.mark w = f.eps * C X := by
  simp [w,v,eval_single,heightOne,eps]

theorem mark_τ : f.mark τ = f.eps := by
  simp [τ,v,eval_single,heightOne,eps]

theorem mark_w₂ (i : Fin 3) : f.mark (w^2*invD i) = f.inverse i 2 := by
  rw [sq,w,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,heightOne,axis,f.nil,inverse]

theorem mark_wτ (i : Fin 3) : f.mark (w*τ*invD i) = f.inverse i 1 := by
  rw [w,τ,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,heightOne,axis,f.nil,inverse]

theorem mark_D (i : Fin 3) : f.mark (D i) = f.inactive i := by
  fin_cases i <;> norm_num [D,v,eval_single,heightOne,axis,f.nil,inactive]

theorem mark_two : f.mark 2 = 2 := by
  rw [show (2:S R) = 1+1 by ring, map_add, mark_one]
  ring

theorem mark_eight : f.mark 8 = 8 := by
  rw [show (8:S R) = 2*(2*2) by ring, f.mark_mul cone_two (cone_two.mul cone_two),
    f.mark_mul cone_two cone_two, mark_two]
  ring

theorem mark_W (i : Fin 3) : f.mark (Wn τ (D i)) = Wn f.eps (f.inactive i) := by
  rw [Wn, map_add, map_sub, f.mark_pow cone_τ, f.mark_pow (cone_D i),
    f.mark_mul (cone_two.mul (cone_two.sub cone_τ)) (cone_D i),
    f.mark_mul cone_two (cone_two.sub cone_τ), map_sub, mark_two, mark_τ, mark_D]
  rfl

local macro "jet_safe" : tactic =>
  `(tactic| repeat' first | apply cone_one | apply cone_two | apply cone_eight | apply cone_w | apply cone_scalar | apply cone_τ | apply cone_D | apply cone_W | apply cone_w₂ | apply cone_wτ | apply ConeSeries.add | apply ConeSeries.sub | apply ConeSeries.mul | apply ConeSeries.pow)

theorem mark_H (p e : R) (i : Fin 3) :
    f.mark (Hface p e i) = 1 + f.inverse i 2 * (2*f.center p+8*f.center e)*(1-f.eps) := by
  unfold Hface
  simp (disch := jet_safe) only [mark_mul,map_add,map_sub,mark_one,mark_two,mark_eight,
    mark_scalar,mark_τ,mark_W,mark_w₂]
  fin_cases i <;> simp [inverse,inactive,Wn,mul_assoc]

theorem mark_U (e g b : R) (i : Fin 3) :
    f.mark (Uface e g b i) = f.inverse i 2 * (2*f.center g)*(1-f.eps) +
      (f.inverse i 1-f.eps*C X)*f.center b := by
  unfold Uface
  simp (disch := jet_safe) only [mark_mul,map_add,map_sub,mark_one,mark_two,
    mark_scalar,mark_τ,mark_W,mark_w₂,mark_wτ,mark_w]
  fin_cases i <;> simp [inverse,inactive,Wn,mul_assoc]

theorem mark_diag (i j : Fin 3) :
    f.mark (diag R i j) = f.inactive i * f.inverse j 2 + f.inactive j * f.inverse i 2 := by
  unfold diag
  simp (disch := jet_safe) only [mark_mul,map_add,map_sub,mark_two,mark_D,mark_w₂,
    mark_pow,mark_w]
  simp [mul_pow]

def complement (p e g b y z ε t : A) : A :=
  ((-(2*p+8*e) + e*(y+z)) + ε*(2*p+8*e-2*b^2))*t^2 +
    ε*((-b)*(e*(y+z)+4*g))*t^3

def reduced (p e g b : R) : A⟦X⟧⟦X⟧ :=
  1 - complement (f.center p) (f.center e) (f.center g) (f.center b)
    (C (C f.y)) (C (C f.z)) f.eps (C X)

set_option maxHeartbeats 1500000 in
theorem mark_symbol (p e g b : R) :
    f.mark (symbol 0 0 0 p e g b) = f.reduced p e g b := by
  rw [symbol_face,core]
  simp (disch := repeat' first | apply cone_h | apply cone_u | apply cone_diag | apply cone_scalar | apply cone_two | apply ConeSeries.add | apply ConeSeries.mul)
    only [mark_mul,map_add,map_sub,mark_two,mark_scalar,mark_H,mark_U,mark_diag]
  simp [inactive,inverse,reduced,complement]
  ring_nf
  simp [show f.eps^3 = 0 by rw [pow_succ,eps_sq,zero_mul]]

theorem mark_log_symbol [Algebra ℚ R] [Algebra ℚ A] (p e g b : R) :
    f.mark (logOf (symbol 0 0 0 p e g b)) = logOf (f.reduced p e g b) := by
  rw [f.mark_log (cone_symbol _ _ _ _ _ _ _) (symbol_const _ _ _ _ _ _ _), mark_symbol]

end Turns.ReversalMoment.Cone.Jet
