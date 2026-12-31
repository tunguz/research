import Turns.ReversalMomentAxisFace

/-!
# Restriction of the actual normalized log to the two-axis face
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor

variable {R A : Type*} [CommRing R] [CommRing A]

def Hface (p e : R) (i : Fin 3) : S R := 1 + (w^2*invD i) *
  ((2*scalar p+8*scalar e)*(1-τ)+(scalar p+2*scalar e)*Wn τ (D i))

def Uface (e g b : R) (i : Fin 3) : S R :=
  (w^2*invD i)*(2*scalar g*(1-τ)-scalar e*Wn τ (D i)) +
    (w*τ*invD i-w)*scalar b

def diag (R : Type*) [CommRing R] (i j : Fin 3) : S R :=
  D i*(w^2*invD j) + D j*(w^2*invD i) - 2*w^2

theorem Hface_eq (p e : R) (i : Fin 3) :
    Hn 0 0 (w^2*scalar p) (w^2*scalar e) τ (D i) * invD i = Hface p e i := by
  simp only [Hn, Hface, Dx, sub_zero, one_pow,
      zero_mul, mul_zero, add_zero]
  linear_combination invD_D (R:=R) i

theorem Uface_eq (e g b : R) (i : Fin 3) :
    Un 0 0 0 (w^2*scalar e) (2*(w^2*scalar g)) (w*scalar b) τ (D i) * invD i =
      Uface e g b i := by
  simp only [Un, Uface, Dx, sub_zero, one_pow,
      zero_mul, mul_zero, add_zero]
  linear_combination -(w*scalar b)*(invD_D (R:=R) i)

theorem diag_eq (R : Type*) [CommRing R] (i j : Fin 3) :
    (w:S R)^2*(D i-D j)^2*invD i*invD j = diag R i j := by
  unfold diag
  linear_combination
    (w^2 * (D i*invD j - 2*D j*invD j)) * (invD_D (R:=R) i) +
    (w^2 * (D j*invD i - 2)) * (invD_D (R:=R) j)

theorem symbol_face (p e g b : R) :
    symbol 0 0 0 p e g b = core (Hface p e) (Uface e g b) -
      scalar e * (diag R 0 1 * (Hface p e 2 + Uface e g b 2) +
        diag R 1 2 * (Hface p e 0 + Uface e g b 0) +
        diag R 2 0 * (Hface p e 1 + Uface e g b 1)) := by
  have hz : scalar (0:R) = 0 := by simp [scalar]
  have hd : Δ (0:S R) 0 τ = 1 := by simp [Δ]
  unfold symbol numerator core
  simp only [hz,hd,← Hface_eq,← Uface_eq,← diag_eq]
  ring

namespace Face
variable (f : Face R A)

def center (p : R) : A⟦X⟧⟦X⟧ := C (C (f.ι p)) * X

def inverse (i : Fin 3) (d : ℕ) : A⟦X⟧⟦X⟧ :=
  C (C (![f.x, f.y, 0] i) * X^d)

def inactive (i : Fin 3) : A⟦X⟧⟦X⟧ := C (C (![0,0,f.z] i))

theorem mark_scalar (a : R) : f.mark (scalar a) = f.center a := by
  rw [scalar, f.mark_mul (cone_C (good_single 0 _ (by decide))) cone_X, mark_X,
    mark_C, eval_zero]
  rfl

theorem mark_w : f.mark w = 0 := by
  simp [w,v,eval_single,slope]

theorem mark_τ : f.mark τ = 0 := by
  simp [τ,v,eval_single,slope]

theorem mark_w₂ (i : Fin 3) : f.mark (w^2*invD i) = f.inverse i 2 := by
  rw [sq,w,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,slope,axis,inverse]

theorem mark_wτ (i : Fin 3) : f.mark (w*τ*invD i) = f.inverse i 1 := by
  rw [w,τ,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,slope,axis,inverse]

theorem mark_D (i : Fin 3) : f.mark (D i) = f.inactive i := by
  fin_cases i <;> norm_num [D,v,eval_single,slope,axis,inactive]

theorem mark_two : f.mark 2 = 2 := by
  rw [show (2:S R) = 1+1 by ring, map_add, mark_one]
  ring

theorem mark_eight : f.mark 8 = 8 := by
  rw [show (8:S R) = 2*(2*2) by ring, f.mark_mul cone_two (cone_two.mul cone_two),
    f.mark_mul cone_two cone_two, mark_two]
  ring

theorem cone_W (i : Fin 3) : ConeSeries (Wn τ (D i) : S R) :=
  ((cone_τ.pow 2).sub ((cone_two.mul (cone_two.sub cone_τ)).mul (cone_D i))).add
    ((cone_D i).pow 2)

theorem mark_W (i : Fin 3) : f.mark (Wn τ (D i)) = Wn 0 (f.inactive i) := by
  rw [Wn, map_add, map_sub, f.mark_pow cone_τ, f.mark_pow (cone_D i),
    f.mark_mul (cone_two.mul (cone_two.sub cone_τ)) (cone_D i),
    f.mark_mul cone_two (cone_two.sub cone_τ), map_sub, mark_two, mark_τ, mark_D]
  rfl

local macro "face_safe" : tactic =>
  `(tactic| repeat' first | apply cone_one | apply cone_two | apply cone_eight | apply cone_w | apply cone_scalar | apply cone_τ | apply cone_D | apply cone_W | apply cone_w₂ | apply cone_wτ | apply ConeSeries.add | apply ConeSeries.sub | apply ConeSeries.mul | apply ConeSeries.pow)

theorem mark_H (p e : R) (i : Fin 3) :
    f.mark (Hface p e i) = 1 + f.inverse i 2 * (2*f.center p+8*f.center e) := by
  unfold Hface
  simp (disch := face_safe) only [mark_mul,map_add,map_sub,mark_one,mark_two,mark_eight,
    mark_scalar,mark_τ,mark_W,mark_w₂]
  fin_cases i <;> simp [inverse,inactive,Wn]

theorem mark_U (e g b : R) (i : Fin 3) :
    f.mark (Uface e g b i) = f.inverse i 2 * (2*f.center g) + f.inverse i 1 * f.center b := by
  unfold Uface
  simp (disch := face_safe) only [mark_mul,map_add,map_sub,mark_one,mark_two,
    mark_scalar,mark_τ,mark_W,mark_w₂,mark_wτ,mark_w]
  fin_cases i <;> simp [inverse,inactive,Wn]

theorem mark_diag (i j : Fin 3) :
    f.mark (diag R i j) = f.inactive i * f.inverse j 2 + f.inactive j * f.inverse i 2 := by
  unfold diag
  simp (disch := face_safe) only [mark_mul,map_add,map_sub,mark_two,mark_D,mark_w₂,
    mark_pow,mark_w]
  simp

theorem cone_h (p e : R) (i : Fin 3) : ConeSeries (Hface p e i) := by
  have hz : scalar (0:R) = 0 := by simp [scalar]
  have h := cone_Hn 0 0 p e i
  rwa [hz,Hface_eq] at h

theorem cone_u (e g b : R) (i : Fin 3) : ConeSeries (Uface e g b i) := by
  have hz : scalar (0:R) = 0 := by simp [scalar]
  have h := cone_Un 0 0 0 e g b i
  rwa [hz,Uface_eq] at h

theorem cone_diag (i j : Fin 3) : ConeSeries (diag R i j) := by
  rw [← diag_eq]
  exact cone_pair i j

def reduced (p e g b : R) : A⟦X⟧⟦X⟧ :=
  let t := C (X : A⟦X⟧)
  LastPole.bare (C (C f.x)) (C (C f.y))
    ((2*f.center p+8*f.center e)*t^2) (2*f.center g*t^2+f.center b*t)
    (f.center e*C (C f.z)*t^2)

set_option maxHeartbeats 1500000 in
theorem mark_symbol (p e g b : R) :
    f.mark (symbol 0 0 0 p e g b) = f.reduced p e g b := by
  rw [symbol_face,core]
  simp (disch := repeat' first | apply cone_h | apply cone_u | apply cone_diag | apply cone_scalar | apply cone_two | apply ConeSeries.add | apply ConeSeries.mul)
    only [mark_mul,map_add,map_sub,mark_two,mark_scalar,mark_H,mark_U,mark_diag]
  simp [inactive,inverse,reduced,LastPole.bare]
  ring

theorem mark_log_symbol [Algebra ℚ R] [Algebra ℚ A] (p e g b : R) :
    f.mark (logOf (symbol 0 0 0 p e g b)) = logOf (f.reduced p e g b) := by
  rw [f.mark_log (cone_symbol _ _ _ _ _ _ _) (symbol_const _ _ _ _ _ _ _), mark_symbol]

end Face
end Turns.ReversalMoment.Cone
