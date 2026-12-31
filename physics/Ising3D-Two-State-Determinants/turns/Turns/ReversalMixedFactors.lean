import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two exact factorizations of the projected determinant

Here a and b are half of the forward and inverse coefficients in H.
This convention lets the determinant calculation work over an arbitrary
commutative coefficient ring with no division.
-/
namespace Turns.ReversalMixed

variable {R : Type*} [CommRing R]

def channel (x u y v : R) := x*v + y*u - 2

theorem channel_eq {x u y v : R} (hu : x*u = 1) (hv : y*v = 1) :
    (x-y)^2*u*v = channel x u y v := by
  unfold channel
  linear_combination (x*v-2*y*v)*hu + (y*u-2)*hv

def projected (x y z u v w h i j p q r d : R) :=
  p*q*r + (h-p)*q*r + (i-q)*r*p + (j-r)*p*q -
    d*(channel x u y v * r + channel y v z w * p + channel z w x u * q)

def H (h a b x u : R) := h + 2*a*x + 2*b*u
def factor₁ (f a x y z : R) := f^2+2*a*f*(x+y+z)+3*a^2*(x*y+y*z+z*x)
def factor₂ (h f b u v w : R) := 3*h-2*f+2*b*(u+v+w)

set_option maxHeartbeats 1800000 in
theorem factor_zero (f h a b x y z u v w : R)
    (hx : x*u = 1) (hy : y*v = 1) (hz : z*w = 1) :
    projected x y z u v w (H h a b x u) (H h a b y v) (H h a b z w)
      (f+3*a*x) (f+3*a*y) (f+3*a*z) (2*a*b) =
      factor₁ f a x y z * factor₂ h f b u v w := by
  unfold projected channel H factor₁ factor₂
  linear_combination -2*a*b*(3*a*(y+z)+2*f)*hx - 2*a*b*(3*a*(z+x)+2*f)*hy
    - 2*a*b*(3*a*(x+y)+2*f)*hz

theorem factor_one (f h a b x y z u v w : R)
    (hx : x*u = 1) (hy : y*v = 1) (hz : z*w = 1) :
    projected x y z u v w (H h a b x u) (H h a b y v) (H h a b z w)
      (f+3*b*u) (f+3*b*v) (f+3*b*w) (2*a*b) =
      factor₂ h f a x y z * factor₁ f b u v w := by
  have hH (t s : R) : H h a b t s = H h b a s t := by unfold H; ring
  have he (t s r q : R) : channel t s r q = channel s t q r := by unfold channel; ring
  rw [mul_comm (factor₂ ..), ← factor_zero f h b a u v w x y z
    ((mul_comm u x).trans hx) ((mul_comm v y).trans hy) ((mul_comm w z).trans hz)]
  unfold projected
  rw [he x u y v, he y v z w, he z w x u, hH x u, hH y v, hH z w,
    show 2*a*b = 2*b*a by ring]

/-- The branch conditions contain only equations over the ring. -/
def Branch (j : Bool) (k ρ p q B : R) : Prop :=
  p = (k-1)*(1-k*ρ) ∧
  2*q = (k-1)*((if j then 1 else -2)+k*ρ) ∧
  2*B = (if j then 3*k-1 else 2-3*k)

/-- The relations that collapse the positive or inverse term in F. -/
theorem Branch.relations {j : Bool} {k ρ p q B E : R} (h : Branch j k ρ p q B)
    (he : 2*E = k*(k-1)) :
    p+2*ρ*E = k-1 ∧
    2*(p+q+ρ*E) = (if j then 3*(k-1) else 0) ∧
    2*(1-B+p+q+ρ*E) = (if j then 0 else 3*k) := by
  obtain ⟨hp,hq,hB⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination hp + ρ*he
  · cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq ⊢ <;>
      linear_combination 2*hp + hq + ρ*he
  · cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq hB ⊢ <;>
      linear_combination 2*hp + hq + ρ*he - hB

/-- Splitting S into forward, constant, and inverse powers of V. -/
theorem split_S {x u : R} (hx : x*u = 1) (d : R) :
    (1+d-x-2)^2*u = x + 2*(1-d) + (1-d)^2*u := by
  linear_combination (x+2*(1-d))*hx

end Turns.ReversalMixed
