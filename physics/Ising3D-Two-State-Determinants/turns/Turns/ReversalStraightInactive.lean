import Turns.ReversalStraightTensorFace
import Turns.ReversalStraightScale

/-!
# Normalization of the inactive axes on the second straight chart

The identities are polynomial after adjoining an inverse of x. In particular
the substitution never needs to invert ρ. This permits their use both before
and after passage to the residue ring.
-/
noncomputable section
namespace Turns.Reversal.Straight.Tensor

variable {R : Type*} [CommRing R]

/-- The chart `x = ρ Y`, with `t = x⁻¹`. The scalar V is not the phase Vᵢ. -/
structure Second (s : State R) (x t D e V : R) : Prop where
  inv : x*t = 1
  a : s.a = s.ρ^2*t
  T : s.T = s.ρ*t
  r : s.r = x
  d : s.d = (D-8*s.E)*x
  e' : s.e = e*x
  c : s.c = (V-2*s.B+4*s.E)*x
  E : s.E = s.ρ*e

namespace Second

variable {s : State R} {x t D e V y : R} {i j : Site R}

/-- Derive the new chart directly from the first one. -/
theorem of_ratios (h : Ratios s y) (hx : s.ρ*y = x) (ht : x*t = 1)
    (hp : 2*s.p = s.ρ*(D-8*s.E)) (he : s.E = s.ρ*e)
    (hv : s.ℓ+2*s.q = s.ρ*(V-2*s.B+4*s.E)) : Second s x t D e V := by
  have hrt : s.ρ*y*t = 1 := by rw [hx,ht]
  refine ⟨ht,?_,?_,h.r.trans hx,?_,?_,?_,he⟩
  · linear_combination s.ρ*t*h.aux - s.a*hrt
  · linear_combination s.ρ*t*h.recip - s.T*hrt
  · rw [h.d,hp,←hx]
    ring
  · rw [h.e,he,←hx]
    ring
  · rw [h.c,hv,←hx]
    ring

/-- Connection with the valued point in the strict chart. -/
theorem of_next {F : Type*} [NormedField F] {s : State F} {y x t : F}
    (h : Ratios s y) (hx : s.ρ*y = x) (ht : x*t = 1) :
    let v := First.nextScale ![s.p,s.E,s.ℓ+2*s.q,s.B,s.q,s.ρ]
    Second s x t (v 0) (v 1) (v 2) := by
  have hr : s.ρ ≠ 0 := by
    intro hz
    rw [←hx,hz,zero_mul,zero_mul] at ht
    exact zero_ne_one ht
  apply of_ratios h hx ht
  · change 2*s.p = s.ρ*(2*s.p/s.ρ+8*s.E-8*s.E)
    field_simp
    ring
  · change s.E = s.ρ*(s.E/s.ρ)
    field_simp
  · change s.ℓ+2*s.q = s.ρ*((s.ℓ+2*s.q)/s.ρ+2*s.B-4*s.E-2*s.B+4*s.E)
    field_simp
    ring

def L (x : R) (i : Site R) : R := 1+x-i.W
def phaseV (ρ t : R) (i : Site R) : R := 1+ρ^2*t-ρ*i.W*t
def K (x t : R) (i : Site R) : R := (i.W^2-4*x)*t*i.z

theorem v_inverse (h : Second s x t D e V) (hi : Valid s i) (ha : i.active = false) :
    phaseV s.ρ t i * i.z = 1 := by
  have hz := hi.z
  rw [hi.rest ha,h.T,h.a] at hz
  unfold phaseV
  linear_combination hz

theorem k_eq (h : Second s x t D e V) (hi : Valid s i) (ha : i.active = false) :
    x*phaseV s.ρ t i*K x t i = (1-x)^2-2*(1+x)*L x i + L x i^2 := by
  calc
    _ = (i.W^2-4*x)*(x*t)*(phaseV s.ρ t i*i.z) := by unfold K; ring
    _ = _ := by rw [h.inv,h.v_inverse hi ha]; unfold L; ring

theorem excess_eq (h : Second s x t D e V) (hi : Valid s i) (ha : i.active = false) :
    excess s i = s.ρ*K x t i := by
  rw [excess,hi.rest ha,h.T,K]
  linear_combination 4*s.ρ*i.z*h.inv

theorem h_eq (h : Second s x t D e V) (hi : Valid s i) (ha : i.active = false) :
    H s i = L x i+D*x+s.ρ*(s.p+2*s.ρ*s.E)*K x t i := by
  simp only [H,ha,Bool.false_eq_true,↓reduceIte,h.r,h.d,h.e',h.excess_eq hi ha,h.E,L]
  ring

theorem u_eq (h : Second s x t D e V) (hi : Valid s i) (ha : i.active = false) :
    U s i = s.B*(1-x-L x i)+V*x+s.ρ*(s.q-s.ρ*s.E)*K x t i := by
  simp only [U,ha,Bool.false_eq_true,↓reduceIte,h.c,h.e',h.excess_eq hi ha,h.E,L]
  ring

theorem cross_eq (h : Second s x t D e V) (ha : i.active = false) (hb : j.active = false) :
    cross s i j = -(s.ρ*e*(1-s.a)^2*(L x i-L x j)^2*i.z*j.z) := by
  simp only [cross,ha,hb,Bool.false_eq_true,↓reduceIte,h.E,L]
  ring

theorem cross_div (h : Second s x t D e V) (hi : Valid s i) (hj : Valid s j)
    (ha : i.active = false) (hb : j.active = false) :
    phaseV s.ρ t i*phaseV s.ρ t j*cross s i j =
      -(s.ρ*e*(1-s.a)^2*(L x i-L x j)^2) := by
  rw [h.cross_eq ha hb]
  calc
    _ = -(s.ρ*e*(1-s.a)^2*(L x i-L x j)^2)*
        (phaseV s.ρ t i*i.z)*(phaseV s.ρ t j*j.z) := by ring
    _ = _ := by rw [h.v_inverse hi ha,h.v_inverse hj hb,mul_one,mul_one]

end Second
end Turns.Reversal.Straight.Tensor

namespace Turns.Reversal.Straight.Tensor.Second

open PowerSeries
variable {R : Type*} [CommRing R]

/-- nth coefficient in ρ of the reciprocal of the inactive phase.
This recursion works over the original coefficient ring and contains
neither a pole at L = 0 nor any additional scalar denominator. -/
def denominatorCoeffs (x t : R) : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.C t*(Polynomial.C (1+x)-Polynomial.X)
  | n+2 => Polynomial.C t *
      ((Polynomial.C (1+x)-Polynomial.X)*denominatorCoeffs x t (n+1) -
        denominatorCoeffs x t n)

private theorem coeff_X_mul_zero (p : R⟦X⟧) : coeff 0 (X*p) = 0 := by
  rw [← pow_one X,coeff_X_pow_mul']
  simp

private theorem coeff_X_mul (p : R⟦X⟧) (n : ℕ) : coeff (n+1) (X*p) = coeff n p := by
  rw [← pow_one X,coeff_X_pow_mul]

/-- Recover the entire reciprocal at the formal variable X = ρ. -/
theorem denominator_series (x t w : R) :
    (1+X^2*C t-X*C (w*t))*
      PowerSeries.mk (fun n => (denominatorCoeffs x t n).eval (1+x-w)) = 1 := by
  ext n
  rw [sub_mul,add_mul,one_mul,mul_assoc,mul_assoc,map_sub,map_add]
  match n with
  | 0 =>
    rw [coeff_X_pow_mul',coeff_X_mul_zero,coeff_mk]
    simp [denominatorCoeffs]
  | 1 =>
    rw [coeff_X_pow_mul',coeff_X_mul,coeff_C_mul,coeff_mk,coeff_mk]
    simp [denominatorCoeffs]
    ring
  | n+2 =>
    rw [coeff_X_pow_mul,coeff_X_mul,coeff_C_mul,coeff_C_mul,coeff_mk,coeff_mk,coeff_mk]
    rw [denominatorCoeffs]
    simp
    ring

theorem coeff_reciprocal {x t w : R} {z : R⟦X⟧}
    (hz : (1+X^2*C t-X*C (w*t))*z = 1) (n : ℕ) :
    coeff n z = (denominatorCoeffs x t n).eval (1+x-w) := by
  have he := left_inv_eq_right_inv ((mul_comm _ z).symm.trans hz) (denominator_series x t w)
  rw [he,coeff_mk]

def kPoly (x t : R) (n : ℕ) : Polynomial R :=
  Polynomial.C t*(Polynomial.C ((1-x)^2) -
    Polynomial.C (2*(1+x))*Polynomial.X + Polynomial.X^2)*denominatorCoeffs x t n

theorem coeff_kPoly {x t w : R} {z : R⟦X⟧}
    (hz : (1+X^2*C t-X*C (w*t))*z = 1) (n : ℕ) :
    coeff n (C ((w^2-4*x)*t)*z) = (kPoly x t n).eval (1+x-w) := by
  rw [coeff_C_mul,coeff_reciprocal (x:=x) hz,kPoly]
  simp
  ring

end Turns.Reversal.Straight.Tensor.Second
