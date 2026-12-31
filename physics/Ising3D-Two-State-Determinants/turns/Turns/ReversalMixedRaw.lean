import Turns.ReversalMixedImplicit
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Removing the ρ-zero slice of the remaining principal coefficient

P-2 is the outer variable, Q-1 the middle variable and B-1 the
inner variable. Before any implicit substitution we retain the first
two coefficients at ρ=0 and their differences divided by ρ.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial
variable {R S k : Type*} [CommRing R] [CommRing S] [Field k]

/-- The first two principal coefficients at ρ=0 are l₁,l₂.
At the chosen ρ they are l₁+ρu and l₂+ρv. The axis solution
for P-2 is a, and d is four times the moving principal coefficient. -/
structure Raw (R : Type*) [CommRing R] where
  l₁ : Tri R
  l₂ : Tri R
  u : Tri R
  v : Tri R
  d : Tri R
  a : R[X][X]

def const (r : R) : Tri R := C (C (C r))
def Raw.first (w : Raw R) (ρ : R) := w.l₁ + const ρ * w.u
def Raw.second (w : Raw R) (ρ : R) := w.l₂ + const ρ * w.v

def Raw.system (w : Raw R) (ρ : R) : System R where
  f := C X + w.d - w.first ρ
  g := X - w.first ρ
  h := slope w.l₁ w.a * w.v - slope w.l₂ w.a * w.u

def subst (x y z : R) : Tri R →+* R :=
  (evalRingHom y).comp ((mapRingHom (evalRingHom x)).comp
    (mapRingHom (mapRingHom (evalRingHom z))))

theorem subst_apply (x y z : R) (f : Tri R) :
    subst x y z f = value (atZ f z) x y := (value_swap ..).symm

theorem subst_X (x y z : R) : subst x y z X = y := by
  simp [subst]

theorem subst_CX (x y z : R) : subst x y z (C X) = x := by
  simp [subst]

theorem subst_const (x y z a : R) : subst x y z (const a) = a := by
  simp [subst,const]

theorem slope_mul (f : R[X]) (a : R) : (X-C a)*slope f a = f-C (f.eval a) := by
  have he := modByMonic_add_div f (X-C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at he
  rw [slope]
  linear_combination he

theorem Raw.cross (w : Raw R) (ρ : R) :
    const ρ * (w.system ρ).h =
    slope w.l₁ w.a * (w.second ρ - C (w.l₂.eval w.a)) -
    slope w.l₂ w.a * (w.first ρ - C (w.l₁.eval w.a)) := by
  simp only [Raw.system,Raw.first,Raw.second]
  linear_combination slope w.l₁ w.a * (slope_mul w.l₂ w.a) -
    slope w.l₂ w.a * (slope_mul w.l₁ w.a)

structure Zeros (w : Raw R) (I : Ideal R) (ρ x y z : R) : Prop where
  l₁ : subst x y z (w.first ρ) ∈ I
  l₂ : subst x y z (w.second ρ) ∈ I
  d : subst x y z w.d ∈ I
  p₀ : subst x y z (C (w.l₁.eval w.a)) ∈ I
  q₀ : subst x y z (C (w.l₂.eval w.a)) ∈ I

theorem Zeros.point {w : Raw R} {I : Ideal R} {ρ x y z : R}
    (h : Zeros w I ρ x y z) : Point (w.system ρ) I ρ x y z := by
  constructor
  · rw [← subst_apply,Raw.system,map_sub,map_add,subst_CX,
      show ∀ a b : R, x+a-b-x=a-b by intros; ring]
    exact I.sub_mem h.d h.l₁
  · rw [← subst_apply,Raw.system,map_sub,subst_X,sub_right_comm,sub_self,zero_sub]
    exact I.neg_mem h.l₁
  · rw [← subst_apply,← subst_const x y z ρ,← map_mul,subst_const,w.cross]
    simp only [map_sub,map_mul]
    exact I.sub_mem (I.mul_mem_left _ (I.sub_mem h.l₂ h.q₀))
      (I.mul_mem_left _ (I.sub_mem h.l₁ h.p₀))


def red (φ : R →+* k) : Tri R →+* Tri k :=
  mapRingHom (mapRingHom (mapRingHom φ))

def pin (φ : R →+* k) : Tri R →+* k[X][X] :=
  (mapRingHom (mapRingHom (evalRingHom 0))).comp (red φ)

lemma red_const (φ : R →+* k) {ρ : R} (hρ : φ ρ = 0) : red φ (const ρ) = 0 := by
  simp [red,const,hρ]

lemma pin_dx (φ : R →+* k) (f : Tri R) :
    dx (pin φ f) = φ ((dx f).coeff 0) := by
  simp only [pin,red,dx,RingHom.comp_apply,coe_mapRingHom,coeff_map,coe_evalRingHom,
    ← coeff_zero_eq_eval_zero]

lemma pin_dy (φ : R →+* k) (f : Tri R) :
    dy (pin φ f) = φ ((dy f).coeff 0) := by
  simp only [pin,red,dy,RingHom.comp_apply,coe_mapRingHom,coeff_map,coe_evalRingHom,
    ← coeff_zero_eq_eval_zero]

lemma red_value (φ : R →+* k) (f : Tri R) :
    (value f seed 0).map φ = value (red φ f) seed 0 := by
  have h := value_map (mapRingHom φ) f seed 0
  simp only [coe_mapRingHom,seed,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.map_pow,Polynomial.map_zero,Polynomial.map_ofNat] at h
  exact h

lemma red_slope (φ : R →+* k) (f : Tri R) (a : R[X][X]) :
    red φ (slope f a) = slope (red φ f) (a.map (mapRingHom φ)) := by
  simp only [red,slope,coe_mapRingHom,map_divByMonic _ (monic_X_sub_C _),
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

lemma slope_X [IsDomain R] (a : R) : slope X a = 1 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero a)
  rw [slope_mul,eval_X,mul_one]

end Turns.ReversalMixed.Implicit
