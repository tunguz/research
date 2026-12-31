import Turns.ReversalProjectionMomentsBridge

/-! # Straight normalization of the projected determinant -/
namespace Turns.Reversal.Straight.Tensor
open ProjectionMoments
noncomputable section

structure State (R : Type*) where
  ρ : R
  a : R
  p : R
  E : R
  q : R
  B : R
  ℓ : R
  T : R
  r : R
  d : R
  e : R
  c : R

structure Site (R : Type*) where
  active : Bool
  w : R
  W : R
  z : R
  u : R

variable {R : Type*} [CommRing R]

def tri (h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ : R) :=
  h₀*h₁*h₂ - h₀*u₁*u₂ - h₁*u₂*u₀ - h₂*u₀*u₁ - 2*u₀*u₁*u₂ +
    c₀₁*(h₂+u₂) + c₁₂*(h₀+u₀) + c₂₀*(h₁+u₁)

theorem tri_eq (h₀ h₁ h₂ f₀ f₁ f₂ t₀₁ t₁₂ t₂₀ a b c : R) :
    tri (a*h₀) (b*h₁) (c*h₂) (a*(f₀-h₀)) (b*(f₁-h₁)) (c*(f₂-h₂))
      (-(a*b*t₀₁)) (-(b*c*t₁₂)) (-(c*a*t₂₀)) =
      a*b*c*(f₀*f₁*f₂ + ((h₀-f₀)*f₁*f₂-t₀₁*f₂) +
        ((h₁-f₁)*f₂*f₀-t₁₂*f₀) + ((h₂-f₂)*f₀*f₁-t₂₀*f₁)) := by
  unfold tri
  ring

variable (s : State R) (i j k : Site R)

def phase := (i.w-2)^2 * i.z
def excess := (i.W*i.w-4*s.ρ)*i.z
def H := if i.active then
    (-s.T+i.w-s.ρ-(s.p+2*s.ρ*s.E)*phase i+2*s.p)*i.u
  else
    1+s.r-i.W+s.d+8*s.ρ*s.e+(s.p+2*s.ρ*s.E)*excess s i

def U := if i.active then
    -(s.B*i.w+s.ℓ+(s.q-s.ρ*s.E)*phase i-2*s.q)*i.u
  else
    s.B*i.W+s.c-4*s.ρ*s.e+(s.q-s.ρ*s.E)*excess s i

def cross := (1-s.a)^2*i.z*j.z *
  if i.active then
    if j.active then -(s.E*(i.w-j.w)^2*i.u*j.u)
    else s.e*(i.w-j.w)^2*i.u
  else if j.active then s.e*(i.w-j.w)^2*j.u
    else -(s.E*(i.W-j.W)^2)

def value :=
  tri (H s i) (H s j) (H s k) (U s i) (U s j) (U s k)
    (cross s i j) (cross s j k) (cross s k i)

def factor := if i.active then -s.T*i.u else 1

structure Ratios (Y : R) : Prop where
  recip : s.T*Y = 1
  aux : s.a*Y = s.ρ
  r : s.r = s.ρ*Y
  d : s.d = 2*s.p*Y
  e : s.e = s.E*Y
  c : s.c = (s.ℓ+2*s.q)*Y

def rawH (Y : R) := 1 + Y*(s.ρ-i.w) + Y*((s.p+2*s.ρ*s.E)*phase i-2*s.p)
def rawF (Y : R) := 1 + Y*(s.ρ-i.w) + Y*(s.B*i.w+s.ℓ) +
  Y*((s.p+s.q+s.ρ*s.E)*phase i-(2*s.p+2*s.q))
def rawPair (Y : R) := Y^2*(s.E*(1-s.a)^2*((i.w-j.w)^2*(i.z*j.z)))

variable {s i j} {Y : R}

theorem Ratios.excess_eq (h : Ratios s Y) (hw : i.W = Y*i.w)
    (hz : (1+s.a-i.w)*i.z = 1) : excess s i = Y*(phase i-4) := by
  rw [excess,phase,hw,← h.aux]
  linear_combination -4*Y*hz

theorem Ratios.h_eq (h : Ratios s Y) (hw : i.W = Y*i.w)
    (hz : (1+s.a-i.w)*i.z = 1) : H s i = factor s i * rawH s i Y := by
  unfold H factor rawH
  split
  · linear_combination i.u*(s.ρ-i.w+(s.p+2*s.ρ*s.E)*phase i-2*s.p)*h.recip
  · rw [h.excess_eq hw hz,hw,h.r,h.d,h.e]
    ring

theorem Ratios.u_eq (h : Ratios s Y) (hw : i.W = Y*i.w)
    (hz : (1+s.a-i.w)*i.z = 1) :
    U s i = factor s i * (rawF s i Y - rawH s i Y) := by
  unfold U factor rawH rawF
  split
  · linear_combination i.u*(s.B*i.w+s.ℓ+(s.q-s.ρ*s.E)*phase i-2*s.q)*h.recip
  · rw [h.excess_eq hw hz,hw,h.e,h.c]
    ring

set_option maxHeartbeats 800000 in
theorem Ratios.cross_eq (h : Ratios s Y) (hi : i.W = Y*i.w) (hj : j.W = Y*j.w) :
    cross s i j = -(factor s i * factor s j * rawPair s i j Y) := by
  rw [cross,factor,factor,rawPair,h.e,hi,hj]
  split_ifs
  · linear_combination (1-s.a)^2*i.z*j.z*s.E*(i.w-j.w)^2*i.u*j.u*(s.T*Y+1)*h.recip
  · linear_combination -((1-s.a)^2*i.z*j.z*s.E*Y*(i.w-j.w)^2*i.u)*h.recip
  · linear_combination -((1-s.a)^2*i.z*j.z*s.E*Y*(i.w-j.w)^2*j.u)*h.recip
  · ring

namespace Source
variable {A : Type*} [CommRing A]
variable (D : Input A) (φ : Phases A →+* R) (y T : R)
variable (mask : Fin 3 → Bool) (u : Fin 3 → R)

def state : State R :=
  let f := Input.Formula.scalar φ
  ⟨f D.ρ,f D.a₀,f D.p,f D.E,f D.q,f D.B,f D.ℓ,T,
   f D.ρ*y,2*f D.p*y,f D.E*y,(f D.ℓ + 2*f D.q)*y⟩

def site (a : Fin 3) : Site R :=
  ⟨mask a,φ (D.w a),y*φ (D.w a),φ (W a),u a⟩

theorem z_inverse (a : Fin 3) :
    (1+(state D φ y T).a-(site D φ y mask u a).w)*(site D φ y mask u a).z = 1 := by
  simp only [state, site, Input.w, map_sub, Input.Formula.scalar_const, map_add, map_one,
    sub_sub_cancel]
  exact Input.Formula.inverse φ a

/-- This equality concerns the actual projected quotient. The inverse of
1-V may be left as a formal multiplier. No division occurs in the proof. -/
theorem normalize (hM : D.M = 1) (hT : T*y = 1)
    (ha : Input.Formula.scalar φ D.a₀ * y = Input.Formula.scalar φ D.ρ) :
    let s := state D φ y T
    let a := site D φ y mask u
    value s (a 0) (a 1) (a 2) =
      factor s (a 0) * factor s (a 1) * factor s (a 2) *
        Input.Formula.value D φ y 1 := by
  intro s a
  have h : Ratios s y := ⟨hT,ha,rfl,rfl,rfl,rfl⟩
  have hz := z_inverse D φ y T mask u
  have hw (j : Fin 3) : (a j).W = y*(a j).w := rfl
  have hH (j : Fin 3) : rawH s (a j) y = Input.Formula.H D φ y 1 j := by
    simp only [rawH, phase, s, a, state, site, Input.Formula.H, Input.Formula.L, hM,
      Input.S, map_sub, map_mul, map_pow, Input.Formula.scalar_const, map_add, map_ofNat,
      map_one, mul_one, one_mul, one_pow]
  have hF (j : Fin 3) : rawF s (a j) y = Input.Formula.F D φ y 1 j := by
    simp only [rawF,phase,s,a,state,site,Input.Formula.F,Input.Formula.L,hM,
      Input.S,map_sub,map_mul,map_pow,Input.Formula.scalar_const,map_add,map_ofNat,
      map_one,mul_one,one_mul,one_pow]
  have hP (j k : Fin 3) : rawPair s (a j) (a k) y = Input.Formula.pairTerm D φ y 1 j k := by
    simp only [rawPair,s,a,state,site,Input.Formula.pairTerm,Input.pair,
      map_sub,map_mul,map_pow,Input.Formula.scalar_const,map_one,mul_one]
  rw [value,h.h_eq (hw 0) (hz 0),h.h_eq (hw 1) (hz 1),h.h_eq (hw 2) (hz 2),
    h.u_eq (hw 0) (hz 0),h.u_eq (hw 1) (hz 1),h.u_eq (hw 2) (hz 2),
    h.cross_eq (hw 0) (hw 1),h.cross_eq (hw 1) (hw 2),h.cross_eq (hw 2) (hw 0),tri_eq]
  simp only [hH,hF,hP,Input.Formula.value,Input.Formula.delta]

end Source
end
end Turns.Reversal.Straight.Tensor

