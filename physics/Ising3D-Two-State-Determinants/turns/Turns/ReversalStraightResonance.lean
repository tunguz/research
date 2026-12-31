import Turns.ReversalStraightInactive

/-!
# The second straight tensor at ρ = 0

The map killing ρ is applied *after* normalization. In particular the
mixed crossed entries still have a contribution from e. The inactive
coordinates below are the straight factors L, and the active coordinates
are the reciprocals of the phases, before taking differences.
-/
noncomputable section
namespace Turns.Reversal.Straight.Tensor.Resonance
variable {A R : Type*} [CommRing A] [CommRing R]

inductive Axis (R : Type*) where
  | pass (L : R)
  | act (z : R)

def ray (i : Axis R) : R :=
  match i with
  | .pass L => L
  | .act _ => 1

def jump (i : Axis R) : R :=
  match i with
  | .pass _ => 0
  | .act z => z-1

def h (x D : R) (i : Axis R) : R :=
  match i with
  | .pass L => L+D*x
  | .act _ => 1

def u (x V B q : R) (i : Axis R) : R :=
  match i with
  | .pass L => B*(1-x-L)+V*x
  | .act z => -B-q*(z-1)

def c (x e : R) (i j : Axis R) : R :=
  match i,j with
  | .pass _,.act z | .act z,.pass _ => e*x*(z-1)
  | _,_ => 0

def det (x D e V B q : R) (i j k : Axis R) :=
  tri (h x D i) (h x D j) (h x D k)
    (u x V B q i) (u x V B q j) (u x V B q k)
    (c x e i j) (c x e j k) (c x e k i)

def axis (x : A) (f : A →+* R) (i : Site A) : Axis R :=
  if i.active then .act (f i.z) else .pass (f (Second.L x i))

/-- All relations are in the chart where T and a are generator
expressions in ρ and x⁻¹. The generator Y itself is absent. -/
structure Frozen (s : State A) (x t D e V : A) (f : A →+* R) : Prop where
  chart : Second s x t D e V
  rho : f s.ρ = 0
  p : f s.p = 0
  ell : f s.ℓ = -2*f s.q

namespace Frozen
variable {s : State A} {x t D e V : A} {f : A →+* R} {i j k : Site A}

theorem of_second [IsDomain R] [CharZero R] (hs : Second s x t D e V)
    (hr : f s.ρ = 0) (hp : 2*s.p = s.ρ*(D-8*s.E))
    (hℓ : s.ℓ+2*s.q = s.ρ*(V-2*s.B+4*s.E)) : Frozen s x t D e V f := by
  refine ⟨hs, hr, ?_, ?_⟩
  · have hh := congrArg f hp
    rw [map_mul,map_ofNat,map_mul,hr,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  · have hh := congrArg f hℓ
    rw [map_add,map_mul,map_ofNat,map_mul,hr,zero_mul] at hh
    linear_combination hh

variable (hf : Frozen s x t D e V f)
include hf

theorem a : f s.a = 0 := by rw [hf.chart.a,map_mul,map_pow,hf.rho]; simp
theorem T : f s.T = 0 := by rw [hf.chart.T,map_mul,hf.rho,zero_mul]
theorem E : f s.E = 0 := by rw [hf.chart.E,map_mul,hf.rho,zero_mul]

theorem passive (hi : Valid s i) (ha : i.active = false) :
    f i.w = 0 ∧ f i.z = 1 := by
  have hw : f i.w = 0 := by rw [hi.rest ha,map_mul,hf.T,zero_mul]
  have hz := congrArg f hi.z
  rw [map_mul,map_sub,map_add,map_one,hf.a,hw,add_zero,sub_zero,one_mul] at hz
  exact ⟨hw,hz⟩

theorem active (hi : Valid s i) (ha : i.active = true) :
    f i.w * f i.u = 1 ∧ f i.w * f i.z = f i.z - 1 := by
  have hu := congrArg f (hi.act ha)
  rw [map_mul,map_sub,hf.a,sub_zero,map_one] at hu
  have hz := congrArg f hi.z
  rw [map_mul,map_sub,map_add,map_one,hf.a,add_zero] at hz
  exact ⟨hu,by linear_combination -hz⟩

theorem h_eq (hi : Valid s i) : f (H s i) = h (f x) (f D) (axis x f i) := by
  cases ha : i.active
  · simp [hf.chart.h_eq hi ha,axis,ha,h,hf.rho]
  · simp [H,axis,ha,h,hf.rho,hf.p,hf.T,(hf.active hi ha).1]

omit hf in
private theorem active_u {w z v : R} (B q : R) (hw : w*v = 1) (hz : w*z = z-1) :
    -(B*w + -2*q + q*((w-2)^2*z) - 2*q)*v = -B-q*(z-1) := by
  have hphase : (w-2)^2*z-4 = w*(z-1) := by linear_combination (w-4)*hz
  linear_combination -(B+q*(z-1))*hw - q*v*hphase

theorem u_eq (hi : Valid s i) :
    f (U s i) = u (f x) (f V) (f s.B) (f s.q) (axis x f i) := by
  cases ha : i.active
  · simp [hf.chart.u_eq hi ha,axis,ha,u,hf.rho]
  · obtain ⟨hw,hz⟩ := hf.active hi ha
    simpa [map_ofNat,U,phase,axis,ha,u,hf.rho,hf.ell] using active_u (f s.B) (f s.q) hw hz

omit hf in
private theorem active_c {w z v : R} (E : R) (hw : w*v = 1) (hz : w*z = z-1) :
    z * (E*w^2*v) = E*(z-1) := by
  rw [← hz,sq]
  linear_combination z*E*w*hw

theorem c_eq (hi : Valid s i) (hj : Valid s j) :
    f (cross s i j) = c (f x) (f e) (axis x f i) (axis x f j) := by
  cases ha : i.active <;> cases hb : j.active
  · simp [cross,axis,c,ha,hb,hf.E]
  · obtain ⟨hw,hz⟩ := hf.passive hi ha
    obtain ⟨hu,he⟩ := hf.active hj hb
    simpa [cross,axis,c,ha,hb,hf.a,hw,hz,hf.chart.e'] using active_c (f e*f x) hu he
  · obtain ⟨hw,hz⟩ := hf.passive hj hb
    obtain ⟨hu,he⟩ := hf.active hi ha
    simpa [cross,axis,c,ha,hb,hf.a,hw,hz,hf.chart.e'] using active_c (f e*f x) hu he
  · simp [cross,axis,c,ha,hb,hf.E]

theorem det_eq (hi : Valid s i) (hj : Valid s j) (hk : Valid s k) :
    f (value s i j k) =
      det (f x) (f D) (f e) (f V) (f s.B) (f s.q)
        (axis x f i) (axis x f j) (axis x f k) := by
  simp only [value,tri,det,map_add,map_mul,map_sub,map_ofNat,hf.h_eq hi,hf.h_eq hj,
    hf.h_eq hk,hf.u_eq hi,hf.u_eq hj,hf.u_eq hk,hf.c_eq hi hj,hf.c_eq hj hk,hf.c_eq hk hi]

end Frozen
end Turns.Reversal.Straight.Tensor.Resonance
