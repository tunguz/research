import Turns.ReversalStraightTensor

/-! # Specialization at infinity of the normalized tensor

Only the small generators are annihilated. The reciprocal variable
T=1/Y, normalized coordinates and site coordinates occur independently
in the polynomial model. In particular Y is absent from the source of
the specializing homomorphism.
-/
noncomputable section
namespace Turns.Reversal.Straight.Tensor

variable {A R : Type*} [CommRing A] [CommRing R]

structure Mask (R : Type*) where
  active : Bool
  wave : R
  t : R

def topH (r d : R) (i : Mask R) := if i.active then 1 else 1+r-i.wave+d
def topU (c : R) (i : Mask R) := if i.active then 0 else c
def topCross (e : R) (i j : Mask R) :=
  if i.active then
    if j.active then 0 else e*(i.t-1)
  else if j.active then e*(j.t-1) else 0

def top (r d e c : R) (i j k : Mask R) :=
  tri (topH r d i) (topH r d j) (topH r d k) (topU c i) (topU c j) (topU c k)
    (topCross e i j) (topCross e j k) (topCross e k i)

def passive (wave : R) : Mask R := ⟨false,wave,0⟩
def active (t : R) : Mask R := ⟨true,0,t⟩

structure Specialize (s : State A) (f : A →+* R) : Prop where
  hρ : f s.ρ = 0
  ha : f s.a = 0
  hp : f s.p = 0
  hE : f s.E = 0
  hq : f s.q = 0
  hB : f s.B = 0
  hℓ : f s.ℓ = 0
  hT : f s.T = 0

structure Valid (s : State A) (i : Site A) : Prop where
  z : (1+s.a-i.w)*i.z = 1
  act : i.active = true → (i.w-s.a)*i.u = 1
  rest : i.active = false → i.w = s.T*i.W

def mask (f : A →+* R) (i : Site A) : Mask R :=
  if i.active then active (f i.z) else passive (f i.W)

variable {s : State A} {f : A →+* R} {i j k : Site A}

open ProjectionMoments in
theorem Source.valid {B : Type*} [CommRing B] (D : Input B) (φ : Phases B →+* A)
    (y T : A) (m : Fin 3 → Bool) (u : Fin 3 → A) (a : Fin 3)
    (hT : T*y = 1) (hu : m a = true → (1-φ (V a))*u a = 1) :
    Valid (Source.state D φ y T) (Source.site D φ y m u a) := by
  refine ⟨Source.z_inverse D φ y T m u a,?_,?_⟩
  · intro hm
    have hw : φ (D.w a) - Input.Formula.scalar φ D.a₀ = 1-φ (V a) := by
      simp only [Input.w,map_sub,Input.Formula.scalar_const,map_add,map_one]
      ring
    change (φ (D.w a) - Input.Formula.scalar φ D.a₀)*u a = _
    rw [hw, hu hm]
  · intro _
    change φ (D.w a) = T*(y*φ (D.w a))
    rw [← mul_assoc,hT,one_mul]

theorem Specialize.rest (h : Specialize s f) (hi : Valid s i) (ha : i.active = false) :
    f i.w = 0 ∧ f i.z = 1 := by
  have hw : f i.w = 0 := by rw [hi.rest ha,map_mul,h.hT,zero_mul]
  have hz := congrArg f hi.z
  rw [map_mul,map_sub,map_add,map_one,h.ha,hw,add_zero,sub_zero,one_mul] at hz
  exact ⟨hw,hz⟩

theorem Specialize.act (h : Specialize s f) (hi : Valid s i) (ha : i.active = true) :
    f i.w * f i.u = 1 ∧ f i.w * f i.z = f i.z - 1 := by
  have hu := congrArg f (hi.act ha)
  rw [map_mul,map_sub,h.ha,sub_zero,map_one] at hu
  have hz := congrArg f hi.z
  rw [map_mul,map_sub,map_add,map_one,h.ha,add_zero] at hz
  exact ⟨hu,by linear_combination -hz⟩

theorem Specialize.h_eq (h : Specialize s f) (hi : Valid s i) :
    f (H s i) = topH (f s.r) (f s.d) (mask f i) := by
  cases ha : i.active
  · simp [H,topH,mask,ha,passive,h.hρ,h.hp,h.hE]
  · simp [H,topH,mask,ha,active,h.hρ,h.hp,h.hE,h.hT,(h.act hi ha).1]

theorem Specialize.u_eq (h : Specialize s f) (i : Site A) :
    f (U s i) = topU (f s.c) (mask f i) := by
  cases ha : i.active <;>
    simp [U,topU,mask,ha,passive,active,h.hρ,h.hq,h.hB,h.hℓ]

private theorem one_active {w z u : R} (e : R) (h : w*u = 1) (g : w*z = z-1) :
    z * (e*w^2*u) = e*(z-1) := by
  rw [← g, sq]
  linear_combination z*e*w*h

theorem Specialize.cross_eq (h : Specialize s f) (hi : Valid s i) (hj : Valid s j) :
    f (cross s i j) = topCross (f s.e) (mask f i) (mask f j) := by
  cases ha : i.active <;> cases hb : j.active
  · simp [cross,mask,passive,topCross,ha,hb,h.hE]
  · obtain ⟨hw,hz⟩ := h.rest hi ha
    obtain ⟨hu,he⟩ := h.act hj hb
    simpa [cross,mask,passive,active,topCross,ha,hb,h.ha,hw,hz] using
      one_active (f s.e) hu he
  · obtain ⟨hw,hz⟩ := h.rest hj hb
    obtain ⟨hu,he⟩ := h.act hi ha
    simpa [cross,mask,passive,active,topCross,ha,hb,h.ha,hw,hz] using
      one_active (f s.e) hu he
  · simp [cross,mask,active,topCross,ha,hb,h.hE]

theorem Specialize.value_eq (h : Specialize s f) (hi : Valid s i) (hj : Valid s j)
    (hk : Valid s k) :
    f (value s i j k) =
      top (f s.r) (f s.d) (f s.e) (f s.c) (mask f i) (mask f j) (mask f k) := by
  simp only [value,tri,top,map_add,map_mul,map_sub,map_ofNat,h.h_eq hi,h.h_eq hj,
    h.h_eq hk,h.u_eq,h.cross_eq hi hj,h.cross_eq hj hk,h.cross_eq hk hi]

end Turns.Reversal.Straight.Tensor

