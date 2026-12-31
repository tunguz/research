import Turns.ReversalStraightGrowthDetFace

/-! # Exact inverse simplifications and the induced determinant on the exposed face -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor

namespace Adjust

variable {R A : Type*} [CommRing R] [CommRing A]
    (s : State R) (i : Site R)

/-- Active denominator 1−V−1/Y and phase denominator V. -/
structure Inverses : Prop where
  u : i.active = true → (i.w-s.a-s.T)*i.u = 1
  z : i.active = true → (1+s.a-i.w)*i.z = 1

variable {s i} {j k : Site R}

theorem Inverses.diag (hi : Inverses s i) : diag s i = H s i := by
  cases ha : i.active
  · simp [Adjust.diag,ha]
  · simp only [Adjust.diag,H,ha,↓reduceIte]
    linear_combination -(hi.u ha)

theorem Inverses.mixed (hi : Inverses s i) (ha : i.active = true) (j : Site R) :
    mixed s i j = (1-s.a)^2*i.z*j.z * (s.e*(i.w-j.w)^2*i.u) := by
  have h : (i.z-1)*(1+(s.T+2*(s.a-j.w))*i.u) + (s.a-j.w)^2*i.u*i.z =
      i.z*(i.w-j.w)^2*i.u := by
    linear_combination (1+(s.T+2*(s.a-j.w))*i.u) * hi.z ha -
      i.z*(i.w-s.a) * hi.u ha
  simp only [Adjust.mixed,h]
  ring

theorem Inverses.pair (hi : Inverses s i) (hj : Inverses s j) :
    pair s i j = cross s i j := by
  cases ha : i.active <;> cases hb : j.active
  · simp [Adjust.pair,ha,hb]
  · simp [Adjust.pair,ha,hb,hj.mixed hb,cross]
    ring
  · simp [Adjust.pair,ha,hb,hi.mixed ha,cross]
  · simp [Adjust.pair,ha,hb]

theorem Inverses.det (hi : Inverses s i) (hj : Inverses s j) (hk : Inverses s k) :
    det s i j k = value s i j k := by
  rw [Adjust.det,value,hi.diag,hj.diag,hk.diag,hi.pair hj,hj.pair hk,hk.pair hi]

def mapState (f : R →+* A) (s : State R) : State A :=
  ⟨f s.ρ,f s.a,f s.p,f s.E,f s.q,f s.B,f s.ℓ,f s.T,f s.r,f s.d,f s.e,f s.c⟩

def mapSite (f : R →+* A) (i : Site R) : Site A :=
  ⟨i.active,f i.w,f i.W,f i.z,f i.u⟩

variable (f : R →+* A)

theorem map_H (s : State R) (i : Site R) :
    f (diag s i) = diag (mapState f s) (mapSite f i) := by
  cases ha : i.active <;> simp [diag,H,mapState,mapSite,phase,excess,ha,map_ofNat]

theorem map_U (s : State R) (i : Site R) :
    f (Tensor.U s i) = Tensor.U (mapState f s) (mapSite f i) := by
  cases ha : i.active <;> simp [Tensor.U,mapState,mapSite,phase,excess,ha,map_ofNat]

theorem map_pair (s : State R) (i j : Site R) :
    f (pair s i j) = pair (mapState f s) (mapSite f i) (mapSite f j) := by
  cases ha : i.active <;> cases hb : j.active <;>
    simp [pair,mixed,cross,mapState,mapSite,ha,hb,map_ofNat]

theorem map_det (s : State R) (i j k : Site R) :
    f (det s i j k) = det (mapState f s) (mapSite f i) (mapSite f j) (mapSite f k) := by
  simp only [det,tri,map_add,map_sub,map_mul,map_ofNat,map_H,map_U,map_pair]


def PassiveOK (i : Site R) := i.active = false → f i.w = 0 ∧ f i.z = 1

variable {f}

theorem top_H (h : Specialize s f) (i : Site R) :
    f (diag s i) = topH (f s.r) (f s.d) (mask f i) := by
  cases ha : i.active <;>
    simp [diag,H,ha,topH,mask,active,passive,h.hρ,h.hp,h.hE,h.ha]

theorem top_pair (h : Specialize s f) (hi : PassiveOK f i) (hj : PassiveOK f j) :
    f (pair s i j) = topCross (f s.e) (mask f i) (mask f j) := by
  cases ha : i.active <;> cases hb : j.active
  · simp [pair,mask,passive,topCross,cross,ha,hb,h.hE]
  · obtain ⟨hw,hz⟩ := hi ha
    simp [pair,mixed,mask,active,passive,topCross,ha,hb,h.ha,h.hT,hw,hz]
  · obtain ⟨hw,hz⟩ := hj hb
    simp [pair,mixed,mask,active,passive,topCross,ha,hb,h.ha,h.hT,hw,hz]
  · simp [pair,mask,active,topCross,cross,ha,hb,h.hE]

theorem top_det (h : Specialize s f) (hi : PassiveOK f i) (hj : PassiveOK f j)
    (hk : PassiveOK f k) :
    f (det s i j k) = Tensor.top (f s.r) (f s.d) (f s.e) (f s.c)
      (mask f i) (mask f j) (mask f k) := by
  simp only [det,Tensor.top,tri,map_add,map_mul,map_sub,map_ofNat,
    top_H h,h.u_eq,top_pair h hi hj,top_pair h hj hk,top_pair h hk hi]

end Adjust
end Turns.Reversal.Straight.Infinity.Jet
