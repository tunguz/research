import Turns.ReversalStraightFluxRaw

/-! # Factor the determinant before passing to windows

The state and sites are arbitrary ring-valued data. In particular each
finite geometric polynomial may be inserted into a sequence ring and
its inverse identity checked only after mapping to a quotient.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
namespace Flux
open Tensor

variable {R S : Type*} [CommRing R] [CommRing S]

def det (s : State R) (a : Fin 3 → Site R) (Y : R) :=
  let h := fun j => rawH s (a j) Y
  let f := fun j => rawF s (a j) Y
  let c := fun j k => rawPair s (a j) (a k) Y
  tri (h 0) (h 1) (h 2) (f 0-h 0) (f 1-h 1) (f 2-h 2)
    (-(c 0 1)) (-(c 1 2)) (-(c 2 0))

structure Valid (s : State R) (i : Site R) (Y g : R) : Prop where
  hw : i.active = false → i.W = Y*i.w
  hz : (1+s.a-i.w)*i.z = 1
  hg : factor s i * g = 1
  hu : i.active = true → (-s.T+i.w-s.a)*i.u = 1

variable {s : State R} {i j : Site R} {Y g g' : R}

theorem Valid.diag (hi : Valid s i Y g) : Adjust.diag s i = H s i := by
  unfold Adjust.diag
  split
  next ha =>
    rw [H,ite_eq_left ha]
    linear_combination -(hi.hu ha)
  next => rfl

private theorem mixed_identity {w a z u T : R} (b : R)
    (hz : (1+a-w)*z = 1) (hu : (-T+w-a)*u = 1) :
    (z-1)*(1+(T+2*b)*u) + b^2*u*z = z*(w-a+b)^2*u := by
  rw [show z-1 = (w-a)*z by linear_combination hz,
    show 1+(T+2*b)*u = (w-a+2*b)*u by linear_combination -hu]
  ring

theorem Valid.mixed (hi : Valid s i Y g) (ha : i.active = true)
    (hb : j.active = false) : Adjust.mixed s i j = cross s i j := by
  simp only [Adjust.mixed,cross,ha,hb,Bool.false_eq_true,↓reduceIte]
  rw [mixed_identity (s.a - j.w) hi.hz (hi.hu ha)]
  ring

theorem Valid.pair (hi : Valid s i Y g) (hj : Valid s j Y g') :
    Adjust.pair s i j = cross s i j := by
  rw [Adjust.pair]
  cases ha : i.active <;> cases hb : j.active
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, hj.mixed hb ha]
    simp only [cross,ha,hb,Bool.false_eq_true,↓reduceIte]
    ring
  · exact hi.mixed ha hb
  · rfl


theorem Valid.h_eq (hi : Valid s i Y g) (h : Ratios s Y) :
    H s i = factor s i * rawH s i Y := by
  cases ha : i.active
  · exact h.h_eq (hi.hw ha) hi.hz
  · simp only [H,factor,rawH,ha,↓reduceIte]
    linear_combination i.u*(s.ρ-i.w+(s.p+2*s.ρ*s.E)*phase i-2*s.p)*h.recip

theorem Valid.u_eq (hi : Valid s i Y g) (h : Ratios s Y) :
    Tensor.U s i = factor s i * (rawF s i Y - rawH s i Y) := by
  cases ha : i.active
  · exact h.u_eq (hi.hw ha) hi.hz
  · simp only [Tensor.U,factor,rawF,rawH,ha,↓reduceIte]
    linear_combination i.u*(s.B*i.w+s.ℓ+(s.q-s.ρ*s.E)*phase i-2*s.q)*h.recip

set_option maxHeartbeats 800000 in
theorem Valid.cross_eq (hi : Valid s i Y g) (hj : Valid s j Y g') (h : Ratios s Y) :
    cross s i j = -(factor s i * factor s j * rawPair s i j Y) := by
  let b (u : Site R) := { u with W := Y*u.w }
  have hc : cross s i j = cross s (b i) (b j) := by
    cases h₁ : i.active <;> cases h₂ : j.active <;>
      simp only [b,cross,h₁,h₂,Bool.false_eq_true,↓reduceIte]
    rw [hi.hw h₁, hj.hw h₂]
  rw [hc]
  exact h.cross_eq (i:=b i) (j:=b j) rfl rfl


private theorem scale (h₀ h₁ h₂ f₀ f₁ f₂ t₀₁ t₁₂ t₂₀ a b c : R) :
    tri (a*h₀) (b*h₁) (c*h₂) (a*(f₀-h₀)) (b*(f₁-h₁)) (c*(f₂-h₂))
      (-(a*b*t₀₁)) (-(b*c*t₁₂)) (-(c*a*t₂₀)) =
    (a*b*c)*tri h₀ h₁ h₂ (f₀-h₀) (f₁-h₁) (f₂-h₂) (-t₀₁) (-t₁₂) (-t₂₀) := by
  rw [tri_eq]
  have he := tri_eq h₀ h₁ h₂ f₀ f₁ f₂ t₀₁ t₁₂ t₂₀ 1 1 1
  simp only [one_mul] at he
  rw [he]

theorem normalize {a : Fin 3 → Site R} {g : Fin 3 → R} (h : Ratios s Y)
    (ha : ∀ j, Valid s (a j) Y (g j)) :
    Adjust.det s (a 0) (a 1) (a 2) * (g 0*g 1*g 2) = det s a Y := by
  simp only [Adjust.det,det,(ha _).diag,(ha _).pair (ha _),(ha _).h_eq h,
    (ha _).u_eq h,(ha _).cross_eq (ha _) h,scale]
  rw [mul_right_comm,mul_mul_mul_comm,mul_mul_mul_comm _ _ (g 0) (g 1),
    (ha 0).hg,(ha 1).hg,(ha 2).hg,one_mul,one_mul,one_mul]


theorem Valid.of_active (h : Ratios s Y) (ha : i.active = true) {v : R}
    (hw : i.w = 1+s.a-v) (hg : g = 1-Y+Y*v) (hv : v*i.z = 1)
    (hu : (1-s.T-v)*i.u = 1) : Valid s i Y g := by
  refine ⟨by simp [ha], ?_, ?_, ?_⟩
  · rw [hw,sub_sub_cancel,hv]
  · rw [factor,ite_eq_left ha,hg]
    linear_combination i.u*(1-v)*h.recip + hu
  · intro _
    rw [hw]
    linear_combination hu

theorem Valid.of_passive (h : Ratios s Y) (ha : i.active = false)
    (hw : i.w = i.W*s.T) (hg : g = 1) (hz : (1-i.w+s.a)*i.z = 1) : Valid s i Y g := by
  refine ⟨?_,?_,by simp [factor,ha,hg],by simp [ha]⟩
  · intro _
    rw [hw]
    linear_combination -i.W*h.recip
  · linear_combination hz

end Flux

end Turns.Reversal.Straight.Infinity.Jet
