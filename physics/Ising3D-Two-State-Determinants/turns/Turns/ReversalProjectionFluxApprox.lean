import Turns.ReversalPolesFluxClose
import Turns.ReversalStraightGrowthDetFaceMap

/-! # Keeping the order of the inverse error through all three axes -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Ratio
open Tensor Infinity.Jet

variable {A : Type*} [CommRing A] {n : ℤ}

structure Approx (n : ℤ) (f g : Graded A) : Prop where
  left : At 0 f
  right : At 0 g
  close : Close n f g

namespace Approx
variable {a b c d : Graded A}

theorem refl (h : At 0 a) : Approx n a a := ⟨h,h,Close.refl _ _⟩

theorem twice : Approx n (2 : Graded A) 2 := by
  rw [← one_add_one_eq_two]
  exact refl (At.one.add At.one)

theorem make (hn : 0 ≤ n) (h : At 0 a) (he : Close n a b) :
    Approx n a b := ⟨h,he.at_right h hn,he⟩

theorem add (h : Approx n a b) (k : Approx n c d) : Approx n (a+c) (b+d) :=
  ⟨h.left.add k.left,h.right.add k.right,h.close.add k.close⟩

theorem sub (h : Approx n a b) (k : Approx n c d) : Approx n (a-c) (b-d) :=
  ⟨h.left.sub k.left,h.right.sub k.right,h.close.sub k.close⟩

theorem mul (h : Approx n a b) (k : Approx n c d) : Approx n (a*c) (b*d) :=
  ⟨h.left.mul_le k.left (by decide),h.right.mul_le k.right (by decide),
    h.close.mul k.close h.left k.right⟩

theorem tri {a b c d e f g h i j k l p q r s t u : Graded A}
    (ha : Approx n a b) (hc : Approx n c d) (he : Approx n e f)
    (hg : Approx n g h) (hi : Approx n i j) (hk : Approx n k l)
    (hp : Approx n p q) (hr : Approx n r s) (ht : Approx n t u) :
    Approx n (Tensor.tri a c e g i k p r t) (Tensor.tri b d f h j l q s u) := by
  have h₁ := ((ha.mul hc).mul he).sub ((ha.mul hi).mul hk)
  have h₂ := (h₁.sub ((hc.mul hk).mul hg)).sub ((he.mul hg).mul hi)
  have h₃ := h₂.sub (((twice.mul hg).mul hi).mul hk)
  exact ((h₃.add (hp.mul (he.add hk))).add (hr.mul (ha.add hg))).add (ht.mul (hc.add hi))

end Approx

variable {s : State (Graded A)} {i j : Site (Graded A)}

theorem adj_diag (hu : i.active = true → Close n ((i.w-s.a-s.T)*i.u) 1) :
    Close n (Adjust.diag s i) (H s i) := by
  cases hi : i.active
  · simp only [Adjust.diag,hi]
    exact Close.refl _ _
  rw [Close]
  convert (show At n (1-(i.w-s.a-s.T)*i.u) from (hu hi).symm) using 1
  simp only [Adjust.diag,H,hi,↓reduceIte]
  ring

theorem adj_mixed (hu : Close n ((i.w-s.a-s.T)*i.u) 1)
    (hz : (1+s.a-i.w)*i.z = 1) (hm : At 0 ((1-s.a)^2*j.z*s.e*(i.z-1))) :
    Close n (Adjust.mixed s i j) ((1-s.a)^2*i.z*j.z * (s.e*(i.w-j.w)^2*i.u)) := by
  have hid : (i.z-1)*(1+(s.T+2*(s.a-j.w))*i.u) + (s.a-j.w)^2*i.u*i.z -
      i.z*(i.w-j.w)^2*i.u = (i.z-1)*(1-(i.w-s.a-s.T)*i.u) := by
    linear_combination i.u*(i.w-s.a+2*(s.a-j.w))*hz
  rw [Close,Adjust.mixed]
  dsimp only
  have hp := hm.mul_le (show At n (1-(i.w-s.a-s.T)*i.u) from hu.symm)
    (show n ≤ 0+n by omega)
  rw [mul_assoc _ (i.z-1),← hid] at hp
  convert hp using 1
  ring

theorem adj_pair (hi : i.active = true → Close n ((i.w-s.a-s.T)*i.u) 1)
    (hj : j.active = true → Close n ((j.w-s.a-s.T)*j.u) 1)
    (hzi : i.active = true → (1+s.a-i.w)*i.z = 1)
    (hzj : j.active = true → (1+s.a-j.w)*j.z = 1)
    (hmi : At 0 ((1-s.a)^2*j.z*s.e*(i.z-1)))
    (hmj : At 0 ((1-s.a)^2*i.z*s.e*(j.z-1))) :
    Close n (Adjust.pair s i j) (cross s i j) := by
  cases ha : i.active <;> cases hb : j.active
  · simp only [Adjust.pair,ha,hb,Bool.false_eq_true,↓reduceIte]
    exact Close.refl _ _
  · simp only [Adjust.pair,cross,ha,hb,Bool.false_eq_true,↓reduceIte]
    rw [show (1-s.a)^2*i.z*j.z * (s.e*(i.w-j.w)^2*j.u) =
      (1-s.a)^2*j.z*i.z * (s.e*(j.w-i.w)^2*j.u) by ring]
    exact adj_mixed (hj hb) (hzj hb) hmj
  · simp only [Adjust.pair,cross,ha,hb,Bool.false_eq_true,↓reduceIte]
    exact adj_mixed (hi ha) (hzi ha) hmi
  · simp only [Adjust.pair,ha,hb,↓reduceIte]
    exact Close.refl _ _

end Turns.Reversal.Straight.Flux.Ratio
