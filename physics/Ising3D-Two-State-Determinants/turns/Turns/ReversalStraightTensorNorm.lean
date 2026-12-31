import Turns.ReversalStraightTensorFace
import Turns.ReversalStraightLimitDet

/-! # The limiting norm as a product of projected determinants

The input for this step is the specialized quotient with the active
variables still present. The two evaluations on each active axis are at
t=0 and t=1. All products are taken before passing to residue.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary

open PowerSeries LaurentNorm
variable {A : Type*} [CommRing A] (r D E c : A)

def wave (i : Fin 3) : Series A :=
  C (AddMonoidAlgebra.single (Walk.step (i,true)) r +
    AddMonoidAlgebra.single (-(Walk.step (i,true))) r) * X

theorem shift_add (u v : A) : shift (u+v) = shift u + shift v := by
  rw [shift, shift, shift, map_add, add_mul, map_add]

theorem shift_neg (u : A) : shift (-u) = -shift u := by
  rw [shift, shift, map_neg, neg_mul, map_neg]

theorem wave_eq (i : Fin 3) : 1 + shift (r^2) - wave r i + shift D = L r D i := by
  rw [expand_L,wave,shift_add]
  ring

def masked :=
  Tensor.top (shift (r^2)) (shift D) (shift E) (shift c)

def T0 := masked r D E c
  (Tensor.passive (wave r 0)) (Tensor.passive (wave r 1)) (Tensor.passive (wave r 2))
def T1 (t : Series A) := masked r D E c
  (Tensor.passive (wave r 0)) (Tensor.passive (wave r 1)) (Tensor.active t)
def T2 (t u : Series A) := masked r D E c
  (Tensor.passive (wave r 0)) (Tensor.active t) (Tensor.active u)
def T3 (t u v : Series A) := masked r D E c
  (Tensor.active t) (Tensor.active u) (Tensor.active v)

theorem T0_eq :
    T0 r D E c = P3 r D c := by
  simp only [T0,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Bool.false_eq_true,↓reduceIte,wave_eq,P3]
  ring

theorem T1_eq (t : Series A) :
    T1 r D E c t = P2 r D c + shift E*(t-1)*(L r D 0 + L r D 1 + 2*shift c) := by
  simp only [T1,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Bool.false_eq_true,Tensor.active,↓reduceIte,wave_eq,P2]
  ring

theorem T2_eq (t u : Series A) :
    T2 r D E c t u = L r D 0 + shift E*(t+u-2) := by
  simp only [T2,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Bool.false_eq_true,Tensor.active,↓reduceIte,wave_eq]
  ring

theorem T3_eq (t u v : Series A) :
    T3 r D E c t u v = 1 := by
  simp only [T3,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.active,↓reduceIte]
  ring

theorem T1_left : T1 r D D c 0 = P2 r 0 (c+D) := by
  rw [T1_eq,P2,P2,shift_add]
  simp only [L,zero_shift]
  ring

theorem T1_right : T1 r D D c 1 = P2 r D c := by
  rw [T1_eq,sub_self,mul_zero,zero_mul,add_zero]

theorem T2_left : T2 r D D c 0 0 = L r (-D) 0 := by
  rw [T2_eq,L,L,shift_neg]; ring

theorem T2_right : T2 r D D c 1 1 = L r D 0 := by
  rw [T2_eq]; ring

theorem T2_alt : T2 r D D c 0 1 = L r 0 0 ∧ T2 r D D c 1 0 = L r 0 0 := by
  rw [T2_eq,T2_eq,L,L,zero_shift]; constructor <;> ring

/-- Applying the active differences multiplicatively, with all factors
still expressed as the unreduced specialized tensors. The equation has
no denominators, so it also makes sense in characteristic three. -/
def ProjectedNorm (N : A⟦X⟧) : Prop :=
  let a := fun t => normSeries (T1 r D E c t)
  let b := fun t u => normSeries (T2 r D E c t u)
  let f := fun t u v => normSeries (T3 r D E c t u v)
  N * (a 1)^6 * (b 0 1*b 1 0)^12 * (f 1 0 0*f 0 1 0*f 0 0 1*f 1 1 1)^8 =
    normSeries (T0 r D E c) * (a 0)^6 * (b 0 0*b 1 1)^12 *
      (f 0 0 0*f 1 1 0*f 0 1 1*f 1 0 1)^8

theorem projected_iff (N : A⟦X⟧) :
    ProjectedNorm r D D c N ↔ LimitNorm r D c N := by
  have hone : normSeries (1 : Series A) = 1 := by
    simpa only [map_one] using scalar_norm (P := (1 : A⟦X⟧)) (map_one _)
  obtain ⟨ha,hb⟩ := T2_alt r D c
  simp only [ProjectedNorm,T3_eq,hone,one_pow,mul_one,T1_right,T1_left,
    T2_left,T2_right,ha,hb,T0_eq,LimitNorm,pow_two]


theorem specialize_mask {B : Type*} [CommRing B] {s : Tensor.State B}
    {φ : B →+* Series A} (h : Tensor.Specialize s φ) {i j k : Tensor.Site B}
    (hi : Tensor.Valid s i) (hj : Tensor.Valid s j) (hk : Tensor.Valid s k)
    (hr : φ s.r = shift (r^2)) (hd : φ s.d = shift D)
    (he : φ s.e = shift E) (hc : φ s.c = shift c) :
    φ (Tensor.value s i j k) =
      masked r D E c (Tensor.mask φ i) (Tensor.mask φ j) (Tensor.mask φ k) := by
  rw [h.value_eq hi hj hk,hr,hd,he,hc]
  rfl

end Turns.Reversal.Straight.Boundary

