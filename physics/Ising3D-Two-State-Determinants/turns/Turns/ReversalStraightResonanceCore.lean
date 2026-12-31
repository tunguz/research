import Turns.ReversalStraightResonanceGrade
import Turns.ReversalStraightResonanceWeight

/-!
# Marked tensor in the Laurent representation

The normalized matrix entries factor into a pole, zero on active axes,
and an active jump, zero on passive axes. They are polynomial in both.
The explicit variable τ is kept distinct from 1−x until projection.
-/
noncomputable section
namespace Turns.Reversal.Straight.Tensor.Resonance
variable {R : Type*} [CommRing R]

def recipRay (a : Axis R) (r : R) :=
  match a with
  | .pass _ => r
  | .act _ => 0

def core (D e V B q τ x r₀ r₁ r₂ z₀ z₁ z₂ : R) :=
  let H := fun r => 1 + D*x*r
  let U := fun r z => (B*τ + V*x)*r - B - q*z
  let P := fun r z s w => e*x*(r*w+s*z)
  tri (H r₀) (H r₁) (H r₂) (U r₀ z₀) (U r₁ z₁) (U r₂ z₂)
    (P r₀ z₀ r₁ z₁) (P r₁ z₁ r₂ z₂) (P r₂ z₂ r₀ z₀)

theorem h_norm (D x : R) {i : Axis R} {u : R} (hi : ray i * u = 1) :
    h x D i * u = 1 + D*x*recipRay i u := by
  cases i <;> simp only [h,ray,recipRay] at hi ⊢ <;> linear_combination hi

theorem u_norm (V B q x : R) {i : Axis R} {r : R} (hi : ray i * r = 1) :
    u x V B q i * r = (B*(1-x)+V*x)*recipRay i r - B - q*jump i := by
  cases i <;> simp only [u,ray,jump,recipRay] at hi ⊢
  · linear_combination -B*hi
  · rw [one_mul] at hi
    rw [hi]; ring

theorem c_norm (e x : R) {i j : Axis R} {r s : R} (hi : ray i * r = 1)
    (hj : ray j * s = 1) :
    c x e i j * r * s = e*x*(recipRay i r * jump j + recipRay j s * jump i) := by
  cases i <;> cases j <;> simp only [c,ray,jump,recipRay,one_mul] at hi hj ⊢ <;>
    simp [hi,hj] <;> ring

theorem tri_normal (a b c d e f g h i r s t : R) :
    tri a b c d e f g h i * r * s * t =
      tri (a*r) (b*s) (c*t) (d*r) (e*s) (f*t) (g*r*s) (h*s*t) (i*t*r) := by
  unfold tri
  ring

/-- This computes the normalized frozen tensor, including all the
crossed shifts, before specializing any active reciprocal. -/
theorem core_eq (x D e V B q : R) {i j k : Axis R} {r s t : R}
    (hi : ray i * r = 1) (hj : ray j * s = 1) (hk : ray k * t = 1) :
    det x D e V B q i j k * r * s * t =
      core D e V B q (1-x) x (recipRay i r) (recipRay j s) (recipRay k t)
        (jump i) (jump j) (jump k) := by
  rw [det,tri_normal,h_norm _ _ hi,h_norm _ _ hj,h_norm _ _ hk,u_norm _ _ _ _ hi,
    u_norm _ _ _ _ hj,u_norm _ _ _ _ hk,c_norm _ _ hi hj,c_norm _ _ hj hk,c_norm _ _ hk hi]
  rfl

end Turns.Reversal.Straight.Tensor.Resonance

namespace Turns.Reversal.Straight.Mark.Lowest
open Tensor Tensor.Resonance
open scoped Polynomial

variable {K : Type*} [CommRing K] {m : Finset (Fin 3)}
  {D E V B Q T Y A F G I J P : Rep K[X]} {d e v b q t y a f g i j p : Rep K}

set_option maxHeartbeats 800000 in
theorem core_law (hD : Lowest m 2 D d) (hE : Lowest m 2 E e)
    (hV : Lowest m 2 V v) (hB : Lowest m 1 B b) (hQ : Lowest m 1 Q q)
    (hT : Lowest m 1 T t) (hY : Lowest m 0 Y y)
    (hA : Lowest m (-2) A a) (hF : Lowest m (-2) F f) (hG : Lowest m (-2) G g)
    (hI : Lowest m 0 I i) (hJ : Lowest m 0 J j) (hP : Lowest m 0 P p) :
    Lowest m 0 (core D E V B Q T Y A F G I J P)
      (tri (1+d*y*a) (1+d*y*f) (1+d*y*g)
        ((b*t+v*y)*a) ((b*t+v*y)*f) ((b*t+v*y)*g)
        (e*y*(a*j+f*i)) (e*y*(f*p+g*j)) (e*y*(g*i+a*p))) := by
  have dx := hD.mul hY
  have ex := hE.mul hY
  have N := (hB.mul hT).add (hV.mul hY)
  have U₀ := ((N.mul hA).sub (hB.weaken (b:=0) (by decide))).sub
    ((hQ.mul hI).weaken (b:=0) (by decide))
  have U₁ := ((N.mul hF).sub (hB.weaken (b:=0) (by decide))).sub
    ((hQ.mul hJ).weaken (b:=0) (by decide))
  have U₂ := ((N.mul hG).sub (hB.weaken (b:=0) (by decide))).sub
    ((hQ.mul hP).weaken (b:=0) (by decide))
  simp only [sub_zero] at U₀ U₁ U₂
  have H₀ := one.add (dx.mul hA)
  have H₁ := one.add (dx.mul hF)
  have H₂ := one.add (dx.mul hG)
  have P₀ := ex.mul ((hA.mul hJ).add (hF.mul hI))
  have P₁ := ex.mul ((hF.mul hP).add (hG.mul hJ))
  have P₂ := ex.mul ((hG.mul hI).add (hA.mul hP))
  have H := ((H₀.mul H₁).mul H₂).sub ((H₀.mul U₁).mul U₂)
  have M := (H.sub ((H₁.mul U₂).mul U₀)).sub ((H₂.mul U₀).mul U₁)
  have S := M.sub (((two.mul U₀).mul U₁).mul U₂)
  exact ((S.add (P₀.mul (H₂.add U₂))).add (P₁.mul (H₀.add U₀))).add (P₂.mul (H₁.add U₁))

end Turns.Reversal.Straight.Mark.Lowest

namespace Turns.Reversal.Straight.Mark.Frozen
open Tensor.Resonance
open scoped Polynomial
variable {K : Type*} [CommRing K] {m : Finset (Fin 3)}

def shift (p : Option K) : K :=
  match p with
  | none => 0
  | some z => z-1

def unmarked (i : Fin 3) (p : Option K) : Rep K[X] :=
  match p with
  | none => Mark.axis i (-1)
  | some _ => 0

theorem unmarked_low {i : Fin 3} (hi : i ∉ m) (p : Option K) :
    Lowest m (-2) (unmarked i p) 0 := by
  cases p with
  | none =>
    exact (Lowest.rail i (-1)).weaken (by simp [price,hi])
  | some => exact Lowest.zero

theorem marked_low {i : Fin 3} (hi : i ∈ m) :
    Lowest m (-2) (Mark.axis i (-1) : Rep K[X]) (Mark.axis i (-1)) := by
  simpa [price,hi] using (Lowest.rail (m:=m) (K:=K) i (-1))

theorem shift_low (p : Option K) :
    Lowest m 0 (C (Polynomial.C (shift p))) (C (shift p)) := by
  simpa using (Lowest.scalar (m:=m) (Polynomial.C (shift p)))

theorem x_low : Lowest m 0 (C Polynomial.X : Rep K[X]) 1 := by
  have hh := Lowest.scalar (m:=m) (Polynomial.X : K[X])
  rw [Polynomial.eval_X] at hh
  exact hh

def firstDet (i j k : Fin 3) (p q : Option K) : Rep K[X] :=
  core (param 0) (param 1) (param 2) (param 3) (param 4) tau (C Polynomial.X)
    (Mark.axis i (-1)) (unmarked j p) (unmarked k q)
    0 (C (Polynomial.C (shift p))) (C (Polynomial.C (shift q)))

def secondDet (i j k : Fin 3) (p : Option K) : Rep K[X] :=
  core 0 0 (param 2) (param 3) (param 4) tau (C Polynomial.X)
    (Mark.axis i (-1)) (Mark.axis j (-1)) (unmarked k p)
    0 0 (C (Polynomial.C (shift p)))

def firstHead (i : Fin 3) (p q : Option K) : Rep K :=
  (param 0 + param 1 * (C (shift p) + C (shift q))) * Mark.axis i (-1)

def secondHead (i j : Fin 3) : Rep K :=
  -(param 2 + param 3 * tau)^2 * Mark.axis i (-1) * Mark.axis j (-1)

theorem first_low (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (p q : Option K) :
    Lowest {i} 0 (firstDet i j k p q) (1+firstHead i p q) := by
  have hh := Lowest.core_law (m:={i}) (Lowest.prm 0) (Lowest.prm 1) (Lowest.prm 2)
    (Lowest.prm 3) (Lowest.prm 4) Lowest.time x_low (marked_low (by simp : i ∈ ({i} : Finset _)))
    (unmarked_low (by simpa using hj : j ∉ ({i} : Finset _)) p)
    (unmarked_low (by simpa using hk : k ∉ ({i} : Finset _)) q)
    Lowest.zero (shift_low p) (shift_low q)
  convert hh using 1
  · rfl
  unfold Tensor.tri firstHead
  ring

theorem second_low (i j k : Fin 3) (hk : k ∉ ({i,j} : Finset (Fin 3))) (p : Option K) :
    Lowest {i,j} 0 (secondDet i j k p) (1+secondHead i j) := by
  have hh := Lowest.core_law (m:={i,j}) Lowest.zero Lowest.zero (Lowest.prm 2)
    (Lowest.prm 3) (Lowest.prm 4) Lowest.time x_low
    (marked_low (by simp : i ∈ ({i,j} : Finset _))) (marked_low (by simp : j ∈ ({i,j} : Finset _)))
    (unmarked_low hk p) Lowest.zero Lowest.zero (shift_low p)
  convert hh using 1
  · rfl
  unfold Tensor.tri secondHead
  ring

end Turns.Reversal.Straight.Mark.Frozen
