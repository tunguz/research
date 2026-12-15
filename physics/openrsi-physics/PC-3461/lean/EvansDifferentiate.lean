import EvansRicci
import EvansChartVerify

/-! Interpret the symbolic first variations as derivatives at ε = 0,
with an arbitrary linear combination of the twenty radial data. -/
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Evans.Symbol

structure Response where
  p : Domain
  e : ℝ
  J : Dir → ℝ

def Response.weigh (R : Response) (x : Dir → Scalar) : ℝ :=
  R.e * ∑ t, (x t).val R.p * R.J t

def Response.line (R : Response) (a : Scalar) (x : Dir → Scalar) (ε : ℝ) :=
  a.val R.p + ε * R.weigh x

def Tangent (R : Response) (a : Dir → Var Scalar) (u : ℝ → ℝ) : Prop :=
  (∀ t, (a t).base.val R.p = u 0) ∧ HasDerivAt u (R.weigh fun t => (a t).change) 0

namespace Tangent
variable {R : Response} {a b : Dir → Var Scalar} {u v : ℝ → ℝ}

theorem line (R : Response) (x : Scalar) (y : Dir → Scalar) :
    Tangent R (fun t => ⟨x,y t⟩) (R.line x y) := by
  refine ⟨by simp [Response.line],?_⟩
  exact (((hasDerivAt_id' (0:ℝ)).mul_const (R.weigh y)).const_add
    (x.val R.p)).congr_deriv (one_mul _)

theorem const (R : Response) {x : Scalar} {c : ℝ} (hx : x.val R.p = c) :
    Tangent R (fun _ => ⟨x,0⟩) (fun _ => c) := by
  refine ⟨fun _ => hx,?_⟩
  simp only [Response.weigh,Scalar.val_zero,zero_mul,sum_const_zero,mul_zero]
  exact hasDerivAt_const _ _

theorem add (hu : Tangent R a u) (hv : Tangent R b v) :
    Tangent R (fun t => a t + b t) (fun ε => u ε + v ε) := by
  refine ⟨fun t => congrArg₂ (· + ·) (hu.1 t) (hv.1 t), (hu.2.add hv.2).congr_deriv ?_⟩
  change _ = R.weigh (fun t => (a t).change + (b t).change)
  simp only [Response.weigh,Scalar.val_add,add_mul,sum_add_distrib,mul_add]

theorem sub (hu : Tangent R a u) (hv : Tangent R b v) :
    Tangent R (fun t => a t - b t) (fun ε => u ε - v ε) := by
  refine ⟨fun t => ?_, (hu.2.sub hv.2).congr_deriv ?_⟩
  · change ((a t).base - (b t).base).val R.p = _
    rw [Scalar.val_sub,hu.1,hv.1]
  change _ = R.weigh (fun t => (a t).change - (b t).change)
  simp only [Response.weigh,Scalar.val_sub,sub_mul,sum_sub_distrib,mul_sub]

theorem mul (hu : Tangent R a u) (hv : Tangent R b v) :
    Tangent R (fun t => a t * b t) (fun ε => u ε * v ε) := by
  refine ⟨fun t => congrArg₂ (· * ·) (hu.1 t) (hv.1 t), (hu.2.mul hv.2).congr_deriv ?_⟩
  change _ = R.weigh (fun t => (a t).change * (b t).base + (a t).base * (b t).change)
  simp only [Response.weigh,Scalar.val_add,Scalar.val_mul,hu.1,hv.1]
  rw [mul_assoc,mul_left_comm (u 0),← mul_add,sum_mul,mul_sum _ _ (u 0),← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem sum {f : Dir → Idx → Var Scalar} {g : ℝ → Idx → ℝ}
    (h : ∀ i, Tangent R (fun t => f t i) (fun ε => g ε i)) :
    Tangent R (fun t => add5 (f t)) (fun ε => add5 (g ε)) :=
  ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)

end Tangent

structure Along (R : Response) (S : Dir → Tensor (Var Scalar)) (U : ℝ → Tensor ℝ) : Prop where
  g : ∀ i j, Tangent R (fun t => (S t).g i j) (fun ε => (U ε).g i j)
  inv : ∀ i j, Tangent R (fun t => (S t).inv i j) (fun ε => (U ε).inv i j)
  d : ∀ a i j, Tangent R (fun t => (S t).d a i j) (fun ε => (U ε).d a i j)
  dd : ∀ a b i j, Tangent R (fun t => (S t).dd a b i j) (fun ε => (U ε).dd a b i j)

namespace Along
variable {R : Response} {S : Dir → Tensor (Var Scalar)} {U : ℝ → Tensor ℝ}
  (h : Along R S U)
abbrev half : Var Scalar := ⟨Scalar.rat 1 2,0⟩

theorem half_tangent (R : Response) : Tangent R (fun _ => half) (fun _ => 1/2) :=
  Tangent.const R (x := Scalar.rat 1 2) (by norm_num)

include h
theorem low (a b c : Idx) :
    Tangent R (fun t => (S t).low half a b c) (fun ε => (U ε).low (1/2) a b c) :=
  (half_tangent R).mul (((h.d b a c).add (h.d c a b)).sub (h.d a b c))

theorem up (a b c : Idx) :
    Tangent R (fun t => (S t).up half a b c) (fun ε => (U ε).up (1/2) a b c) := by
  unfold Tensor.up
  exact Tangent.sum fun k => (h.inv a k).mul (h.low k b c)

theorem riemann (a b c d : Idx) :
    Tangent R (fun t => (S t).riemann half a b c d)
      (fun ε => (U ε).riemann (1/2) a b c d) := by
  unfold Tensor.riemann
  refine Tangent.add ((half_tangent R).mul ((((h.dd b c a d).add (h.dd a d b c)).sub
    (h.dd b d a c)).sub (h.dd a c b d))) ?_
  exact Tangent.sum fun k => ((h.low k b c).mul (h.up k a d)).sub
    ((h.low k b d).mul (h.up k a c))

theorem vacuum (i j : Idx) :
    Tangent R (fun t => (S t).vacuum half ⟨4,0⟩ i j)
      (fun ε => (U ε).vacuum (1/2) 4 i j) := by
  have h4 : Tangent R (fun _ => ⟨4,0⟩) (fun _ => 4) :=
    Tangent.const R (x := 4) (by rw [Scalar.val_nat]; norm_num)
  unfold Tensor.vacuum
  refine Tangent.add ?_ (h4.mul (h.g i j))
  exact Tangent.sum fun a => Tangent.sum fun c => (h.inv a c).mul (h.riemann a i c j)

end Along

#print axioms Along.riemann
#print axioms Along.vacuum
end PC3461.Evans.Symbol
