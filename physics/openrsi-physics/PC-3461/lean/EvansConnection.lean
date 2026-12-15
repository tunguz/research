import EvansMetricPencil

/-! Check the lowered curvature formula against the coordinate formula
∂ₖΓᵏⱼᵢ − ∂ⱼΓᵏₖᵢ + ΓᵏₖₗΓˡⱼᵢ − ΓᵏⱼₗΓˡₖᵢ.
No use is made of the equations of motion in this calculation. -/
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace PC3461.Evans.Symbol

namespace Tensor

def lower (T : Tensor ℝ) := T.low (1/2)
def gamma (T : Tensor ℝ) := T.up (1/2)

def lowerD (T : Tensor ℝ) (k i j l : Idx) :=
  (1/2:ℝ) * (T.dd k j i l + T.dd k l i j - T.dd k i j l)

def adjusted (T : Tensor ℝ) (k i j l : Idx) :=
  T.lowerD k i j l - ∑ m, T.d k i m * T.gamma m j l

def gammaD (T : Tensor ℝ) (k i j l : Idx) :=
  ∑ a, T.inv i a * T.adjusted k a j l

def ric (T : Tensor ℝ) (i j : Idx) :=
  ∑ k, (T.gammaD k k j i - T.gammaD j k k i +
    ∑ l, (T.gamma k k l * T.gamma l j i - T.gamma k j l * T.gamma l k i))

structure Symm (T : Tensor ℝ) : Prop where
  inverse : ∀ a b, T.inv a b = T.inv b a
  first : ∀ a i j, T.d a i j = T.d a j i
  last : ∀ a b i j, T.dd a b i j = T.dd a b j i
  swap : ∀ a b i j, T.dd a b i j = T.dd b a i j

variable {T : Tensor ℝ} (h : T.Symm)
include h

theorem lower_sym (i j k : Idx) : T.lower i j k = T.lower i k j := by
  unfold lower low
  rw [h.first i j k,add_comm (T.d j i k)]

theorem gamma_sym (i j k : Idx) : T.gamma i j k = T.gamma i k j := by
  simp only [gamma, up, add5_real]
  exact sum_congr rfl fun a _ => congrArg (T.inv i a * ·) (lower_sym h a j k)

theorem compatible (i j k : Idx) : T.d i j k = T.lower j i k + T.lower k i j := by
  unfold lower low
  rw [h.first i k j,h.first j k i,h.first k j i]
  ring

theorem second_diff (a b c d : Idx) :
    (1/2:ℝ) * (T.dd b c a d + T.dd a d b c - T.dd b d a c - T.dd a c b d) =
      T.lowerD c a d b - T.lowerD d a c b := by
  unfold lowerD
  rw [h.swap c d a b,h.swap c b a d,h.swap d b a c,
    h.swap c a d b,h.swap d a c b,h.last a c d b,h.last a d c b]
  ring

theorem pair_swap (a b c d : Idx) :
    ∑ l, T.lower l b c * T.gamma l a d = ∑ l, T.lower l a d * T.gamma l b c := by
  simp only [gamma,up,add5_real,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [h.inverse l k]; unfold lower; ring

theorem lowered (a b c d : Idx) :
    T.riemann (1/2) a b c d =
      T.adjusted c a d b - T.adjusted d a c b +
      ∑ l, (T.lower a c l * T.gamma l d b - T.lower a d l * T.gamma l c b) := by
  rw [riemann,second_diff h,add5_real,adjusted,adjusted]
  rw [show ∀ x y z w u : ℝ, x - y - (z - w) + u = x - z + (w - y + u)
    from fun _ _ _ _ _ => by ring,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  change ∑ l, (T.lower l b c * T.gamma l a d - T.lower l b d * T.gamma l a c) = _
  rw [sum_sub_distrib,pair_swap h a b c d,pair_swap h a b d c,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [compatible h c a l,compatible h d a l,lower_sym h l c a,lower_sym h l d a,
    gamma_sym h l d b,gamma_sym h l c b]
  ring

theorem raised (k b c d : Idx) :
    ∑ a, T.inv k a * T.riemann (1/2) a b c d =
      T.gammaD c k d b - T.gammaD d k c b +
      ∑ l, (T.gamma k c l * T.gamma l d b - T.gamma k d l * T.gamma l c b) := by
  simp only [lowered h,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,gammaD]
  congr 1
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun a l => T.inv k a * (T.lower a d l * T.gamma l c b))]
  simp only [gamma,up,add5_real,sum_mul,lower,mul_assoc]

theorem standard (i j : Idx) :
    T.vacuum (1/2) 4 i j = T.ric i j + 4 * T.g i j := by
  simp only [vacuum,add5_real,ric]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← raised h k i k j]
  exact sum_congr rfl fun l _ => by rw [h.inverse l k]

end Tensor
#print axioms Tensor.standard
end PC3461.Evans.Symbol
