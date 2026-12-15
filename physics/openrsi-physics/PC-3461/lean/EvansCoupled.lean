import EvansGaugeSymbol

/-! Differentiate the curvature expression with the physical and gauge
variations inserted simultaneously. Both inverse variations must be
taken at the same background metric. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
noncomputable section
namespace PC3461.Evans.Symbol

abbrev Terms := Dir → Var Scalar

def effect (R : Response) (a : Terms) := R.weigh fun t => (a t).change
def atBase (R : Response) (a : Terms) (x : ℝ) := ∀ t, (a t).base.val R.p = x

theorem effect_mul (R : Response) {a b : Terms} {x y : ℝ}
    (ha : atBase R a x) (hb : atBase R b y) :
    effect R (fun t => a t * b t) = effect R a * y + x * effect R b := by
  change R.weigh (fun t => (a t).change * (b t).base + (a t).base * (b t).change) = _
  unfold atBase at ha hb
  simp only [effect,Response.weigh,Scalar.val_add,Scalar.val_mul,ha,hb]
  rw [mul_assoc,mul_left_comm x,← mul_add,sum_mul,mul_sum _ _ x,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

structure Coupled (R S : Response) (a b : Terms) (u : ℝ → ℝ) : Prop where
  left : atBase R a (u 0)
  right : atBase S b (u 0)
  hd : HasDerivAt u (effect R a + effect S b) 0

namespace Coupled
variable {R S : Response} {a b c d : Terms} {u v : ℝ → ℝ}

theorem add (hu : Coupled R S a b u) (hv : Coupled R S c d v) :
    Coupled R S (fun t => a t + c t) (fun t => b t + d t) (fun e => u e + v e) := by
  refine ⟨fun t => congrArg₂ (· + ·) (hu.left t) (hv.left t),
    fun t => congrArg₂ (· + ·) (hu.right t) (hv.right t),(hu.hd.add hv.hd).congr_deriv ?_⟩
  have he (T : Response) (x y : Terms) :
      effect T (fun t => x t + y t) = effect T x + effect T y := by
    change T.weigh (fun t => (x t).change + (y t).change) = _
    simp only [effect,Response.weigh,Scalar.val_add,add_mul,sum_add_distrib,mul_add]
  rw [he,he]
  ring

theorem sub (hu : Coupled R S a b u) (hv : Coupled R S c d v) :
    Coupled R S (fun t => a t - c t) (fun t => b t - d t) (fun e => u e - v e) := by
  refine ⟨fun t => ?_,fun t => ?_,(hu.hd.sub hv.hd).congr_deriv ?_⟩
  · change ((a t).base - (c t).base).val R.p = _
    rw [Scalar.val_sub,hu.left t,hv.left t]
  · change ((b t).base - (d t).base).val S.p = _
    rw [Scalar.val_sub,hu.right t,hv.right t]
  have he (T : Response) (x y : Terms) :
      effect T (fun t => x t - y t) = effect T x - effect T y := by
    change T.weigh (fun t => (x t).change - (y t).change) = _
    simp only [effect,Response.weigh,Scalar.val_sub,sub_mul,sum_sub_distrib,mul_sub]
  rw [he,he]
  ring

theorem mul (hu : Coupled R S a b u) (hv : Coupled R S c d v) :
    Coupled R S (fun t => a t * c t) (fun t => b t * d t) (fun e => u e * v e) := by
  refine ⟨fun t => congrArg₂ (· * ·) (hu.left t) (hv.left t),
    fun t => congrArg₂ (· * ·) (hu.right t) (hv.right t),(hu.hd.mul hv.hd).congr_deriv ?_⟩
  rw [effect_mul R hu.left hv.left,effect_mul S hu.right hv.right]
  ring

theorem sum {f g : Dir → Idx → Var Scalar} {h : ℝ → Idx → ℝ}
    (ha : ∀ i, Coupled R S (fun t => f t i) (fun t => g t i) (fun ε => h ε i)) :
    Coupled R S (fun t => add5 (f t)) (fun t => add5 (g t)) (fun ε => add5 (h ε)) :=
  ((((ha 0).add (ha 1)).add (ha 2)).add (ha 3)).add (ha 4)

theorem const (R S : Response) {x : Scalar} {v : ℝ} (hx : ∀ p, x.val p = v) :
    Coupled R S (fun _ => ⟨x,0⟩) (fun _ => ⟨x,0⟩) (fun _ => v) := by
  refine ⟨fun _ => hx R.p,fun _ => hx S.p,?_⟩
  simp only [effect,Response.weigh,Scalar.val_zero,zero_mul,sum_const_zero,mul_zero,add_zero]
  exact hasDerivAt_const _ _

theorem line (R S : Response) (hp : S.p = R.p) (x : Scalar) (a b : Dir → Scalar) :
    Coupled R S (fun t => ⟨x,a t⟩) (fun t => ⟨x,b t⟩)
      (fun e => R.line x a e + e * S.weigh b) := by
  refine ⟨fun _ => by simp [Response.line],fun _ => by simp [Response.line,hp],?_⟩
  exact ((Tangent.line R x a).2.add
    ((hasDerivAt_id' (0:ℝ)).mul_const (S.weigh b))).congr_deriv (by rw [one_mul]; rfl)

end Coupled

structure Combined (R S : Response) (U : ℝ → Tensor ℝ) : Prop where
  g : ∀ i j, Coupled R S (fun t => (variation t).g i j)
    (fun t => (lieVariation t).g i j) (fun ε => (U ε).g i j)
  inv : ∀ i j, Coupled R S (fun t => (variation t).inv i j)
    (fun t => (lieVariation t).inv i j) (fun ε => (U ε).inv i j)
  d : ∀ a i j, Coupled R S (fun t => (variation t).d a i j)
    (fun t => (lieVariation t).d a i j) (fun ε => (U ε).d a i j)
  dd : ∀ a b i j, Coupled R S (fun t => (variation t).dd a b i j)
    (fun t => (lieVariation t).dd a b i j) (fun ε => (U ε).dd a b i j)

namespace Combined
variable {R S : Response} {U : ℝ → Tensor ℝ} (h : Combined R S U)
open Along

theorem half_pair (R S : Response) : Coupled R S (fun _ => half) (fun _ => half)
    (fun _ => 1/2) :=
  Coupled.const R S (x := Scalar.rat 1 2) (by intro p; norm_num)

include h
theorem low (a b c : Idx) :
    Coupled R S (fun t => (variation t).low half a b c)
      (fun t => (lieVariation t).low half a b c) (fun ε => (U ε).low (1/2) a b c) :=
  (half_pair R S).mul (((h.d b a c).add (h.d c a b)).sub (h.d a b c))

theorem up (a b c : Idx) :
    Coupled R S (fun t => (variation t).up half a b c)
      (fun t => (lieVariation t).up half a b c) (fun ε => (U ε).up (1/2) a b c) := by
  unfold Tensor.up
  exact Coupled.sum fun k => (h.inv a k).mul (h.low k b c)

theorem riemann (a b c d : Idx) :
    Coupled R S (fun t => (variation t).riemann half a b c d)
      (fun t => (lieVariation t).riemann half a b c d)
      (fun ε => (U ε).riemann (1/2) a b c d) := by
  unfold Tensor.riemann
  refine Coupled.add ((half_pair R S).mul ((((h.dd b c a d).add (h.dd a d b c)).sub
    (h.dd b d a c)).sub (h.dd a c b d))) ?_
  exact Coupled.sum fun k => ((h.low k b c).mul (h.up k a d)).sub
    ((h.low k b d).mul (h.up k a c))

theorem vacuum (i j : Idx) :
    Coupled R S (fun t => (variation t).vacuum half ⟨4,0⟩ i j)
      (fun t => (lieVariation t).vacuum half ⟨4,0⟩ i j)
      (fun ε => (U ε).vacuum (1/2) 4 i j) := by
  have h4 := Coupled.const R S (x := 4) (v := 4) (by intro p; rw [Scalar.val_nat]; norm_num)
  unfold Tensor.vacuum
  refine Coupled.add ?_ (h4.mul (h.g i j))
  exact Coupled.sum fun a => Coupled.sum fun c => (h.inv a c).mul (h.riemann a i c j)

end Combined
#print axioms Combined.vacuum
end PC3461.Evans.Symbol
