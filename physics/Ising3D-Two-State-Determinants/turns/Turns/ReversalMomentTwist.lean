import Turns.ReversalMomentQuot
import Turns.ReversalMomentAxisLaurent

/-! # Homogeneity for parameter weight -/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor
open AddMonoidAlgebra (single)
open scoped LaurentPolynomial Polynomial

variable {K : Type*} [Field K]

def α (z : K) : Ph K := single 0 z

theorem α_mul (i : Ix) (z a : K) :
    α z * single i a = single i (z*a) := by
  rw [α,AddMonoidAlgebra.single_mul_single,zero_add]

theorem α_pow (z : K) (n : ℕ) : α z ^ n = α (z^n) := by
  rw [α,AddMonoidAlgebra.single_pow,smul_zero,α]

def twist (z : K) (hz : z ≠ 0) : Ph K →+* Ph K :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap K (Ph K))
    { toFun := fun m : Multiplicative Ix => single m.toAdd (z ^ m.toAdd.1)
      map_one' := by
        change single 0 (z^(0:ℤ)) = (1 : Ph K)
        rw [zpow_zero]
        rfl
      map_mul' := by
        intro i j
        rw [AddMonoidAlgebra.single_mul_single, ← zpow_add₀ hz]
        rfl } (fun _ _ => Commute.all _ _)

theorem twist_single (z : K) (hz : z ≠ 0) (i : Ix) (a : K) :
    twist z hz (single i a) = single i (z^i.1 * a) := by
  rw [twist,AddMonoidAlgebra.liftNCRingHom_single,mul_comm (z^i.1)]
  exact α_mul i a (z^i.1)

theorem twist_scalar (z : K) (hz : z ≠ 0) (x : K) :
    PowerSeries.map (twist z hz) (scalar x) = scalar x := by
  rw [scalar,map_mul,map_X,map_C,twist_single,Prod.fst_zero,zpow_zero,one_mul]

theorem twist_v (z : K) (hz : z ≠ 0) (i : Ix) :
    PowerSeries.map (twist z hz) (v i) = C (α (z^i.1)) * v i := by
  rw [v,map_C,twist_single,← map_mul,α_mul]


theorem cw (z x : K) : C (α z) * scalar x = scalar (z*x) := by
  rw [scalar,← mul_assoc,← map_mul,α_mul,scalar]

theorem twist_symbol (z : K) (hz : z ≠ 0) (x j q p e g b : K) :
    PowerSeries.map (twist z hz) (symbol x j q p e g b) =
      symbol x j q (z^2*p) (z^2*e) (z^2*g) (z*b) := by
  have ax (i : Fin 3) : (axis i).1 = 0 := by fin_cases i <;> rfl
  have hα : α (1:K) = 1 := rfl
  have hw (x : K) : (C (α z) * w)^2 * scalar x = w^2 * scalar (z^2*x) := by
    rw [mul_pow,← map_pow,α_pow,mul_comm _ (w^2),mul_assoc,cw]
  have hb : C (α z) * w * scalar b = w * scalar (z*b) := by rw [mul_comm _ w,mul_assoc,cw]
  have hτ : PowerSeries.map (twist z hz) τ = τ := by
    rw [τ,twist_v,zpow_zero,hα,map_one,one_mul]
  have hD (i) : PowerSeries.map (twist z hz) (D i) = D i := by
    rw [D,twist_v,ax,zpow_zero,hα,map_one,one_mul]
  have hi (i) : PowerSeries.map (twist z hz) (invD i) = invD i := by
    rw [invD,twist_v,Prod.fst_neg,ax,neg_zero,zpow_zero,hα,map_one,one_mul]
  have hw' : PowerSeries.map (twist z hz) w = C (α z) * w := by rw [w,twist_v,zpow_one]
  simp only [symbol, numerator, core,Hn,Un,Dx,Wn,Δ,map_add,map_mul,
    map_sub,map_pow,map_one,map_ofNat,twist_scalar,hτ,hD,hi,hw',hw,hb]

variable [CharZero K]

theorem twist_log (z : K) (hz : z ≠ 0) (x j q p e g b : K) (m : ℕ) :
    twist z hz (coeff m (logOf (symbol x j q p e g b))) =
      coeff m (logOf (symbol x j q (z^2*p) (z^2*e) (z^2*g) (z*b))) := by
  have h (x j q p e g b : K) :=
    Axis.coeff_log_complement (1 - symbol x j q p e g b) (by simp [symbol_const]) m
  simp only [sub_sub_cancel] at h
  rw [h,h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,RingHom.map_rat_algebraMap,← PowerSeries.coeff_map,
    map_pow,map_sub,map_one,twist_symbol]

def atPole (k : ℕ) : Ph K →+ K where
  toFun F := (-(1:K)/3) * (project F).coeff (-(k:ℤ))
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem mul_C_coeff (z : K) (l : K[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C z * l).coeff k = z * l.coeff k := by
  rw [show LaurentPolynomial.C z = single (0:ℤ) z by rfl,
    AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

theorem pole_scalar (i : Ix) (s a : K) (k : ℕ) :
    atPole k (single i (s*a)) = s * atPole k (single i a) := by
  simp only [atPole, AddMonoidHom.coe_mk, ZeroHom.coe_mk, project_single,
    mul_C_coeff]
  ring

def weightPoly (k : ℕ) (F : Ph K) : K[X] :=
  ∑ i ∈ F.coeff.support, Polynomial.monomial i.1.toNat (atPole k (single i (F.coeff i)))

theorem eval_weightPoly (k : ℕ) (F : Ph K) (hF : Good F) (z : K) (hz : z ≠ 0) :
    (weightPoly k F).eval z = atPole k (twist z hz F) := by
  have he : ∑ i ∈ F.coeff.support, single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single F
  conv_rhs => rw [← he,map_sum,map_sum]
  rw [weightPoly, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval_monomial,twist_single,pole_scalar,← zpow_natCast,
    Int.toNat_of_nonneg (hF i hi).1,mul_comm]

end Turns.ReversalMoment.Cone
