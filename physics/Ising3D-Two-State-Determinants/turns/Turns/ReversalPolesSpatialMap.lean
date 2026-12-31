import Turns.ReversalPolesSpatialSquare
import Turns.ReversalProjectionMomentsCost

/-! # Evaluating Laurent phase monomials in the bond expansion -/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree ProjectionMoments
open scoped Polynomial

variable (K : Type*) [CommRing K]

def speed (j : ℤ) : L K := (inv K ^ 2) ^ j.toNat * (inc K X ^ 2) ^ (-j).toNat

theorem speed_zero : speed K 0 = 1 := by simp [speed]

theorem speed_clear (j : ℤ) :
    (inc K X ^ 2) ^ j.toNat * speed K j = (inc K X ^ 2) ^ (-j).toNat := by
  rw [speed, ← mul_assoc, ← mul_pow, ← mul_pow, X_inv, one_pow, one_pow, one_mul]

theorem speed_add (j k : ℤ) : speed K (j+k) = speed K j * speed K k := by
  let u := inc K X ^ 2
  have hu : IsUnit u := (X_unit K).pow _
  apply ((hu.pow (j+k).toNat).mul ((hu.pow j.toNat).mul (hu.pow k.toNat))).mul_left_cancel
  rw [mul_assoc _ _ (speed K j * speed K k), mul_mul_mul_comm (u ^ j.toNat),
    speed_clear, speed_clear, mul_comm (u ^ (j+k).toNat), mul_assoc, speed_clear]
  unfold u
  simp only [← pow_add]
  congr 1
  omega

def axisPower (i : Fin 3) (j : ℤ) : L3 K :=
  extRing K (speed K j) * inc3 K (ax i (symPhase K j))

theorem axisPower_zero (i : Fin 3) : axisPower K i 0 = 1 := by
  rw [axisPower, speed_zero, map_one, phase_zero, map_one, map_one, one_mul]

theorem axisPower_add (i : Fin 3) (a b : ℤ) :
    axisPower K i (a+b) = axisPower K i a * axisPower K i b := by
  simp only [axisPower,speed_add,symPhase_add,map_mul]
  ring

def powers : Multiplicative Exponents →* L3 K where
  toFun e := axisPower K 0 e.toAdd.1 * axisPower K 1 e.toAdd.2.1 * axisPower K 2 e.toAdd.2.2
  map_one' := by simp [axisPower_zero]
  map_mul' a b := by
    simp only [show (a*b).toAdd = a.toAdd+b.toAdd from rfl, Prod.fst_add, Prod.snd_add, axisPower_add]
    ring

def value : K[X] →+* L K :=
  Polynomial.eval₂RingHom ((inc K).comp C) (inv K ^ 2)

def eval : Phases K[X] →+* L3 K :=
  AddMonoidAlgebra.liftNCRingHom ((extRing K).comp (value K)) (powers K)
    fun _ _ => Commute.all _ _

theorem eval_single (e : Exponents) (r : K[X]) :
    eval K (AddMonoidAlgebra.single e r) =
      extRing K (value K r) * (axisPower K 0 e.1 * axisPower K 1 e.2.1 * axisPower K 2 e.2.2) := by
  erw [eval,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem eval_const (r : K[X]) : eval K (const r) = extRing K (value K r) := by
  rw [const,eval_single]
  simp [axisPower_zero]

theorem eval_C (r : K) : eval K (const (Polynomial.C r)) = inc3 K (scalar K r) := by
  rw [eval_const,value,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    RingHom.comp_apply,extRing_inc,emb,map_C]
  rfl

theorem eval_X : eval K (const Polynomial.X) = inv3 K ^ 2 := by
  rw [eval_const,value,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,map_pow,extRing_inv]

theorem eval_V (i : Fin 3) : eval K (V i) = inv3 K ^ 2 * inc3 K (ax i Y) := by
  have he : speed K 1 = inv K ^ 2 := by simp [speed]
  have hu (j : Fin 3) : axisPower K j 1 = inv3 K ^ 2 * inc3 K (ax j Y) := by
    rw [axisPower,he,map_pow,extRing_inv,phase_unit]
  rw [V,eval_single]
  fin_cases i <;> simp [axis,axisPower_zero,hu]

theorem eval_W (i : Fin 3) : eval K (W i) = inc3 K X ^ 2 * inc3 K (ax i Yinv) := by
  have he : speed K (-1) = inc K X ^ 2 := by simp [speed]
  have hu (j : Fin 3) : axisPower K j (-1) = inc3 K X ^ 2 * inc3 K (ax j Yinv) := by
    rw [axisPower,he,map_pow,extRing_X,phase_inverse]
  rw [W,eval_single]
  fin_cases i <;> simp [axis,axisPower_zero,hu]

end Turns.Reversal.Spatial
