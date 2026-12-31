import Turns.ReversalStraightGrowthLogAxes
import Turns.ReversalStraightLimitBond
import Turns.ReversalStraightNormFace
import Mathlib.Algebra.Polynomial.Roots

/-! # Signed projection over the valuation ring from the field identity

The row in the top-degree formula is twice the half-bond Euler
derivative. We keep the whole polynomial in the free energy variable
during the change of coefficient ring.
-/

namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Poles Boundary

variable {A K : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [NormedField K] [CharZero K]

theorem signed_transport (φ : A →+* K) (hφ : Function.Injective φ)
    (r D c : A) (F : ℕ → Polynomial A)
    (h : ∀ n : ℕ, 6 * (F n).map φ = coeff (2*n)
      (signed (Polynomial.C (φ r)) (Polynomial.C (φ D)) Polynomial.X (Polynomial.C (φ c)))) :
    6 * PowerSeries.expand 2 (by decide) (mk F) =
      signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) := by
  apply polynomial_signed_iff.mpr
  intro n
  apply Polynomial.map_injective _ hφ
  apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
  rw [h,signed_six,coeff_ofNat_mul,dividedPoly]
  change _ = 6 * Polynomial.mapRingHom φ (coeff (2*n) _)
  rw [← coeff_map,dividedEuler_map]
  simp

variable [IsUltrametricDist K] {Q : ℚ} {v : Point K} {P : Exp → ℕ → K} {y : K}

theorem signed_lift (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1) (r : integers K)
    (h : ∀ n : ℕ, 6 * face ((p.D:K)/2) (p.C:K) (p.R:K) (twice a) n = coeff (2*n)
      (signed (Polynomial.C (r:K)) (Polynomial.C (p.D:K)) Polynomial.X (Polynomial.C (p.C:K)))) :
    6 * bonds (pLift p h₃) p.C p.R (numerator a hy hg) =
      signed (Polynomial.C r) (Polynomial.C p.D) Polynomial.X (Polynomial.C p.C) := by
  refine signed_transport _ (integers K).subtype_injective r p.D p.C
    (face (pLift p h₃) p.C p.R (numerator a hy hg)) ?_
  intro n
  refine Eq.trans ?_ (h n)
  congr 1
  change Polynomial.mapRingHom (integers K).subtype _ = _
  simp only [face,mon,map_sum,map_mul,map_pow]
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
  rfl

theorem signed_eval (a : Input v P Q y) (hy : ‖y‖ < 1) (hg : Growth a.F)
    (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1) (r : integers K) (hr : r^2 = p.R)
    (h : ∀ (n : ℕ) (E : K), 6 * (∑ d ∈ top n, (2 * high a.F n d) *
         (((p.D:K)/2)^(d 0) * E^(d 1) * (p.C:K)^(d 2) * ((r:K)^2)^(d 5))) =
      coeff (2*n) (signed (r:K) (p.D:K) E (p.C:K))) :
    6 * bonds (pLift p h₃) p.C p.R (numerator a hy hg) =
      signed (Polynomial.C r) (Polynomial.C p.D) Polynomial.X (Polynomial.C p.C) := by
  refine signed_lift a hy hg p h₃ r fun n => Polynomial.funext fun E => ?_
  have hr' : (r:K)^2 = (p.R:K) := by rw [← hr]; rfl
  have hs := h n E
  rw [hr'] at hs
  change Polynomial.eval E _ = Polynomial.evalRingHom E (coeff _ _)
  rw [← coeff_map,signed_six,map_mul,map_ofNat,dividedEuler_map]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X,
    ← signed_six,← hs,Polynomial.eval_mul,Polynomial.eval_ofNat,face,
    Polynomial.eval_finsetSum,mon,Polynomial.eval_pow,twice]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

end Turns.Reversal.Straight.Infinity.Jet
