import Turns.ReversalPolesBridge
import Turns.ReversalStraightMarkRows

/-!
# Specialization of the marked tensor in the weighted Laurent ring

Only inactive axes carry the Laurent denominator $1+x-W_j$.
The active phases have an explicit unit lift, with inverse carrying
one negative unit of the longitudinal degree.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries
open scoped LaurentPolynomial
variable (K : Type*) [CommRing K]

theorem inactive_unit (i : Fin 3) : IsUnit (1 + (x K).val - W K i) := by
  let z : Phase K := ProjectionMoments.V i + ProjectionMoments.W i
  have h : IsUnit (1 + (X : PowerSeries (Phase K))^2 - C z*X) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have e := h.map (HahnSeries.ofPowerSeries ℤ (Phase K))
  rw [map_sub,map_add,map_one,map_pow,map_mul,HahnSeries.ofPowerSeries_X,
    HahnSeries.ofPowerSeries_C,HahnSeries.C_apply,pow_two,HahnSeries.single_mul_single,
    HahnSeries.single_mul_single,mul_one,mul_one,zero_add] at e
  exact e

def markAxis (m : ℕ) (i : Fin 3) : (LaurentSeries (Phase K))ˣ :=
  if i.val < m then 1 else (inactive_unit K i).unit

theorem markAxis_val (m : ℕ) (i : Fin 3) :
    (markAxis K m i).val = if i.val < m then 1 else 1+(x K).val-W K i := by
  unfold markAxis
  split <;> rfl

def markParam (i : Fin 6) : Graded (Phase K) :=
  if hi : i.val < 5 then C (param K ⟨i.val,hi⟩) else X

def markU (i : Fin 3) : (LaurentSeries (Phase K))ˣ :=
  ⟨U K i,Ui K i,U_mul_Ui K i,Ui_mul_U K i⟩

def markPhasePowers : Multiplicative ProjectionMoments.Exponents →* LaurentSeries (Phase K) where
  toFun d := (markU K 0 ^ d.toAdd.1).val * (markU K 1 ^ d.toAdd.2.1).val *
    (markU K 2 ^ d.toAdd.2.2).val
  map_one' := by simp
  map_mul' d e := by
    simp only [show (d*e).toAdd = d.toAdd+e.toAdd from rfl,Prod.fst_add,Prod.snd_add,
      zpow_add,Units.val_mul]
    ring

def markPhase : Mark.Projection.Coeff K →+* LaurentSeries (Phase K) :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.eval₂ (scal K) (x K))
    (markPhasePowers K) (fun _ _ => Commute.all _ _)

theorem markPhase_single (e : ProjectionMoments.Exponents) (p : K[T;T⁻¹]) :
    markPhase K (AddMonoidAlgebra.single e p) = LaurentPolynomial.eval₂ (scal K) (x K) p *
      ((markU K 0 ^ e.1).val * (markU K 1 ^ e.2.1).val * (markU K 2 ^ e.2.2).val) := by
  erw [markPhase,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem markPhase_const (p : K[T;T⁻¹]) :
    markPhase K (ProjectionMoments.const p) = LaurentPolynomial.eval₂ (scal K) (x K) p := by
  simp [ProjectionMoments.const,markPhase_single]

theorem markPhase_V (i : Fin 3) :
    markPhase K (ProjectionMoments.V i) = U K i := by
  rw [ProjectionMoments.V,markPhase_single]
  fin_cases i <;> simp [ProjectionMoments.axis,markU]

theorem markPhase_W (i : Fin 3) :
    markPhase K (ProjectionMoments.W i) = Ui K i := by
  rw [ProjectionMoments.W,markPhase_single]
  fin_cases i <;> simp [ProjectionMoments.axis,markU]

def markPowers (m : ℕ) : Multiplicative Mark.Deg →* Graded (Phase K) where
  toFun d := (∏ i, markParam K i ^ d.toAdd.1 i) *
    C ((1-(x K).val)^d.toAdd.2.1 * ∏ j, (markAxis K m j ^ d.toAdd.2.2 j).val)
  map_one' := by simp
  map_mul' d e := by
    simp only [show (d*e).toAdd = d.toAdd+e.toAdd from rfl,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,pow_add,zpow_add,Units.val_mul,Finset.prod_mul_distrib,map_mul]
    ring

def markEval (m : ℕ) : Mark.Rep (Mark.Projection.Coeff K) →+* Graded (Phase K) :=
  AddMonoidAlgebra.liftNCRingHom (C.comp (markPhase K))
    (markPowers K m) (fun _ _ => Commute.all _ _)

def marked (A : Type*) [Field A] (m N t : ℕ) : Graded (Phase A) :=
  markEval A m (Mark.Projection.raw A m N t)

theorem markEval_single (m : ℕ) (d : Mark.Deg) (b : Mark.Projection.Coeff K) :
    markEval K m (AddMonoidAlgebra.single d b) =
      C (markPhase K b) * ((∏ i, markParam K i ^ d.1 i) *
        C ((1-(x K).val)^d.2.1 * ∏ j, (markAxis K m j ^ d.2.2 j).val)) := by
  erw [markEval,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

variable (m : ℕ)
theorem markEval_C (b : Mark.Projection.Coeff K) :
    markEval K m (Mark.C b) = C (markPhase K b) := by simp [Mark.C,markEval_single]

theorem markEval_C_const (p : K[T;T⁻¹]) :
    markEval K m (Mark.C (ProjectionMoments.const p)) =
      C (LaurentPolynomial.eval₂ (scal K) (x K) p) := by rw [markEval_C,markPhase_const]

theorem markEval_C_V (i : Fin 3) :
    markEval K m (Mark.C (ProjectionMoments.V i)) = C (U K i) := by rw [markEval_C,markPhase_V]

theorem markEval_C_W (i : Fin 3) :
    markEval K m (Mark.C (ProjectionMoments.W i)) = C (Ui K i) := by rw [markEval_C,markPhase_W]

theorem markEval_tau : markEval K m Mark.tau = C (1-(x K).val) := by
  simp [Mark.tau,markEval_single]

theorem markEval_param (i : Fin 6) : markEval K m (Mark.param i) = markParam K i := by
  rw [Mark.param,markEval_single]
  simp only [map_one,one_mul,Pi.zero_apply,zpow_zero,Units.val_one,Finset.prod_const_one,
    pow_zero,mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem markEval_axis (i : Fin 3) (j : ℤ) :
    markEval K m (Mark.axis i j) = C (markAxis K m i ^ j).val := by
  rw [Mark.axis,markEval_single]
  simp only [map_one,one_mul,Pi.zero_apply,pow_zero,Finset.prod_const_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem markEval_axis_one (i : Fin 3) :
    markEval K m (Mark.axis i 1) = C (if i.val < m then 1 else 1+(x K).val-W K i) := by
  rw [markEval_axis,zpow_one,markAxis_val]

end Turns.Reversal.Straight.Flux
