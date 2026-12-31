import Turns.AxisLog
import Turns.ReversalMomentAxisPair
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Logarithmic pair projection

Extract the part with strictly positive powers of both inverse denominators,
sending each power r>0 to the central binomial coefficient at r−1. The
calculation is coefficientwise in the parameter variable and works at all
orders. The result has an integral form independent of the rational scalars
used for the logarithm.
-/

noncomputable section
namespace Turns.ReversalMoment

open PowerSeries Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def wt (R : Type*) [CommRing R] (r : ℕ) : R :=
  if r = 0 then 0 else (Nat.centralBinom (r-1) : R)

def Projection (ι : R →+* S) (L : S →+ R) (x y : S) : Prop :=
  ∀ u : R, ∀ r s : ℕ, L (ι u * x^r * y^s) = u * wt R r * wt R s

variable {ι : R →+* S} {L : S →+ R} {x y : S}

def pole (x : S) (a : S⟦X⟧) : S⟦X⟧ := C x * (mk 1 : S⟦X⟧).subst (C x * a)

theorem pole_cancel (x : S) {a : S⟦X⟧} (ha : constantCoeff a = 0) :
    (1 - C x * a) * pole x a = C x := by
  have h : HasSubst (C x * a) := .of_constantCoeff_zero' (by simp [ha])
  have hf := congrArg (subst (C x * a)) (mk_one_mul_one_sub_eq_one S)
  rw [subst_mul h, subst_sub h, subst_X h, ← coe_substAlgHom h, map_one, coe_substAlgHom h] at hf
  rw [pole, mul_left_comm, mul_comm (1 - _), hf, mul_one]

private theorem subst_trunc {a : S⟦X⟧} (ha : constantCoeff a = 0) (f : S⟦X⟧) (k : ℕ) :
    coeff k (f.subst a) = ∑ r ∈ range (k+1), coeff r f * coeff k (a^r) := by
  rw [coeff_subst' (.of_constantCoeff_zero' ha),
      finsum_eq_sum_of_support_subset _ (s := range (k+1))]
  · simp only [smul_eq_mul]
  · intro r hr
    simp only [Finset.mem_coe, mem_range]
    by_contra! h
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr ha
    apply hr
    dsimp only
    rw [hg, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

private theorem pole_coeff (ι : R →+* S) (x : S) {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (n k : ℕ) :
    coeff k ((pole x (PowerSeries.map ι a))^(n+1)) =
      ∑ r ∈ range (k+1), ι ((Nat.choose (n+r) r : R) * coeff k (a^r)) * x^(n+r+1) := by
  have h : constantCoeff (C x * PowerSeries.map ι a) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map ι a),
      coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_zero, mul_zero]
  rw [pole, mul_pow, ← map_pow, coeff_C_mul,
    ← subst_pow (.of_constantCoeff_zero' h), mk_one_pow_eq_mk_choose_add,
    subst_trunc h, mul_sum]
  apply sum_congr rfl
  intro r _
  have hc : Nat.choose (n+r) n = Nat.choose (n+r) r := by
    rw [← Nat.choose_symm (Nat.le_add_left r n), Nat.add_sub_cancel]
  rw [coeff_mk, hc, mul_pow, ← map_pow, coeff_C_mul, ← map_pow, coeff_map, map_mul,
    map_natCast, pow_succ, pow_succ, pow_add]
  ring

private theorem axis_coeff {a : R⟦X⟧} (ha : constantCoeff a = 0) (n k : ℕ) :
    coeff k ((axisA R n).subst a) =
      ∑ r ∈ range (k+1), ((Nat.choose (n+r) r : R) * coeff k (a^r)) * wt R (n+r+1) := by
  rw [subst_trunc ha]
  apply sum_congr rfl
  intro r _
  rw [axisA, coeff_mk, axisNum, Nat.cast_mul, wt, ite_eq_right (by omega), Nat.add_sub_cancel]
  ring

theorem Projection.scaled (h : Projection ι L x y) {a : R⟦X⟧}
    (ha : constantCoeff a = 0) (V : R⟦X⟧) (n k : ℕ) :
    L (coeff k (((PowerSeries.map ι V)^2 * pole x (PowerSeries.map ι a) *
        pole y (PowerSeries.map ι a))^(n+1))) =
      coeff k (V^(2*(n+1)) * (axisA R n).subst a * (axisA R n).subst a) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← map_pow, coeff_mul, map_sum, coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [coeff_mul, pole_coeff ι y ha, coeff_mul, axis_coeff ha, sum_mul, sum_mul, map_sum]
  apply sum_congr rfl
  intro pq _
  rw [coeff_map, pole_coeff ι x ha, axis_coeff ha]
  simp only [mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [← mul_assoc, ← mul_assoc, mul_right_comm _ (x^_) (ι _), ← map_mul, ← map_mul, h]
  ring

/-- The product of the two active denominators minus the cross term. -/
def symbol (x y : S) (a V : S⟦X⟧) : S⟦X⟧ :=
  (1 - C x * a) * (1 - C y * a) - V^2 * C x * C y

theorem symbol_factor (x y : S) {a : S⟦X⟧} (ha : constantCoeff a = 0) (V : S⟦X⟧) :
    symbol x y a V = (1 - C x * a) * (1 - C y * a) *
      (1 - V^2 * pole x a * pole y a) := by
  rw [symbol]
  conv_rhs => rw [mul_sub, mul_one]
  congr 1
  conv_lhs => rw [← pole_cancel x ha, ← pole_cancel y ha]
  ring

variable [Algebra ℚ R] [Algebra ℚ S]

private theorem divided {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (V : R⟦X⟧) (n k : ℕ) :
    (1 / (↑(n+1) : ℚ)) • coeff k (V * (axisA R n).subst a * (axisA R n).subst a) =
      coeff k (V * (axisA R n).subst a * (axisB R n).subst a) := by
  have he : (axisA R n).subst a = C ((n:R)+1) * (axisB R n).subst a := by
    rw [← axis_exact, subst_mul (.of_constantCoeff_zero' ha), subst_C]
    rfl
  have hq : (↑(n+1) : ℚ) ≠ 0 := by positivity
  nth_rw 2 [he]
  rw [mul_left_comm _ (C _), coeff_C_mul,
    show (n:R)+1 = algebraMap ℚ R (↑(n+1) : ℚ) by simp, ← Algebra.smul_def,
    smul_smul, div_mul_cancel₀ _ hq, one_smul]

private theorem pure_projection (ι : R →+* S) (L : S →+ R) (z : S)
    (h : ∀ u : R, ∀ r : ℕ, L (ι u * z^r) = 0)
    {a : R⟦X⟧} (ha : constantCoeff a = 0) (k : ℕ) :
    L (coeff k (logOf (1 - C z * PowerSeries.map ι a))) = 0 := by
  have hf : constantCoeff (C z * PowerSeries.map ι a) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map ι a),
      coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_zero, mul_zero]
  rw [Axis.coeff_log_complement _ hf, map_sum]
  apply sum_eq_zero
  intro n _
  rw [← Algebra.smul_def, map_rat_smul, mul_pow, ← map_pow, coeff_C_mul,
    ← map_pow, coeff_map, mul_comm (z^n), h, smul_zero]

theorem Projection.log_symbol (h : Projection ι L x y) {a V : R⟦X⟧}
    (ha : constantCoeff a = 0) (hv : constantCoeff V = 0) (k : ℕ) :
    L (coeff k (-logOf (symbol x y (PowerSeries.map ι a) (PowerSeries.map ι V)))) =
      ∑ n ∈ range k, coeff k
        (V^(2*(n+1)) * (axisA R n).subst a * (axisB R n).subst a) := by
  have ha' : constantCoeff (PowerSeries.map ι a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_zero]
  have hv' : constantCoeff (PowerSeries.map ι V) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hv, map_zero]
  have hx : ∀ u : R, ∀ r : ℕ, L (ι u * x^r) = 0 := by
    intro u r
    simpa [wt] using h u r 0
  have hy : ∀ u : R, ∀ r : ℕ, L (ι u * y^r) = 0 := by
    intro u r
    simpa [wt] using h u 0 r
  rw [symbol_factor x y ha', Axis.logOf_mul _ _ (by simp [ha']) (by simp [hv']),
    Axis.logOf_mul _ _ (by simp [ha']) (by simp [ha']), map_neg, map_neg, map_add,
    map_add, map_add, map_add, pure_projection ι L x hx ha, pure_projection ι L y hy ha,
    zero_add, zero_add, Axis.coeff_log_complement _ (by simp [hv']), sum_range_succ']
  simp only [Nat.cast_zero, div_zero, map_zero, zero_mul, add_zero, map_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  rw [← Algebra.smul_def, map_rat_smul, ← neg_smul, ← neg_div, neg_neg, h.scaled ha,
    divided ha]

abbrev PairVars (R : Type*) [CommRing R] := AddMonoidAlgebra R (ℕ × ℕ)

def mapVars (R : Type*) [CommRing R] : R →+* PairVars R := AddMonoidAlgebra.singleZeroRingHom

def leftVar (R : Type*) [CommRing R] : PairVars R := AddMonoidAlgebra.single (1,0) 1

def rightVar (R : Type*) [CommRing R] : PairVars R := AddMonoidAlgebra.single (0,1) 1

def pairProj (R : Type*) [CommRing R] : PairVars R →+ R :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id R) fun a => wt R a.toAdd.1 * wt R a.toAdd.2

theorem projection_vars (R : Type*) [CommRing R] :
    Projection (mapVars R) (pairProj R) (leftVar R) (rightVar R) := by
  intro u r s
  change pairProj R (AddMonoidAlgebra.single 0 u * leftVar R ^ r * rightVar R ^ s) = _
  rw [leftVar, rightVar, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      pairProj, AddMonoidAlgebra.liftNC_single, zero_add, one_pow, one_pow,
      mul_one, mul_one, Prod.smul_mk, Prod.smul_mk]
  simp [mul_assoc]

/-- Raw integral form of the pair sum, without the inactive phase projection. -/
def sumPair (a V : R⟦X⟧) (k : ℕ) : R :=
  ∑ n ∈ range k, coeff k
    (V^(2*(n+1)) * (axisA R n).subst a * (axisB R n).subst a)

theorem symbol_eq_sumPair {a V : R⟦X⟧} (ha : constantCoeff a = 0)
    (hv : constantCoeff V = 0) (k : ℕ) :
    pairProj R (coeff k (-logOf (symbol (leftVar R) (rightVar R)
      (PowerSeries.map (mapVars R) a) (PowerSeries.map (mapVars R) V)))) = sumPair a V k :=
  (projection_vars R).log_symbol ha hv k

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem map_sumPair (ρ : R →+* S) {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (V : R⟦X⟧) (k : ℕ) :
    ρ (sumPair a V k) = sumPair (PowerSeries.map ρ a) (PowerSeries.map ρ V) k := by
  have hA (n : ℕ) : PowerSeries.map ρ (axisA R n) = axisA S n := by
    ext r
    rw [coeff_map, axisA, axisA, coeff_mk, coeff_mk, map_natCast]
  have hB (n : ℕ) : PowerSeries.map ρ (axisB R n) = axisB S n := by
    ext r
    rw [coeff_map, axisB, axisB, coeff_mk, coeff_mk, map_natCast]
  have hs (f : R⟦X⟧) : PowerSeries.map ρ (f.subst a) =
      (PowerSeries.map ρ f).subst (PowerSeries.map ρ a) :=
    map_subst (h := ρ) (.of_constantCoeff_zero' ha) f
  rw [sumPair, sumPair, map_sum]
  apply sum_congr rfl
  intro n _
  rw [← coeff_map, map_mul (PowerSeries.map ρ), map_mul (PowerSeries.map ρ),
      map_pow (PowerSeries.map ρ), hs, hs, hA, hB]

omit [Algebra ℚ R] in
/-- Integrality and reduction of the projected logarithm. R maps to a
rational algebra S (the logarithm) and a residue ring T (the reduction).
No division by n+1 takes place in R or T. -/
theorem log_lift {T : Type*} [CommRing T] (i : R →+* S) (ρ : R →+* T)
    {a V : R⟦X⟧} (ha : constantCoeff a = 0) (hv : constantCoeff V = 0) (k : ℕ) :
    ∃ u : R, i u = pairProj S (coeff k (-logOf (symbol (leftVar S) (rightVar S)
      (PowerSeries.map (mapVars S) (PowerSeries.map i a))
      (PowerSeries.map (mapVars S) (PowerSeries.map i V))))) ∧
      ρ u = sumPair (PowerSeries.map ρ a) (PowerSeries.map ρ V) k := by
  refine ⟨sumPair a V k, ?_, map_sumPair ρ ha V k⟩
  rw [map_sumPair i ha]
  symm
  apply symbol_eq_sumPair
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hv, map_zero]

end Turns.ReversalMoment
