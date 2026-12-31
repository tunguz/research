import Turns.ReversalProjectionIdentify
import Turns.ReversalProjectionMap

/-!
# Recovering unprojected logarithm rows from the actual graded determinant

The successive coefficient extractions are in η, ℓ, ρ. Their sum selects
the corresponding total grading. No specialization η = 1 is used.
-/
noncomputable section
namespace Turns.Projection.Mixed
open PowerSeries Turns.Reversal.ProjectionMoments Pole.Explicit Turns.RepeatDegree
open Jet Jet.Face

variable {R : Type*} [CommRing R]
def slice (d : ℕ) (F : R⟦X⟧⟦X⟧) := coeff d (transpose R F)

theorem slice_coeff (d n : ℕ) (F : R⟦X⟧⟦X⟧) :
    coeff n (slice d F) = coeff d (coeff n F) := coeff_transpose _ _ _

theorem slice_local (M B : R) (m d : ℕ) {F : R⟦X⟧⟦X⟧}
    (h : Decay.Localized (Pole.D (C M) (C B) m) F) :
    Decay.Localized (Pole.D M B m) (slice d F) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,slice_regular ?_ d⟩
  rwa [Polynomial.map_pow,D_map]

theorem slice_mul (d : ℕ) (F : R⟦X⟧⟦X⟧) (g : R⟦X⟧) :
    slice d (F * PowerSeries.map C g) = slice d F * g := by
  rw [slice,map_mul,Pole.transpose_map_C,coeff_mul_C]
  rfl

variable [Algebra ℚ R] (M B P E Q : R)

def packed (N m : ℕ) :=
  nonnegative (C (C (C M))) (C (C (C B))) (C (C X)) (C X)
    (X*C (C (C P))) (X*C (C (C E))) (X*C (C (C Q))) N m

def row (m : ℕ) (i : Degree) :=
  slice i.2.2 (slice i.2.1 (slice i.1 (packed M B P E Q (i.1+i.2.1+i.2.2) m)))

theorem row_local (m : ℕ) (hm : m ≤ 3) (i : Degree) :
    Decay.Localized (Pole.D M B m) (row M B P E Q m i) := by
  apply slice_local
  apply slice_local
  apply slice_local
  exact nonnegative_local _ _ _ _ _ _ _ _ _ hm

theorem pure (m : ℕ) :
    row M B P E Q m (m,0,0) =
      slice m (nonnegative (C M) (C B) 0 0 (X*C P) (X*C E) (X*C Q) m m) := by
  let ψ := PowerSeries.map (Scale.cc R)
  have he : PowerSeries.map ψ (packed M B P E Q m m) =
      nonnegative (C M) (C B) 0 0 (X*C P) (X*C E) (X*C Q) m m := by
    rw [packed,origin_map]
    simp [ψ, Scale.cc]
  rw [← he]
  ext1 n
  simp only [Nat.add_zero,row,slice_coeff,coeff_map,ψ,Scale.cc,RingHom.comp_apply,coeff_zero_eq_constantCoeff_apply]

theorem linear :
    row M B P E Q 1 (1,0,0) * ↑(Decay.PoleGroup.factor M) =
      (↑(-(Polynomial.X*Polynomial.C P - Polynomial.C (2*E)*Polynomial.X^2) : Polynomial R) :
        R⟦X⟧) := by
  have h := linear_coeff (C M) (C B) (X*C P) (X*C E) (X*C Q)
  rw [pure,origin_one,← slice_mul]
  have hA : PowerSeries.map C (↑(Decay.PoleGroup.factor M) : R⟦X⟧) =
      (↑(Decay.PoleGroup.factor (C M)) : R⟦X⟧⟦X⟧) := by
    rw [← Polynomial.polynomial_map_coe]
    simp [Decay.PoleGroup.factor]
  rw [hA,h]
  simp only [slice,Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,
    Polynomial.coe_C,Polynomial.coe_pow,map_sub,map_neg,map_mul,map_pow,
    transpose_X,transpose_CX,transpose_CC,map_ofNat]
  ring_nf
  simp only [coeff_one_mul,constantCoeff_X,constantCoeff_C,map_mul,map_pow,coeff_X,
    ite_true,zero_mul,one_mul,mul_zero,zero_add,add_zero]

  simp [show (2 : Polynomial R⟦X⟧) = 1+1 by norm_num, show (2 : Polynomial R) = 1+1 by norm_num,
    Polynomial.coe_add,Polynomial.coe_one]

theorem square_raw :
    jet (Scale.data M B P E Q 0) 2 * (r₀ (C M) (C B) X)^2 =
      -X^2 * (C B*X*C P - (1-C M*X)*C Q - C E*X*(1-(C M-C B)*X))^2 := by
  let Δ := Scale.data M B P E Q 0
  have h := Face.mixed (Scale.cc R) Δ (by simp [Δ,Scale.cc,Scale.data])
    (by simp [Δ,Scale.cc,Scale.data]) (by simp [Δ,Scale.cc,Scale.data])
  rw [jet_two]
  simpa only [Δ,Scale.cc,Scale.data,RingHom.comp_apply,constantCoeff_C] using h

variable {K : Type*} [Field K] [CharZero K]

omit [Algebra ℚ R] in
theorem slice_pure (g : R⟦X⟧) (d : ℕ) :
    slice d (C X ^ d * PowerSeries.map C g) = g := by
  rw [slice_mul,slice,map_pow,transpose_CX,coeff_X_pow,ite_eq_left rfl,one_mul]

theorem square (M B P E Q : K) :
    row M B P E Q 2 (2,0,0) *
      ↑((Decay.PoleGroup.factor (M-B)*Decay.PoleGroup.factor (M+B))^2 : Polynomial K) =
      (↑(-Polynomial.X^2 * numerator M B P E Q ^2 : Polynomial K) : K⟦X⟧) := by
  have h := square_raw (C M) (C B) (X*C P) (X*C E) (X*C Q)
  rw [pure,origin_two,← slice_mul]
  have hA : PowerSeries.map C
      (↑((Decay.PoleGroup.factor (M-B)*Decay.PoleGroup.factor (M+B))^2 : Polynomial K) : K⟦X⟧) =
      (r₀ (C (C M)) (C (C B)) X)^2 := by
    simp only [Decay.PoleGroup.factor,Polynomial.coe_pow,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_add,
      Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X,map_pow,map_mul,map_sub,map_one,
      map_C,map_X,map_add,r₀]
  rw [hA,h]
  refine Eq.trans ?_ (slice_pure _ 2)
  congr 1
  simp only [numerator,Decay.PoleGroup.factor,Polynomial.coe_pow,Polynomial.coe_mul,
    Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X,
    map_pow,map_mul,map_sub,map_one,map_neg,map_C,map_X]
  ring

end Turns.Projection.Mixed
