import Turns.ReversalProjectionProjectMul
import Turns.ReversalStraightGrowthDetFaceMap
import Turns.ReversalStraightGrowthRows

/-! # Substitution is a ring homomorphism on the bounded Laurent windows -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries Tensor
open scoped LaurentPolynomial PowerSeries

variable {K R : Type*} [CommRing K] [CommRing R]
    (φ : K →+* R) (x : Rˣ) (z : Fin 16 → R⟦X⟧)

theorem project_C (a : K[T;T⁻¹]) :
    project φ x z (MvPolynomial.C a) = lift φ x 0 a := by
  rw [MvPolynomial.C_apply, project_monomial]
  simp [wd]

theorem project_one : project φ x z 1 = 1 := by
  rw [← map_one MvPolynomial.C,project_C,lift_one,pow_zero]

theorem project_X (i : Fin 16) :
    project φ x z (MvPolynomial.X i) = X ^ wd (Finsupp.single i 1) * z i := by
  rw [MvPolynomial.X,project_monomial,lift_one,Finsupp.prod_single_index (by simp),pow_one]

theorem project_Y (i : Fin 16) (hi : wd (Finsupp.single i 1) = 1) :
    project φ x z (MvPolynomial.C (Y K) * MvPolynomial.X i) = C x.val * z i := by
  rw [MvPolynomial.C_mul_X_eq_monomial,project_monomial,hi,lift_y,
    Finsupp.prod_single_index (by simp),pow_one]

theorem project_ratio :
    project φ x z (ratio K) = -(C x.val) * ((units x)⁻¹).val := by
  rw [ratio,map_neg,project_C,Y,sub_mul,one_mul,← LaurentPolynomial.T_add,
    add_neg_cancel,LaurentPolynomial.T_zero,map_sub,lift_one,pow_zero,
    LaurentPolynomial.T,lift_single]
  rw [map_one,map_one,one_mul,zpow_neg_one]
  change -(((units x)⁻¹).val * X^1 - 1) = _
  have h : (units x).val * ((units x)⁻¹).val = 1 := Units.mul_inv _
  rw [units_val] at h
  rw [pow_one]
  linear_combination -h

def ring : good K →+* R⟦X⟧ where
  toFun f := project φ x z f.val
  map_zero' := map_zero _
  map_one' := project_one _ _ _
  map_mul' f g := project_mul _ _ _ f.property g.property
  map_add' f g := map_add _ f.val g.val

def state (s : State (Jet.Ring K)) : State R⟦X⟧ :=
  let h := project φ x z
  ⟨h s.ρ,h s.a,h s.p,h s.E,h s.q,h s.B,h s.ℓ,h s.T,h s.r,h s.d,h s.e,h s.c⟩

def site (i : Site (Jet.Ring K)) : Site R⟦X⟧ :=
  let h := project φ x z
  ⟨i.active,h i.w,h i.W,h i.z,h i.u⟩

def bundle {s : State (Jet.Ring K)} (h : Ready s) : State (good K) :=
  ⟨⟨_,h.ρ⟩,⟨_,h.a⟩,⟨_,h.p⟩,⟨_,h.E⟩,⟨_,h.q⟩,⟨_,h.B⟩,⟨_,h.ℓ⟩,⟨_,h.T⟩,
    ⟨_,h.r⟩,⟨_,h.d⟩,⟨_,h.e⟩,⟨_,h.c⟩⟩

def bind {i : Site (Jet.Ring K)} (h : Axis i) : Site (good K) :=
  ⟨i.active,⟨_,h.w⟩,⟨_,h.W⟩,⟨_,h.z⟩,⟨_,h.u⟩⟩

theorem project_det {s : State (Jet.Ring K)} {i j k : Site (Jet.Ring K)}
    (h : Ready s) (hi : Axis i) (hj : Axis j) (hk : Axis k) :
    project φ x z (Adjust.det s i j k) =
    Adjust.det (state φ x z s) (site φ x z i) (site φ x z j) (site φ x z k) := by
  have h₀ := Adjust.map_det (good K).subtype (bundle h) (bind hi) (bind hj) (bind hk)
  change _ = Adjust.det s i j k at h₀
  rw [← h₀]
  exact Adjust.map_det (ring φ x z) (bundle h) (bind hi) (bind hj) (bind hk)

end Turns.Reversal.Straight.Infinity.Jet.Transform
