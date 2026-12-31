import Turns.LaurentNormLaw
import Turns.ReversalStraightLimitLift

/-!
# Laurent norms on the two limiting determinant strata

All exponents here count bonds. Thus the variable called x in the
straight-boundary calculation is X². Lift the elementary norm calculations
to characteristic zero before reducing. Equality of ghost coefficients
alone would be insufficient after reduction.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

/-- One ray. The logarithmic derivative has displacements (n+1) u. -/
def rayFactor (u : Site) (r : A) : Series A :=
  1 - C (AddMonoidAlgebra.single u r) * X

@[simp] theorem rayFactor_one (u : Site) (r : A) :
    constantCoeff (rayFactor u r) = 1 := by simp [rayFactor]

private theorem ray_dlog (u : Site) (r : A) (n : ℕ) :
    coeff n (logarithmic (rayFactor u r)) = -(AddMonoidAlgebra.single u r)^(n+1) := by
  have h := dlog (rayFactor_one u r)
  rw [show rayFactor u r = 1 - C (AddMonoidAlgebra.single u r) * X from rfl,
    map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X,
    smul_eq_mul,smul_eq_mul, mul_one,mul_zero,add_zero, zero_sub,
    mul_sub,mul_one, ← mul_assoc] at h
  induction n with
  | zero =>
    have he := congrArg constantCoeff h
    rw [coeff_zero_eq_constantCoeff_apply, pow_one]
    simpa [rayFactor] using he.symm
  | succ n ih =>
    have he := congrArg (coeff (n+1)) h
    rw [map_neg, coeff_C, ite_eq_right (Nat.succ_ne_zero n), neg_zero, map_sub,
      coeff_succ_mul_X, coeff_mul_C] at he
    rw [pow_succ _ (n+1), ←neg_mul, ← ih]
    exact sub_eq_zero.mp he.symm

private theorem ray_norm_lift [IsDomain A] [CharZero A] (u : Site) (r : A) (hu : u ≠ 0) :
    normSeries (rayFactor u r) = 1 := by
  have h := solves (rayFactor_one u r)
  refine Euler.eq_of_logDerivative h.eq ?_ h.1 (map_one _)
  rw [derivative_one,mul_zero,mul_one,V]
  have he : mk (ghost (rayFactor u r)) = 0 := by
    ext n
    have hne : (n+1) • u ≠ 0 := by
      intro he
      apply hu
      funext i
      have e := congrFun he i
      simp only [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
    rw [coeff_mk,ghost,ray_dlog,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hne.symm,
      neg_zero,map_zero]
  rw [he,mul_zero]

theorem ray_norm (u : Site) (r : A) (hu : u ≠ 0) : normSeries (rayFactor u r) = 1 := by
  have he := congrArg (PowerSeries.map (spec A)) (ray_norm_lift u (liftScalar r) hu)
  rw [map_normSeries, map_one] at he
  simpa only [change,rayFactor,map_sub,map_one,map_mul,map_C,
    AddMonoidAlgebra.mapRingHom_single,spec_lift,map_X] using he

abbrev constantPhase (A : Type*) [CommRing A] : A⟦X⟧ →+* Series A :=
  PowerSeries.map AddMonoidAlgebra.singleZeroRingHom

private theorem scalar_norm_lift [IsDomain A] [CharZero A] {P : A⟦X⟧}
    (hp : constantCoeff P = 1) : normSeries (constantPhase A P) = P := by
  have hc : constantCoeff (constantPhase A P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, constantPhase, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hp,map_one]
  have h := solves hc
  refine Euler.eq_of_logDerivative h.eq ?_ h.1 hp
  have hd : derivative (constantPhase A P) =
      constantPhase A (invOfUnit P 1 * derivative P) * constantPhase A P := by
    rw [← map_mul, mul_right_comm, invOfUnit_mul _ _ hp,one_mul]
    ext n
    simp only [constantPhase,coeff_derivative,coeff_map,map_mul,map_natCast,map_add,map_one]
  have hl := dlog hc
  rw [hd] at hl
  have hl' := (isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one) :
      IsUnit (constantPhase A P)).mul_right_cancel hl
  have he : mk (ghost (constantPhase A P)) = invOfUnit P 1 * derivative P := by
    ext n
    rw [coeff_mk, ghost, ← hl', constantPhase, coeff_map]
    change (AddMonoidAlgebra.single (0 : Site) _).coeff 0 = _
    simp
  rw [V,he,mul_assoc,mul_right_comm _ (derivative P) P,
    invOfUnit_mul _ _ hp,one_mul]

theorem scalar_norm {P : A⟦X⟧}
    (hp : constantCoeff P = 1) : normSeries (constantPhase A P) = P := by
  let P' := mk (fun n => if n = 0 then 1 else liftScalar (coeff n P))
  have hp' : constantCoeff P' = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [P']
  have hmap : PowerSeries.map (spec A) P' = P := by
    ext n
    cases n with
    | zero => rw [coeff_map,coeff_zero_eq_constantCoeff_apply,hp',map_one,
        coeff_zero_eq_constantCoeff_apply,hp]
    | succ n => simp [P',spec_lift]
  have he : change (spec A) (constantPhase _ P') = constantPhase A P := by
    apply PowerSeries.ext
    intro n
    rw [change,constantPhase,constantPhase,coeff_map,coeff_map,coeff_map]
    change (AddMonoidAlgebra.mapRingHom Site (spec A)) (AddMonoidAlgebra.single (0 : Site) _) = AddMonoidAlgebra.single (0 : Site) _
    rw [AddMonoidAlgebra.mapRingHom_single,← coeff_map,hmap]
  rw [← he,← map_normSeries,scalar_norm_lift hp',hmap]


/-- Scalar multiple of the variable x. -/
def shift (D : A) : Series A := constantPhase A (C D * X^2)

/-- Write r²=R. Expanding the two ray factors gives
1 − r X (z + z⁻¹) + (R + D) X². -/
def L (r D : A) (i : Fin 3) : Series A :=
  rayFactor (step (i,true)) r * rayFactor (-(step (i,true))) r + shift D

theorem expand_L (r D : A) (i : Fin 3) :
    L r D i = 1 - C (AddMonoidAlgebra.single (step (i,true)) r +
      AddMonoidAlgebra.single (-(step (i,true))) r) * X + shift (r^2+D) := by
  have hm : C (AddMonoidAlgebra.single (step (i,true)) r) *
      C (AddMonoidAlgebra.single (-(step (i,true))) r) =
      C (AddMonoidAlgebra.single (0 : Site) (r^2)) := by
    rw [← map_mul,AddMonoidAlgebra.single_mul_single,add_neg_cancel,pow_two]
  rw [L,rayFactor,rayFactor,map_add,shift,shift,map_add,add_mul (C (r^2)),map_add]
  have he : constantPhase A (C (r^2) * X ^ 2) =
      C (AddMonoidAlgebra.single (0 : Site) (r^2)) * X ^ 2 := by
    rw [constantPhase,map_mul,map_C,map_pow _ (X : A⟦X⟧),map_X]; rfl
  rw [he,← hm]
  ring

def P2 (r D c : A) : Series A := L r D 0 * L r D 1 - (shift c)^2

def P3 (r D c : A) : Series A :=
  L r D 0 * L r D 1 * L r D 2 -
    shift c ^ 2 * (L r D 0 + L r D 1 + L r D 2) - 2 * shift c ^ 3

theorem expand_P3 (r D c : A) :
    P3 r D c = (L r D 0 + shift c)*(L r D 1 + shift c)*(L r D 2 + shift c) -
      shift c * ((L r D 0 + shift c)*(L r D 1 + shift c) +
        (L r D 0 + shift c)*(L r D 2 + shift c) +
        (L r D 1 + shift c)*(L r D 2 + shift c)) := by
  unfold P3; ring

/-- Equation (straight-N), with all denominators cleared. -/
def LimitNorm (r D c : A) (N : A⟦X⟧) : Prop :=
  N * normSeries (P2 r D c)^6 * (normSeries (L r 0 0)^2)^12 =
    normSeries (P3 r D c) * normSeries (P2 r 0 (c+D))^6 *
    (normSeries (L r (-D) 0)*normSeries (L r D 0))^12

@[simp] theorem L_one (r D : A) (i : Fin 3) : constantCoeff (L r D i) = 1 := by
  simp [L,shift,constantPhase]

@[simp] theorem zero_shift : shift (0 : A) = 0 := by simp [shift]

@[simp] theorem norm_L_zero (r : A) (i : Fin 3) : normSeries (L r 0 i) = 1 := by
  have hs : step (i,true) ≠ 0 := by
    intro h
    simpa [step] using congrFun h i
  rw [L, zero_shift,add_zero,normSeries_mul (rayFactor_one _ _) (rayFactor_one _ _),
    ray_norm _ _ hs,ray_norm _ _ (neg_ne_zero.mpr hs),one_mul]

@[simp] theorem norm_P2_zero (r : A) : normSeries (P2 r 0 0) = 1 := by
  rw [P2,zero_shift,zero_pow (by decide : 2 ≠ 0),sub_zero,
    normSeries_mul (L_one _ _ _) (L_one _ _ _), norm_L_zero,norm_L_zero,one_mul]

@[simp] theorem norm_P3_zero (r : A) : normSeries (P3 r 0 0) = 1 := by
  simp only [P3,zero_shift,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_mul,mul_zero,sub_zero]
  rw [normSeries_mul (by simp) (L_one _ _ _),normSeries_mul (L_one _ _ _) (L_one _ _ _)]
  simp

theorem LimitNorm.both_zero {r : A} {N : A⟦X⟧} (h : LimitNorm r 0 0 N) : N = 1 := by
  simpa [LimitNorm] using h

theorem L_at_zero (D : A) (i : Fin 3) :
    L 0 D i = constantPhase A (1 + C D * X ^ 2) := by
  rw [L,shift,map_add,map_one]
  simp [rayFactor]

theorem LimitNorm.r_zero {D : A} {N : A⟦X⟧} (h : LimitNorm 0 D 0 N) :
    let u := C D * X^2
    N * ((1 + u)^2)^6 = (1+u)^3 * (1-u^2)^6 * ((1-u)*(1+u))^12 := by
  let u := C D * X^2
  have h2 : P2 0 D 0 = constantPhase A ((1+u)^2) := by
    simp only [P2,L_at_zero,zero_shift,zero_pow (by decide : 2 ≠ 0),sub_zero, map_mul,
      u, pow_two]
  have h2' : P2 0 0 D = constantPhase A (1-u^2) := by
    rw [P2,L_at_zero,L_at_zero,shift,map_sub,map_pow]
    simp [u]
  have h3 : P3 0 D 0 = constantPhase A ((1+u)^3) := by
    rw [map_pow,pow_succ,pow_two]
    simp [P3,L_at_zero,u]
  unfold LimitNorm at h
  rw [h2,h3,zero_add,h2',norm_L_zero,L_at_zero,L_at_zero,
    scalar_norm (by simp [u]), scalar_norm (by simp [u]),
    scalar_norm (by simp [u]), scalar_norm (by simp),scalar_norm (by simp),
    one_pow,one_pow,mul_one,map_neg,neg_mul,←sub_eq_add_neg] at h
  exact h


variable [IsDomain A] [CharZero A] {K : Type*} [Field K] [CharP K 3]

/-- Strictness using only the limiting norm formula, divided derivative
rows, and the lifted pressure equation. No separate specializations of the
norm or residue targets are assumed. -/
theorem strict_from_norm (φ : A →+* K) {R D c g : A} {e r : K} {δ δ' : ℕ → A}
    {V S : A⟦X⟧} {a b : ℕ}
    (he : e = φ D) (hr : r^2 = φ R) (hne : φ R ≠ 0 ∨ φ D ≠ 0 ∨ e ≠ 0 ∨ φ c ≠ 0)
    (h : Comparison g V a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (hg : φ g = 0 ∨ g = 1)
    (hS : constantCoeff S = 1) (hv : V * S = X * derivative S)
    (hδ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n)
    (hcongr : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → φ (δ' n) = φ (δ n))
    (hδ' : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → 6 * δ' n = sixDerivative R D c n)
    (hN : LimitNorm r (φ D) (φ c) (PowerSeries.map φ S)) :
    φ g = 0 ∧ φ D = 0 ∧ e = 0 ∧ φ c = 0 ∧ φ R ≠ 0 := by
  refine strict_from_lift φ he hne h ha hb hcop hg hS hv hδ hcongr hδ' ?_ ?_
  · intro hc hR
    have hr' : r = 0 := sq_eq_zero_iff.mp (hr.trans hR)
    rw [hc,hr'] at hN
    exact hN.r_zero
  · intro hc hd
    rw [hc,hd] at hN
    exact hN.both_zero

end Turns.Reversal.Straight.Boundary
