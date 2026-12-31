import Turns.ReversalStraightLimitNatural

/-! # The limiting norm is a series in X² over every commutative ring -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

namespace Parity
open AddMonoidAlgebra

def sign (A : Type*) [CommRing A] (d : Site) : A :=
  if (d 0 + d 1 + d 2) % 2 = 0 then 1 else -1

theorem sign_add (x y : Site) : sign A (x + y) = sign A x * sign A y := by
  simp only [sign, Pi.add_apply]
  split_ifs <;> first | omega | simp

def character : Multiplicative Site →* Laurent A where
  toFun x := AddMonoidAlgebra.single x.toAdd (sign A x.toAdd)
  map_one' := rfl
  map_mul' x y := by rw [toAdd_mul,single_mul_single,sign_add]

def twist (A : Type*) [CommRing A] : Laurent A →+* Laurent A :=
  liftNCRingHom singleZeroRingHom character (fun _ _ => mul_comm _ _)

theorem twist_single (d : Site) (a : A) : twist A (AddMonoidAlgebra.single d a) =
    AddMonoidAlgebra.single d (a * sign A d) := by
  erw [twist,liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single d (sign A d) = _
  rw [single_mul_single,zero_add]

theorem twist_zero (P : Laurent A) : (twist A P).coeff 0 = P.coeff 0 := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb]
  | single d a =>
    rw [twist_single,coeff_single,coeff_single,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h : d = 0 <;> simp [h,sign]

abbrev T (A : Type*) [CommRing A] := PowerSeries.map (twist A)
abbrev S (A : Type*) [CommRing A] := rescale (-1 : Laurent A)

theorem twisted_V {P : Series A} (hp : constantCoeff P = 1)
    (ht : T A P = S A P) : rescale (-1 : A) (V P) = V P := by
  have h : scaled (-1 : A) = S A := by
    rw [scaled,single_neg,show AddMonoidAlgebra.single (0 : Site) (1 : A) = 1 from rfl]
  rw [← V_scaled _ hp,h,← ht]
  have hu : constantCoeff (T A P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,T,PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply,hp,map_one]
  have hi : T A (invOfUnit P 1) = invOfUnit (T A P) 1 := by
    apply (isUnit_iff_constantCoeff.mpr (hu.symm ▸ isUnit_one) :
      IsUnit (T A P)).mul_right_cancel
    rw [← map_mul,invOfUnit_mul _ _ hp,invOfUnit_mul _ _ hu,map_one]
  have hd : T A (derivative P) = derivative (T A P) := by
    ext1 n; simp [T,coeff_derivative]
  ext n
  rw [coeff_V,coeff_V,origin_def,origin_def,logarithmic,logarithmic,← hi,← hd,← map_mul,
    show X * T A _ = T A (X * invOfUnit P 1 * derivative P) by
      simp only [T,mul_assoc,map_mul,map_X],T,PowerSeries.coeff_map,twist_zero,mul_assoc]

theorem S_C (u : Laurent A) : S A (C u) = C u := by
  ext1 n
  rw [S,coeff_rescale,coeff_C]
  split <;> simp_all

theorem T_shift (a : A) : T A (shift a) = S A (shift a) := by
  rw [shift,constantPhase,map_mul,map_C,map_pow,map_X,
    map_mul,map_C,T,map_pow,map_X,map_mul,S_C,map_pow,S,rescale_X]
  change C (twist A (AddMonoidAlgebra.single 0 a)) * X^2 = _
  rw [twist_single,show sign A 0 = 1 from rfl,mul_one,map_neg,map_one]
  rw [show (singleZeroRingHom a : Laurent A) = AddMonoidAlgebra.single 0 a by rfl]
  ring

theorem T_L (r D : A) (i : Fin 3) : T A (L r D i) = S A (L r D i) := by
  have ht (u : Site) (hu : sign A u = -1) : T A (Orbit.ray r u) = S A (Orbit.ray r u) := by
    rw [Orbit.ray,map_mul,map_mul,S_C,S,rescale_X,T,map_C,twist_single,hu,mul_neg,mul_one,
      single_neg,map_neg,map_neg,map_one,map_X]
    ring
  have h1 : sign A (step (i,true)) = -1 := by fin_cases i <;> rfl
  have h2 : sign A (-step (i,true)) = -1 := by fin_cases i <;> rfl
  rw [Orbit.L_rays]
  simp only [map_add,map_sub,map_one,T_shift,ht _ h1,ht _ h2]

theorem even_L (r D : A) (i : Fin 3) :
    rescale (-1 : A) (V (L r D i)) = V (L r D i) := twisted_V (L_one _ _ _) (T_L _ _ _)

theorem even_P2 (r D c : A) :
    rescale (-1 : A) (V (P2 r D c)) = V (P2 r D c) := by
  apply twisted_V (P2_one _ _ _)
  simp only [P2,map_mul,map_sub,map_pow,T_shift,T_L]

theorem even_P3 (r D c : A) :
    rescale (-1 : A) (V (P3 r D c)) = V (P3 r D c) := by
  apply twisted_V (P3_one _ _ _)
  simp only [P3,map_mul,map_add,map_sub,map_pow,map_ofNat,T_shift,T_L]

end Parity

variable {r D E c : A} {N : A⟦X⟧}

private theorem odd_charzero [IsDomain A] [CharZero A] (h : ProjectedNorm r D E c N)
    {n : ℕ} (hn : ¬2 ∣ n) : coeff n N = 0 := by
  have he := h.deriv
  have hr := congrArg (rescale (-1 : A)) he
  simp only [map_add,map_mul,map_ofNat,Parity.even_L,Parity.even_P2,Parity.even_P3] at hr
  have hs : rescale (-1 : A) (euler N) = euler N :=
    add_right_cancel (add_right_cancel (hr.trans he.symm))
  have hN := h.constant
  have hd : euler N * N = X * derivative N := by
    rw [euler,mul_assoc,mul_assoc,invOfUnit_mul _ _ hN,mul_one]
  have ha : N = rescale (-1 : A) N := by
    apply Euler.eq_of_logDerivative hd _ hN
    · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff_apply,
        hN,pow_zero,one_mul]
    rw [← hs,← map_mul,hd]
    ext j
    simp only [coeff_rescale,Ising3D.coeff_X_mul_derivative,mul_left_comm]
  have hm := congrArg (coeff n) ha
  rw [coeff_rescale,(Nat.odd_iff.mpr (by omega : n%2 = 1)).neg_one_pow,neg_one_mul] at hm
  apply mul_left_cancel₀ (by norm_num : (2 : A) ≠ 0)
  linear_combination hm

theorem ProjectedNorm.odd (h : ProjectedNorm r D E c N)
    {n : ℕ} (hn : ¬2 ∣ n) : coeff n N = 0 := by
  have he := odd_charzero (topNorm_spec (liftScalar r) (liftScalar D) (liftScalar E) (liftScalar c)) hn
  have hm := congrArg (spec A) he
  rw [← coeff_map,topNorm_map,spec_lift,spec_lift,spec_lift,spec_lift,map_zero] at hm
  rw [h.eq,hm]

/-- An even-degree comparison suffices when the expansion at infinity
uses x rather than the bond variable X. -/
theorem projected_expand_iff :
    ProjectedNorm r D E c (expand 2 (by decide) N) ↔
      ∀ n, coeff n N = coeff (2*n) (topNorm r D E c) := by
  constructor
  · intro h n
    rw [← h.eq, coeff_expand_mul]
  · intro h
    have he : expand 2 (by decide) N = topNorm r D E c := by
      ext n
      by_cases hn : 2 ∣ n
      · obtain ⟨k,rfl⟩ := hn
        rw [coeff_expand_mul,h]
      rw [coeff_expand_of_not_dvd _ _ _ hn,(topNorm_spec _ _ _ _).odd hn]
    rw [he]; exact topNorm_spec _ _ _ _

end Turns.Reversal.Straight.Boundary
