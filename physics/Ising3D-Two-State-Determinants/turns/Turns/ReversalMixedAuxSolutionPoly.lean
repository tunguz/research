import Turns.ReversalMixedAxisCutoff

/-!
# A polynomial-valued axis solution

Solve in the variable Y itself, so there is no rational continuation step
from the Taylor series at zero to the local ring at one. The two parameters
of positive order need not have the same order.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis.Poly
open PowerSeries
variable {R : Type*} [CommRing R]
abbrev A (R : Type*) [CommRing R] := PowerSeries (Polynomial R)

def Y : A R := C Polynomial.X
def lift : R⟦X⟧ →+* A R := PowerSeries.map Polynomial.C
def takeP (W : A R) : R⟦X⟧ := PowerSeries.map (Polynomial.evalRingHom 1) W
def plane (P : R⟦X⟧) (G : A R) := Y * lift P + (1-Y) * G

theorem div_exists (p : Polynomial R) :
    ∃ q : Polynomial R, Polynomial.X * Polynomial.C (p.eval 1) +
        (1-Polynomial.X)*q = p := by
  have hd : Polynomial.X - Polynomial.C 1 ∣
      p - Polynomial.X * Polynomial.C (p.eval 1) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot]
  rw [map_one] at hd
  obtain ⟨a,ha⟩ := hd
  exact ⟨-a,by linear_combination -ha⟩

def takeG (W : A R) : A R := mk fun n => (div_exists (coeff n W)).choose

theorem recover (W : A R) : plane (takeP W) (takeG W) = W := by
  apply PowerSeries.ext
  intro n
  unfold plane Y
  rw [← map_one (C : Polynomial R →+* A R),← map_sub,map_add,
    coeff_C_mul,coeff_C_mul,lift,coeff_map,takeP,coeff_map,takeG,coeff_mk]
  exact (div_exists (coeff n W)).choose_spec

theorem coordinates_agree {n : ℕ} {W Z : A R} (h : Agree n W Z) :
    Agree n (lift (takeP W)) (lift (takeP Z)) ∧ Agree n (takeG W) (takeG Z) := by
  constructor <;> apply agree_iff.mpr <;> intro i hi <;>
    simp only [takeG, lift, takeP, coeff_mk, coeff_map, agree_iff.mp h i hi]

def seedA : Polynomial (A R) := Polynomial.C Y * (Polynomial.X - Polynomial.C (2*Y))
def seedC : Polynomial (A R) := Polynomial.C (1-Y)

/-- Reduce every coefficient of a polynomial in P at T=0. -/
def initial (f : Polynomial (A R)) : Polynomial (Polynomial R) :=
  Polynomial.map constantCoeff f

theorem correction {f g : Polynomial (A R)} (h : initial f = initial g) :
    ∃ a : Polynomial (A R), ∀ z, f.eval z = g.eval z + X*a.eval z := by
  have hd : Polynomial.C X ∣ (f-g) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have he := congrArg (fun p : Polynomial (Polynomial R) => p.coeff i) h
    rw [X_dvd_iff,Polynomial.coeff_sub,map_sub,sub_eq_zero]
    simpa only [initial, Polynomial.coeff_map] using he
  obtain ⟨a,ha⟩ := hd
  refine ⟨a, fun z => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, ← Polynomial.eval_sub,ha,Polynomial.eval_C_mul]

theorem solve (E : A R) (D C A₀ : Polynomial (A R))
    (hE : constantCoeff E = 0) (hC : initial C = initial seedC)
    (hA : initial A₀ = initial seedA) :
    ∃ (P : R⟦X⟧) (G : A R), constantCoeff P = 2 ∧
      E * D.eval (lift P) * G^2 + C.eval (lift P) * G + A₀.eval (lift P) = 0 := by
  obtain ⟨e,he⟩ := X_dvd_iff.mpr hE
  obtain ⟨c,hc⟩ := correction hC
  obtain ⟨a,ha⟩ := correction hA
  let H := fun p g : A R => e * D.eval p * g^2 + c.eval p * g + a.eval p
  have ev {n : ℕ} {x y : A R} (p : Polynomial (A R)) (h : Agree n x y) :
      Agree n (p.eval x) (p.eval y) :=
    dvd_trans h (Polynomial.sub_dvd_eval_sub x y p)
  have hH (n : ℕ) (p q g j : A R) (hp : Agree n p q) (hg : Agree n g j) :
      Agree n (H p g) (H q j) := by
    unfold H
    rw [pow_two,pow_two]
    exact ((((agree_refl e n).mul (ev D hp)).mul (hg.mul hg)).add
      ((ev c hp).mul hg)).add (ev a hp)
  let F := fun W : A R => 2*Y^2 - X*H (lift (takeP W)) (takeG W)
  have hF (n : ℕ) (W Z : A R) (h : Agree n W Z) : Agree (n+1) (F W) (F Z) := by
    obtain ⟨hp,hg⟩ := coordinates_agree h
    exact (hH _ _ _ _ _ hp hg).step _
  obtain ⟨W,hw,_⟩ := solve_scalar F hF
  refine ⟨takeP W,takeG W,?_,?_⟩
  · have hv := congrArg constantCoeff hw
    simp only [F, Y, map_sub, map_mul, map_ofNat, map_pow, constantCoeff_C,
      constantCoeff_X,zero_mul,sub_zero] at hv
    rw [takeP,← coeff_zero_eq_constantCoeff_apply,coeff_map,
        coeff_zero_eq_constantCoeff_apply,hv]
    simp
  · rw [he,hc,ha,seedC,seedA,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    have hr := recover W
    unfold plane at hr
    unfold F H at hw
    linear_combination hr + hw

theorem solve_tensor (E B l Q : A R) (hE : constantCoeff E = 0)
    (hl : constantCoeff l = 0) :
    ∃ (P : R⟦X⟧) (G : A R), constantCoeff P = 2 ∧
      E * axisD Y E B l (lift P) Q * G^2 + axisC Y E B l (lift P) Q * G +
      axisA Y E l (lift P) Q = 0 := by
  let D := axisD (Polynomial.C Y) (Polynomial.C E) (Polynomial.C B) (Polynomial.C l)
    Polynomial.X (Polynomial.C Q)
  let c := axisC (Polynomial.C Y) (Polynomial.C E) (Polynomial.C B) (Polynomial.C l)
    Polynomial.X (Polynomial.C Q)
  let a := axisA (Polynomial.C Y) (Polynomial.C E) (Polynomial.C l) Polynomial.X (Polynomial.C Q)
  have hc : initial c = initial seedC := by
    simp [initial,c,axisC,inactiveH,inactiveF,Polynomial.map_sub,seedC,Y,hE,hl]
  have ha : initial a = initial seedA := by
    simp [initial,a,axisA,inactiveH,inactiveF,Polynomial.map_sub,seedA,Y,hE,hl]
    rw [map_ofNat,Polynomial.C_ofNat]; ring
  simpa only [D, c, a, axisD, axisC, axisA, inactiveH, inactiveF,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat] using
    solve E D c a hE hc ha

end Turns.ReversalMixed.Axis.Poly
