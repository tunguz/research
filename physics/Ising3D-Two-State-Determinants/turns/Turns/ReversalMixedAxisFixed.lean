import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Solving the mixed axis equation by successive perturbation degree

The inner variable is τ. The outer variable T counts total perturbation
degree. A single scalar series W encodes the pair (P,G), with P independent
of τ. An exact linear inverse and a coefficientwise recursion suffice over
any commutative ring, even with zero divisors.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries
variable {R : Type*} [CommRing R]

section Precision

/-- Agreement in perturbation degrees strictly below n. -/
def Agree (n : ℕ) (f g : R⟦X⟧) := X^n ∣ f - g

variable {f g u v : R⟦X⟧} {n : ℕ}

theorem agree_iff : Agree n f g ↔ ∀ i < n, coeff i f = coeff i g := by
  simp only [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem agree_refl (f : R⟦X⟧) (n : ℕ) : Agree n f f :=
  agree_iff.mpr fun _ _ => rfl

theorem Agree.mul (h : Agree n f g) (h' : Agree n u v) : Agree n (f*u) (g*v) := by
  unfold Agree
  rw [show f*u - g*v = (f-g)*u + g*(u-v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

theorem Agree.add (h : Agree n f g) (h' : Agree n u v) : Agree n (f+u) (g+v) := by
  apply agree_iff.mpr
  intro i hi
  rw [map_add,map_add,agree_iff.mp h i hi,agree_iff.mp h' i hi]

theorem Agree.step (h : Agree n f g) (a : R⟦X⟧) :
    Agree (n+1) (a-X*f) (a-X*g) := by
  unfold Agree
  rw [show a-X*f - (a-X*g) = X * -(f-g) by ring, pow_succ']
  exact mul_dvd_mul_left _ (dvd_neg.mpr h)

/-- The coefficient of order n in a fixed point is read from exactly
n+1 iterates. No analytic convergence or choice of a radius is needed. -/
theorem solve_scalar (F : R⟦X⟧ → R⟦X⟧)
    (hF : ∀ n f g, Agree n f g → Agree (n+1) (F f) (F g)) :
    ∃! W : R⟦X⟧, W = F W := by
  let a := fun n : ℕ => F^[n] 0
  have hs (n : ℕ) : a (n+1) = F (a n) := Function.iterate_succ_apply' F n 0
  have ha (n m : ℕ) : Agree n (a n) (a (n+m)) := by
    induction n with
    | zero => exact agree_iff.mpr (by simp)
    | succ n ih =>
      rw [Nat.succ_add, hs, hs]
      exact hF _ _ _ ih
  let W := mk fun i => coeff i (a (i+1))
  have he (n : ℕ) : Agree n W (a n) := by
    apply agree_iff.mpr
    intro i hi
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show W = _ from rfl, coeff_mk]
    exact agree_iff.mp (ha (i+1) m) _ (by omega)
  have hw : W = F W := by
    apply PowerSeries.ext
    intro n
    rw [agree_iff.mp (he (n+1)) n (by omega), hs]
    exact (agree_iff.mp (hF n _ _ (he n)) n (by omega)).symm
  refine ⟨W,hw,?_⟩
  intro V hv
  have he' (n : ℕ) : Agree n V W := by
    induction n with
    | zero => exact agree_iff.mpr (by simp)
    | succ n ih => rw [hv,hw]; exact hF _ _ _ ih
  exact PowerSeries.ext fun i => agree_iff.mp (he' (i+1)) _ (by omega)

end Precision

abbrev S (R : Type*) [CommRing R] := R⟦X⟧⟦X⟧
def tau : S R := C X
def Y : S R := 1 + tau
def lift : R⟦X⟧ →+* S R := PowerSeries.map C

def plane (P : R⟦X⟧) (G : S R) := Y * lift P - tau * G
def takeP (W : S R) : R⟦X⟧ := PowerSeries.map constantCoeff W
def takeG (W : S R) : S R :=
  lift (takeP W) - mk (fun n => mk fun j => coeff (j+1) (coeff n W))

theorem recover (W : S R) : plane (takeP W) (takeG W) = W := by
  have hw : W = tau * (mk fun n => mk fun j => coeff (j+1) (coeff n W)) + lift (takeP W) := by
    apply PowerSeries.ext
    intro n
    rw [tau, map_add, coeff_C_mul, coeff_mk, lift, coeff_map, takeP, coeff_map]
    exact eq_X_mul_shift_add_const (coeff n W)
  unfold plane takeG Y
  linear_combination -hw

theorem takeP_plane (P : R⟦X⟧) (G : S R) : takeP (plane P G) = P := by
  apply PowerSeries.ext
  intro n
  unfold takeP plane Y tau lift
  rw [coeff_map,add_mul,one_mul,map_sub,map_add,coeff_C_mul,coeff_C_mul,coeff_map]
  simp

theorem takeG_plane (P : R⟦X⟧) (G : S R) : takeG (plane P G) = G := by
  have h := recover (plane P G)
  rw [takeP_plane] at h
  have he : tau * takeG (plane P G) = tau * G := sub_right_inj.mp h
  apply PowerSeries.ext
  intro n
  have hn := congrArg (coeff n) he
  rw [tau, coeff_C_mul,coeff_C_mul] at hn
  exact X_mul_cancel hn

theorem coordinates_agree {n : ℕ} {W Z : S R} (h : Agree n W Z) :
    Agree n (lift (takeP W)) (lift (takeP Z)) ∧ Agree n (takeG W) (takeG Z) := by
  constructor <;> apply agree_iff.mpr <;> intro i hi <;>
    simp only [takeG, lift, takeP, map_sub, coeff_mk, coeff_map, agree_iff.mp h i hi]

/-- H can be any function preserving coefficient precision in both arguments. -/
def Regular (H : S R → S R → S R) :=
  ∀ n P P' G G', Agree n P P' → Agree n G G' → Agree n (H P G) (H P' G')

theorem solve (H : S R → S R → S R) (hH : Regular H) :
    ∃! z : R⟦X⟧ × S R, plane z.1 z.2 - 2*Y^2 + X*H (lift z.1) z.2 = 0 := by
  let F := fun W : S R => 2*Y^2 - X*H (lift (takeP W)) (takeG W)
  have hF (n : ℕ) (W Z : S R) (h : Agree n W Z) : Agree (n+1) (F W) (F Z) := by
    obtain ⟨hp,hg⟩ := coordinates_agree h
    exact (hH _ _ _ _ _ hp hg).step _
  obtain ⟨W,hw,hu⟩ := solve_scalar F hF
  refine ⟨(takeP W,takeG W),?_,?_⟩
  · dsimp only
    rw [recover]
    unfold F at hw
    linear_combination hw
  · rintro ⟨P,G⟩ hz
    dsimp only at hz
    have he : plane P G = W := by
      apply hu
      unfold F
      rw [takeP_plane,takeG_plane]
      linear_combination hz
    rw [← he,takeP_plane,takeG_plane]

end Turns.ReversalMixed.Axis
