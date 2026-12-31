import Turns.ReversalStraightLimitDlog

/-! # Removing and regrouping the single-axis factors -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

def inverse (r D : A) (i : Fin 3) := invOfUnit (L r D i) 1
def alpha (r D c : A) (i : Fin 3) := shift c * inverse r D i

theorem alpha_L (r D c : A) (i : Fin 3) :
    alpha r D c i * L r D i = shift c := by
  rw [alpha,inverse,mul_assoc,invOfUnit_mul _ _ (L_one _ _ _),mul_one]

theorem alpha_dvd (r D c : A) (i : Fin 3) : X^2 ∣ alpha r D c i := by
  unfold alpha shift constantPhase
  rw [map_mul,map_pow,map_X]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

@[simp] theorem alpha_zero (r D c : A) (i : Fin 3) :
    constantCoeff (alpha r D c i) = 0 := by simp [alpha]

def U (x : Fin 3 → Series A) := x 0 * x 1 + x 0 * x 2 + x 1 * x 2
def W (x : Fin 3 → Series A) := x 0 * x 1 * x 2
def Z (x : Fin 3 → Series A) := U x + 2 * W x

theorem P2_prod (r D c : A) :
    P2 r D c = (L r D 0 * L r D 1) * (1 - alpha r D c 0 * alpha r D c 1) := by
  rw [P2,mul_sub,mul_one,mul_comm _ (alpha _ _ _ _ * _),mul_mul_mul_comm (alpha _ _ _ _),
    alpha_L,alpha_L,pow_two]

theorem P3_prod (r D c : A) :
    P3 r D c = L r D 0 * L r D 1 * L r D 2 * (1 - Z (alpha r D c)) := by
  unfold P3 Z U W
  have h0 := alpha_L r D c 0
  have h1 := alpha_L r D c 1
  have h2 := alpha_L r D c 2
  let x := alpha r D c
  let y := L r D
  calc
    _ = y 0 * y 1 * y 2 - ((x 0*y 0)*(x 1*y 1)*y 2 +
          (x 0*y 0)*(x 2*y 2)*y 1 + (x 1*y 1)*(x 2*y 2)*y 0)
        - 2 * ((x 0*y 0)*(x 1*y 1)*(x 2*y 2)) := by
        unfold x y
        rw [h0,h1,h2]; ring
    _ = _ := by unfold x y; ring

theorem alpha_pair_dvd (r D c : A) (i j : Fin 3) :
    X ^ 4 ∣ alpha r D c i * alpha r D c j := by
  rw [show 4 = 2 + 2 by decide,pow_add]
  exact mul_dvd_mul (alpha_dvd _ _ _ _) (alpha_dvd _ _ _ _)

theorem U_dvd (r D c : A) : X ^ 4 ∣ U (alpha r D c) :=
  dvd_add (dvd_add (alpha_pair_dvd _ _ _ _ _) (alpha_pair_dvd _ _ _ _ _))
    (alpha_pair_dvd _ _ _ _ _)

theorem W_dvd (r D c : A) : X ^ 6 ∣ W (alpha r D c) := by
  rw [show 6 = 4 + 2 by decide, pow_add]
  exact mul_dvd_mul (alpha_pair_dvd _ _ _ _ _) (alpha_dvd _ _ _ _)

theorem Z_dvd (r D c : A) : X ^ 4 ∣ Z (alpha r D c) := by
  exact dvd_add (U_dvd _ _ _) (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (by decide : 4 ≤ 6)).trans (W_dvd _ _ _)) _)

theorem V_P2 (r D c : A) {n : ℕ} (hn : n ≤ 12) :
    6 * coeff n (V (P2 r D c)) =
      6 * (coeff n (V (L r D 0)) + coeff n (V (L r D 1))) -
      (n : A) * origin n (log3 (alpha r D c 0 * alpha r D c 1)) := by
  rw [P2_prod,V_mul (by simp) (by simp),V_mul (L_one _ _ _) (L_one _ _ _),
    map_add,map_add,mul_add,V_log3 _ (alpha_pair_dvd _ _ _ _ _) hn]
  ring

theorem V_P3 (r D c : A) {n : ℕ} (hn : n ≤ 12) :
    6 * coeff n (V (P3 r D c)) =
      6 * (coeff n (V (L r D 0)) + coeff n (V (L r D 1)) + coeff n (V (L r D 2))) -
      (n : A) * origin n (log3 (Z (alpha r D c))) := by
  rw [P3_prod,V_mul (by simp) (by simp [Z,U,W]),
    V_mul (by simp) (L_one _ _ _),V_mul (L_one _ _ _) (L_one _ _ _),
    map_add,map_add,map_add,mul_add,V_log3 _ (Z_dvd _ _ _) hn]
  ring

/-- The triple term carries an extra factor X². Any triple term in
the cube of Z makes the bond degree at least 14. -/
theorem log3_Z (r D c : A) {n : ℕ} (hn : n ≤ 12) :
    let x := alpha r D c
    origin n (log3 (Z x)) = origin n
      (6 * U x + 12 * W x + 3 * (U x)^2 + 12 * (U x * W x) +
        12 * (W x)^2 + 2 * (U x)^3) := by
  obtain ⟨u,hu⟩ := U_dvd r D c
  obtain ⟨w,hw⟩ := W_dvd r D c
  let x := alpha r D c
  have he : log3 (Z x) =
      6 * U x + 12 * W x + 3 * (U x)^2 + 12 * (U x * W x) +
        12 * (W x)^2 + 2 * (U x)^3 +
        X^14 * (12 * u^2*w + 24 * X^2*u*w^2 + 16 * X^4*w^3) := by
    unfold log3 Z x
    rw [hu,hw]
    ring
  rw [show alpha r D c = x by rfl]
  dsimp only
  rw [he,map_add,origin_gt (by omega),add_zero]

end Turns.Reversal.Straight.Boundary
