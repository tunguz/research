import Turns.ReversalStraightLimitCompute
import Turns.ReversalStraightTensorNorm

/-! # Keeping the energy variable independent in the top determinant

The derivative rows of the projected tensor before setting E=D.
This formulation is useful over the polynomial ring in E.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A B : Type*} [CommRing A] [CommRing B] {r D E c : A} {N : A⟦X⟧}

theorem shift_sub (x y : A) : shift (x-y) = shift x - shift y := by
  rw [sub_eq_add_neg,shift_add,shift_neg,sub_eq_add_neg]

theorem projected_general :
    ProjectedNorm r D E c N ↔
      N * normSeries (P2 r D c)^6 * (normSeries (L r (D-E) 0)^2)^12 =
        normSeries (P3 r D c) * normSeries (P2 r (D-E) (c+E))^6 *
          (normSeries (L r (D-2*E) 0)*normSeries (L r D 0))^12 := by
  have hone : normSeries (1 : Series A) = 1 := by
    simpa only [map_one] using scalar_norm (P := (1 : A⟦X⟧)) (map_one _)
  have h1 : T1 r D E c 0 = P2 r (D-E) (c+E) := by
    rw [T1_eq,P2,P2,shift_add]
    simp only [L,shift_sub]
    ring
  have h1' : T1 r D E c 1 = P2 r D c := by rw [T1_eq]; ring
  have h2 : T2 r D E c 0 0 = L r (D-2*E) 0 := by
    rw [T2_eq,two_mul,L,L,shift_sub,shift_add]
    ring
  have h2' : T2 r D E c 1 1 = L r D 0 := by rw [T2_eq]; ring
  have h3 : T2 r D E c 0 1 = L r (D-E) 0 := by rw [T2_eq,L,L,shift_sub]; ring
  have h3' : T2 r D E c 1 0 = L r (D-E) 0 := by rw [T2_eq,L,L,shift_sub]; ring
  simp only [ProjectedNorm,T3_eq,hone,one_pow,mul_one,h1,h1',h2,h2',h3,h3',T0_eq,pow_two]

theorem change_L (φ : A →+* B) (r D : A) (i : Fin 3) :
    change φ (L r D i) = L (φ r) (φ D) i := by
  have hs (x : A) : change φ (shift x) = shift (φ x) := by
    rw [shift,constantPhase,map_mul,map_C,map_pow,map_X,change,map_mul,map_C,map_pow,map_X,
      shift,constantPhase,map_mul,map_C,map_pow,map_X]
    change C ((AddMonoidAlgebra.mapRingHom Site φ) (AddMonoidAlgebra.single 0 x)) * X^2 =
      C (AddMonoidAlgebra.single 0 (φ x)) * X^2
    rw [AddMonoidAlgebra.mapRingHom_single]
  rw [L,map_add,hs,L]
  simp only [rayFactor,change,map_mul,map_sub,map_one,map_C,map_X,
    AddMonoidAlgebra.mapRingHom_single]

theorem change_shift (φ : A →+* B) (x : A) : change φ (shift x) = shift (φ x) := by
  have h := change_L φ 0 x 0
  simpa [L,rayFactor] using h

theorem ProjectedNorm.map (φ : A →+* B) (h : ProjectedNorm r D E c N) :
    ProjectedNorm (φ r) (φ D) (φ E) (φ c) (PowerSeries.map φ N) := by
  rw [projected_general] at h ⊢
  have he := congrArg (PowerSeries.map φ) h
  simpa only [P2,P3,map_mul,map_add,map_sub,map_pow,map_ofNat,map_normSeries,change_L,
    change_shift] using he

theorem ProjectedNorm.constant (h : ProjectedNorm r D E c N) :
    constantCoeff N = 1 := by
  rw [projected_general] at h
  simpa [normSeries_constant] using congrArg constantCoeff h

theorem ProjectedNorm.deriv (h : ProjectedNorm r D E c N) :
    euler N + 6 * V (P2 r D c) + 24 * V (L r (D-E) 0) =
      V (P3 r D c) + 6 * V (P2 r (D-E) (c+E)) +
      12 * (V (L r (D-2*E) 0) + V (L r D 0)) := by
  have hN := h.constant
  rw [projected_general] at h
  have he := congrArg euler h
  rw [euler_mul (by simp [normSeries_constant,hN]) (by simp [normSeries_constant]),
    euler_mul hN (by simp [normSeries_constant]),
    euler_mul (by simp [normSeries_constant]) (by simp [normSeries_constant]),
    euler_mul (normSeries_constant _) (by simp [normSeries_constant]),
    euler_pow (by simp [normSeries_constant]),euler_pow (by simp [normSeries_constant]),
    euler_pow (by simp [normSeries_constant]),euler_pow (by simp [normSeries_constant]),
    euler_pow (by simp [normSeries_constant]),
    euler_mul (normSeries_constant _) (normSeries_constant _)] at he
  simp only [euler_norm (L_one _ _ _),euler_norm (P2_one _ _ _),euler_norm (P3_one _ _ _),
    Nat.cast_ofNat] at he
  linear_combination he

def generalSix (R D E c : A) (n : ℕ) :=
  3 * (single R D n + 4 * single R (D-2*E) n - 4 * single R (D-E) n) +
    (n : A) * (
    6 * (pair R D c 1 n - 2 * pair R (D-E) (c+E) 1 n) +
    3 * (pair R D c 2 n - 2 * pair R (D-E) (c+E) 2 n) +
    2 * (pair R D c 3 n - 2 * pair R (D-E) (c+E) 3 n) -
    4 * triple R D c 1 1 1 n - 6 * triple R D c 2 1 1 n -
    12 * triple R D c 2 2 1 n - 8 * triple R D c 2 2 2 n -
    12 * triple R D c 3 2 1 n)

theorem coeff_num' {k : ℕ} [k.AtLeastTwo] (i : ℕ) (P : A⟦X⟧) :
    coeff i (OfNat.ofNat k * P) = OfNat.ofNat k * coeff i P := by
  simpa only [Nat.cast_ofNat] using (coeff_natCast_mul (φ := P) (a := OfNat.ofNat k) (n := i))

theorem ProjectedNorm.coeff_general [IsDomain A] [CharZero A] (h : ProjectedNorm r D E c N)
    {n : ℕ} (hl : 1 ≤ n) (hu : n ≤ 6) :
    coeff (2*n) (euler N) = generalSix (r^2) D E c n := by
  have h1 := congrArg (coeff (2*n)) h.deriv
  have h2 := V_P2 r D c (show 2*n ≤ 12 by omega)
  have h3 := V_P3 r D c (show 2*n ≤ 12 by omega)
  have h4 := V_P2 r (D-E) (c+E) (show 2*n ≤ 12 by omega)
  simp only [map_add] at h1
  repeat rw [coeff_num'] at h1
  have hD := moments r D c n hl
  have h0 := moments r (D-E) (c+E) n hl
  simp only [map_add,single_coeff _ _ _ n hl,hD.pairLog_eq,h0.pairLog_eq,
    hD.tripleLog_eq hu,Nat.cast_mul,Nat.cast_ofNat] at h1 h2 h3 h4
  apply mul_left_cancel₀ (by norm_num : (6 : A) ≠ 0)
  unfold generalSix
  unfold pairLog at h2 h3 h4
  unfold tripleLog at h3
  linear_combination 6 * h1 - 6 * h2 + h3 + 6 * h4

end Turns.Reversal.Straight.Boundary
