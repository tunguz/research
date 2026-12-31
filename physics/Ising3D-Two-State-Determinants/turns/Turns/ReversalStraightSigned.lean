import Turns.ReversalStraightLimitConstruct

/-! # Reconstructing the norm from the signed Euler projection

All coefficients are retained before specialization. The reverse implication
uses characteristic zero to rule out invisible multiples of the characteristic.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries LaurentNorm
variable {A : Type*} [CommRing A] {r D E c : A} {N : A⟦X⟧}

def signed (r D E c : A) : A⟦X⟧ :=
  V (T0 r D E c) + 6 * (V (T1 r D E c 0) - V (T1 r D E c 1)) +
  12 * (V (T2 r D E c 0 0) - V (T2 r D E c 0 1) -
    V (T2 r D E c 1 0) + V (T2 r D E c 1 1))

theorem ProjectedNorm.signed_eq (h : ProjectedNorm r D E c N) :
    euler N = signed r D E c := by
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
  rw [signed,T0_eq,h1,h1',h2,h2',h3,h3']
  linear_combination h.deriv

theorem euler_product {P : A⟦X⟧} (hP : constantCoeff P = 1) :
    euler P * P = X * derivative P := by
  rw [euler,mul_assoc,mul_assoc,invOfUnit_mul _ _ hP,mul_one]

theorem projected_of_signed [IsDomain A] [CharZero A]
    (hN : constantCoeff N = 1) (he : euler N = signed r D E c) :
    ProjectedNorm r D E c N := by
  have ht := topNorm_spec r D E c
  have hn := euler_product hN
  rw [he,← ht.signed_eq] at hn
  rw [Euler.eq_of_logDerivative hn (euler_product ht.constant) hN ht.constant]
  exact ht

theorem projected_iff_signed [IsDomain A] [CharZero A] :
    ProjectedNorm r D E c N ↔ constantCoeff N = 1 ∧ euler N = signed r D E c :=
  ⟨fun h => ⟨h.constant,h.signed_eq⟩,fun h => projected_of_signed h.1 h.2⟩

end Turns.Reversal.Straight.Boundary
