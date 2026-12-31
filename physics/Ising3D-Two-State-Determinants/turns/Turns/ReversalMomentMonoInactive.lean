import Turns.ReversalMomentAxisFaceCT

/-! # Projection on the two independent inactive phases

At τ = 0 the two inactive factors are 2 − u − u⁻¹ and 2 − v − v⁻¹.
Each integer exponent is nonnegative on the selected face. Factoring the
constant term along independent axes leaves two central binomial factors.
-/

noncomputable section
namespace Turns.ReversalMoment.Mono

open AddMonoidAlgebra (single)
open scoped LaurentPolynomial

abbrev Plane (K : Type*) [CommRing K] := AddMonoidAlgebra K (ℤ × ℤ)

def d₂ (K : Type*) [CommRing K] : Plane K := 2 - single (1,0) 1 - single (-1,0) 1
def d₃ (K : Type*) [CommRing K] : Plane K := 2 - single (0,1) 1 - single (0,-1) 1

variable {K : Type*} [CommRing K]

def left (K : Type*) [CommRing K] : K[T;T⁻¹] →+* Plane K :=
  AddMonoidAlgebra.mapDomainRingHom K (AddMonoidHom.inl ℤ ℤ)

def right (K : Type*) [CommRing K] : K[T;T⁻¹] →+* Plane K :=
  AddMonoidAlgebra.mapDomainRingHom K (AddMonoidHom.inr ℤ ℤ)

@[simp] theorem left_single (n : ℤ) (a : K) :
    left K (single n a) = single (n,0) a := by
  rw [left, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp] theorem right_single (n : ℤ) (a : K) :
    right K (single n a) = single (0,n) a := by
  rw [right, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem ct_independent (f g : K[T;T⁻¹]) :
    (left K f * right K g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' h h' => simp [add_mul,h,h']
  | single i a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' h h' => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h']
    | single j b =>
      rw [left_single, right_single, AddMonoidAlgebra.single_mul_single]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [Prod.ext_iff,Finsupp.single_apply,hi,hj,-LaurentPolynomial.single_eq_C_mul_T]

@[simp] theorem left_phaseD (K : Type*) [CommRing K] :
    left K (Cone.phaseD K) = d₂ K := by
  simp only [Cone.phaseD, LaurentPolynomial.T, map_ofNat, map_sub, left_single, d₂]

@[simp] theorem right_phaseD (K : Type*) [CommRing K] :
    right K (Cone.phaseD K) = d₃ K := by
  simp only [Cone.phaseD, LaurentPolynomial.T, map_ofNat, map_sub, right_single, d₃]

theorem ct_planes (K : Type*) [CommRing K] (m n : ℕ) :
    (d₂ K ^ m * d₃ K ^ n).coeff 0 =
      (Nat.centralBinom m : K) * (Nat.centralBinom n : K) := by
  rw [← left_phaseD, ← right_phaseD, ← map_pow, ← map_pow, ct_independent,
    Cone.phaseD_ct, Cone.phaseD_ct]

theorem ct_planes_mul (K : Type*) [CommRing K] (m n : ℕ) (a : K) :
    (single 0 a * d₂ K ^ m * d₃ K ^ n).coeff 0 =
      a * ((Nat.centralBinom m : K) * (Nat.centralBinom n : K)) := by
  rw [mul_assoc,AddMonoidAlgebra.coeff_single_zero_mul,ct_planes]

end Turns.ReversalMoment.Mono
