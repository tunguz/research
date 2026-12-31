import Turns.ReversalMomentResidueSubst
import Turns.ReversalMomentExactTrace

/-!
# Restoring the tensor from the weighted symbol

After specializing weight to 1 and the Laurent coordinates to the
three phase denominators, the numerator is the original determinant
over the ring of formal bond and parameter series. No limit is involved.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor ReversalTensor RepeatDegree

variable {K : Type*} [CommRing K]

def constant (a : K) : S K := C (AddMonoidAlgebra.single 0 a)

theorem half {h : K} (hh : 2*h = 1) : 2*constant h = 1 := by
  let φ : K →+* S K := C.comp AddMonoidAlgebra.singleZeroRingHom
  have he := congrArg φ hh
  rw [map_mul, map_ofNat, map_one] at he
  exact he

theorem clear (h x j q p e g b : K) (hh : 2*h = 1) :
    D 0 * D 1 * D 2 * symbol x j q p e g b =
      invariantTensor (restore (point ((1-scalar x)*constant h) (scalar j) (scalar q)
        (w^2*scalar p) (w^2*scalar e) (w^2*scalar g) (w*scalar b)))
        (1-τ) (fun i => 2-τ-D i) := by
  have hx : 1 - 2*((1-scalar x)*constant h) = scalar x := by
    rw [mul_left_comm, half hh, mul_one, sub_sub_cancel]
  have hi : (D 0 * D 1 * D 2 : S K) * (invD 0 * invD 1 * invD 2) = 1 := by
    rw [mul_comm, mul_mul_mul_comm, invD_D, mul_mul_mul_comm, invD_D, invD_D, one_mul, one_mul]
  rw [symbol, ← mul_assoc, hi, one_mul, pole_tensor _ _ _ _ _ _ _ _ D, hx]

abbrev ι (K : Type*) [CommRing K] := PowerSeries.map (bonds K)

theorem bonds_constant (x : K) :
    ι K (constant x) = C (ReversalTensor.scalar x) := by
  simp [ι,constant,bonds_single]

theorem bonds_scalar (x : K) :
    ι K (scalar x) = X * C (ReversalTensor.scalar x) := by
  rw [show scalar x = constant x * X by rfl, map_mul, bonds_constant, mul_comm, ι, map_X]

theorem bonds_D (i : Fin 3) : ι K (D i) = C (bondD i) := by
  fin_cases i <;> simp [ι,D,v,axis,bonds_single]

theorem bonds_w : ι K w = 1 := by
  simp [ι,w,v,bonds_single]

theorem bonds_τ : ι K τ = C (1-X^2) := by
  simp [ι,τ,v,bonds_single]

theorem bonds_u : ι K (1-τ) = C (X^2) := by
  rw [map_sub, map_one, bonds_τ, map_sub, map_one, sub_sub_cancel]

theorem bonds_z (i : Fin 3) : ι K (2-τ-D i) = C (weight true i + weight false i) := by
  rw [map_sub,map_sub,map_ofNat,bonds_τ,bonds_D,bondD]
  simp only [map_sub,map_add,map_one]
  ring

theorem map_point {R : Type*} [CommRing R] (φ : K →+* R) (r j q p e g b : K) :
    φ ∘ point r j q p e g b =
      point (φ r) (φ j) (φ q) (φ p) (φ e) (φ g) (φ b) := by
  funext i
  fin_cases i <;> simp [point,map_ofNat]

def line (x : K) : (Bond K)⟦X⟧ := X * C (ReversalTensor.scalar x)

theorem bonds_clear (h x j q p e g b : K) (hh : 2*h = 1) :
    C (denominator K) * ι K (symbol x j q p e g b) =
      invariantTensor (restore (point ((1-line x)*C (ReversalTensor.scalar h)) (line j) (line q)
        (line p) (line e) (line g) (line b)))
        (C (X^2)) (fun i => C (weight true i + weight false i)) := by
  have hz : ι K ∘ (fun i => 2-τ-D i) = (fun i => C (weight true i + weight false i)) :=
    funext bonds_z
  have he := congrArg (ι K) (clear h x j q p e g b hh)
  rw [map_invariant,map_restore,map_point,bonds_u,hz] at he
  simp only [map_mul,bonds_D,map_sub,map_one,map_pow,bonds_w,one_pow,one_mul,
    bonds_constant,bonds_scalar] at he
  rw [denominator,map_mul,map_mul]
  rw [map_pow]
  unfold line
  exact he

end Turns.ReversalMoment.Cone
