import Turns.ReversalPolesSpatialSquare
import Turns.ReversalPolesUniversal
import Turns.ReversalPolesRHSTensor

/-! # Recovering the tensor at the original spatial expansion

The reciprocal coordinate becomes the inverse square of the bond
variable. Scaling the independent perturbation variable by this same
inverse square cancels the corresponding square in the radial argument.
All evaluations here are polynomial.
-/

noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree Reversal.ProjectionMoments ReversalMixed.Universal

private theorem total_map {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (u b d e g i ρ x : R) (z r : Fin 3 → R) :
    ψ (Algebraic.total u b d e g i ρ x z r) =
      Algebraic.total (ψ u) (ψ b) (ψ d) (ψ e) (ψ g) (ψ i) (ψ ρ) (ψ x) (ψ ∘ z) (ψ ∘ r) := by
  simp only [Algebraic.total,Algebraic.F,Algebraic.H,Algebraic.crossTerm,Algebraic.term,
    Function.comp_apply,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_neg]

variable {K : Type*} [Field K] [CharZero K]

private def shift (K : Type*) [CommRing K] : (Three K)⟦X⟧ →+* (L3 K)⟦X⟧ :=
  (rescale ((inv3 K)^2)).comp (PowerSeries.map (inc3 K))

omit [CharZero K] in
private theorem shift_constant (v : Three K) : shift K (C v) = C (inc3 K v) := by
  rw [shift,RingHom.comp_apply,map_C]
  ext1 n
  rw [coeff_rescale,coeff_C]
  split <;> simp_all

omit [CharZero K] in
private theorem shift_square : shift K px * C ((inv3 K)^2) = 1 := by
  rw [px,shift_constant,map_pow,← map_mul C,← mul_pow,X_inv3,one_pow,map_one]

omit [CharZero K] in
private theorem shift_axis (D : Input (Base K)) (φ : Phases (Base K) →+* (L3 K)⟦X⟧)
    (hx : shift K px * Input.Formula.scalar φ D.a₀ = 1)
    (hV : ∀ j, φ (V j) = C ((inv3 K)^2 * inc3 K (ax j Y))) :
    Input.Formula.z D φ (shift K px) = shift K ∘ pz ∧
    Input.Formula.rem D φ (shift K px) = shift K ∘ pr := by
  have hz : Input.Formula.z D φ (shift K px) = shift K ∘ pz := by
    funext j
    apply sub_right_inj (a := 1+shift K px) |>.mp
    rw [Input.Formula.axis D φ _ hx, hV j, map_mul C, ← mul_assoc, shift_square,
      one_mul, ← shift_constant, Y_eq, map_sub, map_add, map_one, map_pow, ax_x,
      map_sub C, map_add C, map_one, map_sub, map_add, map_one]
    rfl
  refine ⟨hz, ?_⟩
  funext j
  apply (Input.Formula.unit_axis D φ _ hx j).mul_left_cancel
  rw [Input.Formula.rem_identity D φ _ hx j,hz]
  have h := congrArg (shift K) (rem_lift (R:=K) j)
  rw [map_mul,map_sub,map_add,map_one,map_pow,map_sub,map_mul,map_ofNat] at h
  exact h.symm

set_option maxHeartbeats 450000 in
theorem tensor_value (M B ρ ℓ P E Q : K) (φ : Phases (Base K) →+* (L3 K)⟦X⟧)
    (ha : φ (const (a K)) = C (inv3 K)^2)
    (ht : φ (const (t K)) = C ((inv3 K)^2) * X)
    (hk : ∀ r, φ (const (k K r)) = C (inc3 K (RepeatDegree.scalar K r)))
    (hV : ∀ j, φ (V j) = C ((inv3 K)^2 * inc3 K (ax j Y))) :
    Input.Formula.value (data M B ρ ℓ P E Q) φ (C (inc3 K (RepeatDegree.scalar K ρ))*X)
      (φ (const (t K))) =
    rescale ((inv3 K)^2) (PowerSeries.map (inc3 K) (ReversalMixed.RHS.tensor M B ρ ℓ P E Q)) := by
  let D := data M B ρ ℓ P E Q
  let ψ := shift K
  let S := Input.Formula.scalar φ
  change Input.Formula.value D φ (C (inc3 K (RepeatDegree.scalar K ρ))*X)
    (S (t K)) = ψ _
  have hx : ψ px * S D.a₀ = 1 := by
    change ψ px * φ (const (a K)) = 1
    rw [ha, ← map_pow C]; exact shift_square
  have hX : S (t K) = ψ X := by
    change φ (const (t K)) = shift K X
    rw [ht,shift,RingHom.comp_apply,map_X,rescale_X]
  have hK (r : K) : S (k K r) = ψ (RepeatDegree.lift K r) :=
    (hk r).trans (shift_constant _).symm
  have hh : 2 * ψ (RepeatDegree.lift K (2:K)⁻¹) = 1 := by
    have h := congrArg (ψ.comp (RepeatDegree.lift K))
      (mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0))
    simpa only [map_mul, map_one, map_ofNat, RingHom.comp_apply] using h
  have hy : C (inc3 K (RepeatDegree.scalar K ρ)) * X = S D.ρ * ψ px := by
    change _ = S (k K ρ * t K) * ψ px
    rw [map_mul,show S (k K ρ) = C (inc3 K (RepeatDegree.scalar K ρ)) from hk _,
      show S (t K) = C ((inv3 K)^2) * X from ht,mul_assoc,mul_comm _ (ψ px),
      ← mul_assoc (ψ px),show ψ px * C ((inv3 K)^2) = 1 from shift_square,one_mul]
  obtain ⟨hz,hr⟩ := shift_axis D φ hx hV
  rw [← Input.Formula.total _ _ _ _ _ _ hh hx hy,hz,hr]
  dsimp only [ReversalMixed.RHS.tensor]
  refine Eq.trans ?_ (total_map ψ (RepeatDegree.lift K M) (RepeatDegree.lift K B)
    (RepeatDegree.lift K M + X * RepeatDegree.lift K P) (X * RepeatDegree.lift K E)
    (X * RepeatDegree.lift K Q + X * RepeatDegree.lift K ρ * RepeatDegree.lift K M * RepeatDegree.lift K B)
    (X * RepeatDegree.lift K ℓ * RepeatDegree.lift K (2:K)⁻¹ + X * RepeatDegree.lift K ρ *
      RepeatDegree.lift K M * RepeatDegree.lift K B) (X * RepeatDegree.lift K ρ) px pz pr).symm
  simp only [D, data, Input.Formula.g, Input.Formula.i,← show S = Input.Formula.scalar φ from rfl,
    map_mul,map_add,hX,hK]
  rw [mul_comm (ψ (RepeatDegree.lift K ρ)) (ψ X),
    mul_comm (ψ (RepeatDegree.lift K ℓ)) (ψ X),
    mul_comm (ψ (RepeatDegree.lift K (2:K)⁻¹)) (ψ X * ψ (RepeatDegree.lift K ℓ))]

end Turns.Reversal.Spatial
