import Turns.ReversalPolesTensor

/-!
# Initial forms of the repeated pole over the ternary field

Extract the weight-n part of the integral walk row before reducing its
coefficients. This order of operations is valid even if three divides n.
-/
noncomputable section
namespace Turns.Reversal.Poles.RepeatWalk
open MvPolynomial

def reducedInitial (n : ℕ) : MvPolynomial (Fin 6) (ZMod 3) :=
  weightedHomogeneousComponent Repeated.weight n
    (eval₂Hom (Int.castRingHom _) (input (C (-1)) 0 X) (T (2*n)))

variable {R S : Type*} [CommRing R] [CommRing S]

private def initialRow (v : R) (n : ℕ) : MvPolynomial (Fin 6) R :=
  weightedHomogeneousComponent Repeated.weight n
    (eval₂Hom (Int.castRingHom _) (input (C v) 0 X) (T (2*n)))

private theorem map_weight (f : R →+* S) (n : ℕ) (P : MvPolynomial (Fin 6) R) :
    MvPolynomial.map f (weightedHomogeneousComponent Repeated.weight n P) =
      weightedHomogeneousComponent Repeated.weight n (MvPolynomial.map f P) := by
  ext d
  rw [coeff_map, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    coeff_map]
  split <;> simp

private theorem map_initialRow (f : R →+* S) (v : R) (n : ℕ) :
    MvPolynomial.map f (initialRow v n) = initialRow (f v) n := by
  rw [initialRow, map_weight, map_eval₂Hom, initialRow]
  congr 1
  apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  change (MvPolynomial.map f) ∘ input (C v) 0 X = _
  rw [map_input, map_C, map_zero]
  simp only [Function.comp_def, map_X]

private theorem eval_initialRow (f : R →+* S) (v : R) (x : Fin 6 → R) (n : ℕ) :
    f (eval x (initialRow v n)) = eval (f ∘ x) (initialRow (f v) n) := by
  rw [MvPolynomial.map_eval, map_initialRow]

private theorem row_at_zero {K : Type*} [Field K] (n : ℕ) (hn : n ≠ 0) :
    (W K n).coeff 0 = eval₂Hom (Int.castRingHom _) (input (C (2:K)⁻¹) 0 X) (T (2*n)) := by
  change Polynomial.constantCoeff (integral (2:K)⁻¹ n) = _
  rw [map_integral _ n hn]
  simp

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

private theorem half_residue [CharP (ClosedResidue K) 3]
    (v : integers K) (hv : (v : K) = (2:K)⁻¹) : residue v = -1 := by
  have hu : 2*v = 1 := by
    apply Subtype.ext
    change (integers K).subtype (2*v) = (integers K).subtype 1
    rw [map_mul, map_ofNat, map_one]
    change 2 * (v : K) = 1
    rw [hv, mul_inv_cancel₀ (show (2:K) ≠ 0 by norm_num)]
  have he := congrArg residue hu
  rw [map_mul, map_ofNat, map_one] at he
  have h₃ : (3 : ClosedResidue K) = 0 := by
    simpa using CharP.cast_eq_zero (ClosedResidue K) 3
  linear_combination -he + residue v*h₃

theorem at_initial (h₃ : ‖(3 : K)‖ < 1) [CharP (ClosedResidue K) 3]
    {p : Fin 6 → integers K} {a : ℕ → integers K} (ha : InitialForms p a)
    (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 16) :
    residue (a n) = eval₂Hom (Residue.embed (ClosedResidue K)) (residue ∘ p)
      (reducedInitial n) := by
  let v : integers K := ⟨(2:K)⁻¹, show ‖(2:K)⁻¹‖ ≤ 1 by rw [norm_inv, Leading.norm_two h₃]; simp⟩
  have he : a n = eval p (initialRow v n) := by
    apply Subtype.ext
    change (a n : K) = (integers K).subtype _
    rw [eval_initialRow, ha n hn hm, ← tensorWalk (K:=K) n n (fun i => (p i : K)),
      row_at_zero _ (by omega)]
    rfl
  rw [he, eval_initialRow, half_residue v rfl,
    ← eval_comp_map, RingHom.comp_apply]
  change _ = eval (residue ∘ p) (MvPolynomial.map _ (initialRow (-1 : ZMod 3) n))
  rw [map_initialRow, map_neg, map_one]

end Turns.Reversal.Poles.RepeatWalk
