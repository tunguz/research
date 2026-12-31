import Turns.ReversalWalkTensorMap
import Turns.LaurentNormLaw
/-!
# Weighted homogeneity of the common-turn symbol

Scaling lengths commutes with reduction before and after the reversal
equation, including specialization to scales with zero residue.
-/
noncomputable section
namespace Turns.ReversalTensor
open PowerSeries Walk LaurentNorm
variable {R : Type*} [CommRing R]

private def wt (i : Fin 8) : ℕ := if i.val < 3 then 1 else 2
private def sc (t : R) (r : Fin 8 → R) (i : Fin 8) := t ^ wt i * r i

private theorem scale_factor (t a b u v y x z : R) :
    factor a b u v y (t^2*x) (t*z) =
      factor (t*a) (t^2*b) (t*u) (t^2*v) (t^2*y) x z := by
  unfold factor
  ring

private theorem scale_F (t : R) (r : Fin 8 → R) (x z : R) :
    F (restore r) (t^2*x) (t*z) = F (restore (sc t r)) x z := by
  rw [F, scale_factor, F]
  congr 1 <;> norm_num [alpha, beta, diff, xi, restore, sc, wt] <;> ring

private theorem scale_H (t : R) (r : Fin 8 → R) (x z : R) :
    H (restore r) (t^2*x) (t*z) = H (restore (sc t r)) x z := by
  rw [H, scale_factor, H]
  congr 1
  · congr 1 <;> norm_num [alpha, beta, restore, sc, wt] <;> ring
  · norm_num [omega, alpha, beta, restore, sc, wt]
    ring

private theorem scale_delta (t : R) (r : Fin 8 → R) (x : R) :
    delta (alpha (restore r)) (beta (restore r)) (t^2*x) =
    delta (alpha (restore (sc t r))) (beta (restore (sc t r))) x := by
  norm_num [delta, alpha, beta, restore, sc, wt]
  ring

private theorem scale_tensor (t : R) (r : Fin 8 → R) (x : R) (z : Fin 3 → R) :
    invariantTensor (restore r) (t^2*x) (fun i => t*z i) =
      invariantTensor (restore (sc t r)) x z := by
  have h : restore (sc t r) 4 = t ^ 2 * restore r 4 := rfl
  simp only [invariantTensor, tensor, scale_F, scale_H, scale_delta, h]
  ring

private theorem scaled_C (t : R) (a : Laurent R) :
    scaled t (C a) = C a := by
  ext n
  cases n <;> simp [scaled, coeff_rescale]

theorem scaled_series (t : R) (p : Fin 8 → R) :
    scaled t (series (restore p)) =
      series (restore (fun i => t ^ (if i.val < 3 then 1 else 2 : ℕ) * p i)) := by
  have h : scaled t X = scalar t * X := rescale_X _
  have hs : scaled t ∘ scalar ∘ restore p = scalar ∘ restore p := by
    funext i
    exact scaled_C t _
  have hw : scaled t ∘ (weight true + weight false) =
      fun i => scalar t * ((weight true + weight false : Fin 3 → (Laurent R)⟦X⟧)) i := by
    funext i
    simp only [Function.comp_apply, Pi.add_apply, weight, map_add, map_mul, h, scaled_C, mul_assoc, mul_add]
  rw [series, series, map_restore, map_restore]
  rw [map_invariant]
  simp only [map_pow, h, mul_pow]
  rw [hw]
  have hs' : scaled t ∘ restore (scalar ∘ p) = restore (scalar ∘ p) :=
    by rw [← map_restore]; exact hs
  rw [hs', scale_tensor]
  congr 2
  funext i
  simp only [sc, wt, Function.comp_apply, map_mul, map_pow]

end Turns.ReversalTensor
