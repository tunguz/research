import Turns.ReversalMixedQuadraticProjection
import Turns.ReversalMixedQuadraticBridge
import Turns.ReversalMixedQuadraticBridgeView
import Turns.ReversalMixedQuadraticIntegral

/-!
# Clearing the moving quadratic denominator

The two backward shifts drop exactly the two Taylor coefficients that
could receive the negative Laurent part. The resulting series at every
auxiliary degree has poles only at the complementary factor.
-/

noncomputable section
namespace Turns.ReversalMixed.QPower
open PowerSeries Decay Decay.PoleGroup
open Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open Projection.Mixed (row slice packed row_local row_two_lift)

variable {R : Type*} [CommRing R]

private theorem shift_front (M B : R) (P : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧) (h : MoveCap P)
    (i j k : ℕ) :
    step (M-B) M (fun a b => tail i (view P a b)) j k =
      tail (i+1) (view (mulFront (C (C M)) (C (C B)) (C X) X P) j k) := by
  ext1 n
  change lines (step _ _ _) j k n = _
  rw [lines_step,coeff_tail,show n+(i+1)=n+i+1 by omega, view_mulFront P h]
  simp only [applyF,lines,coeff_tail,show n+1+i=n+i+1 by omega]

variable [Algebra ℚ R]

def rows (M B P E Q : R) (j k : ℕ) := row M B P E Q 2 (2,k,j)

private theorem rows_view (M B P E Q : R) :
    rows M B P E Q =
      view (pairRows (C (C M)) (C (C B)) (C X) X (C (C P)) (C (C E)) (C (C Q))) := by
  funext j k
  rw [view,← pairRows_moved]
  rfl


omit [Algebra ℚ R] in
private theorem double_shift (M B : R) (F : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧)
    (hc : MoveCap F) (j k : ℕ) :
    step (M-B) M (step (M-B) M (view F)) j k =
      tail 2 (view (mulFront (C (C M)) (C (C B)) (C X) X
        (mulFront (C (C M)) (C (C B)) (C X) X F)) j k) := by
  let W := mulFront (C (C M)) (C (C B)) (C X) X
  have h₀ : view F = fun a b => tail 0 (view F a b) := by
    funext a b
    ext1 n
    rw [coeff_tail]
    rfl
  have h₁ : step (M-B) M (view F) = fun a b => tail 1 (view (W F) a b) := by
    exact (congrArg (step (M-B) M) h₀).trans (funext fun a => funext fun b =>
      shift_front M B F hc 0 a b)
  rw [h₁]
  exact shift_front M B (W F) (hc.mulFront _ _ _ _) 1 j k

theorem rows_local (M B P E Q : R) (j k : ℕ) :
    Localized (PoleGroup.factor (M+B))
      (step (M-B) M (step (M-B) M (rows M B P E Q)) j k) := by
  rw [rows_view, double_shift M B _ (pairRows_cap _ _ _ _ _ _ _)]
  apply Localized.tail
  apply view_local
  intro n r
  rw [map_add, map_add]
  exact pairRows_local (C (C M)) (C (C B)) (C X) X (C (C P)) (C (C E)) (C (C Q)) n r


omit [Algebra ℚ R] in
theorem map_step {S : Type*} [CommRing S] (φ : R →+* S) (c M : R) (z : ℕ → ℕ → R⟦X⟧) :
    (fun j k => PowerSeries.map φ (step c M z j k)) =
      step (φ c) (φ M) (fun j k => PowerSeries.map φ (z j k)) := by
  funext j k
  ext1 n
  change _ = lines (step _ _ _) j k n
  rw [coeff_map]
  change φ (lines (step c M z) j k n) = _
  rw [lines_step, lines_step]
  have he : lines (fun j k => PowerSeries.map φ (z j k)) =
      fun j k n => φ (lines z j k n) := by
    funext j k n
    exact coeff_map φ n _
  rw [he, map_applyF]

omit [Algebra ℚ R] in
theorem step_scale (c M a : R) (f : ℕ → ℕ → R⟦X⟧) :
    step c M (fun j k => C a * f j k) = fun j k => C a * step c M f j k := by
  funext j k
  ext1 n
  change lines (step _ _ _) j k n = _
  rw [coeff_C_mul]
  change _ = a * lines (step _ _ _) j k n
  rw [lines_step,lines_step]
  simp only [applyF,lines,coeff_C_mul]
  split_ifs <;> ring

variable {T : Type*} [CommRing T]
open Turns.Reversal.ProjectionMoments.Pole (D D_map)

theorem descent (φ : T →+* R) (hφ : Function.Injective φ)
    (M B P E Q a : T) (z : ℕ → ℕ → T⟦X⟧)
    (hz : ∀ j k, PowerSeries.map φ (z j k) =
      C (φ a) * rows (φ M) (φ B) (φ P) (φ E) (φ Q) j k) :
    (∀ j k, Localized (D M B 2) (z j k)) ∧
    (∀ j k, Localized (PoleGroup.factor (M+B))
      (step (M-B) M (step (M-B) M z) j k)) := by
  have hs {A : Polynomial R} : Localized A (C (φ a)) := by
    rw [← Polynomial.coe_C]
    exact Localized.polynomial _
  constructor
  · intro j k
    apply Localized.of_map hφ
    rw [D_map, hz]
    exact hs.mul (row_local _ _ _ _ _ 2 (by decide) (2,k,j))
  · intro j k
    apply Localized.of_map hφ
    have he := map_step φ (M-B) M (step (M-B) M z)
    rw [map_step φ (M-B) M z, show (fun j k => PowerSeries.map φ (z j k)) = _
      from funext fun i => funext fun t => hz i t, map_sub, step_scale, step_scale] at he
    rw [congrFun (congrFun he j) k]
    rw [show (PoleGroup.factor (M+B)).map φ = PoleGroup.factor (φ M+φ B) by
      simp [PoleGroup.factor]]
    exact hs.mul (rows_local (φ M) (φ B) (φ P) (φ E) (φ Q) j k)

end Turns.ReversalMixed.QPower
