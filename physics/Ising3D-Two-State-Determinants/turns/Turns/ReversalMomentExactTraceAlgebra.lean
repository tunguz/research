import Turns.ReversalMomentExactTrace
import Turns.ReversalWalkGram
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Universal trace identities in the marker ring

The auxiliary polynomial curve need not come from a curve of matrices.
Over an algebraically closed field the Gram construction realizes the
nine invariants, including singular points. Functoriality and injectivity
then give the same trace identity in any characteristic zero domain
that contains the rationals.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries Walk ReversalTensor
open Reversal.Poles (reduced)

private theorem alg_trace {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (v : Fin 9 → K) (n : ℕ) (hn : 0 < n) :
    (coeff n (logOf (series v))).coeff 0 * (n : K) =
      -(6 * MvPolynomial.eval₂Hom (Int.castRingHom K) v (Reversal.T n)) := by
  obtain ⟨A,B,D,rfl⟩ := Reversal.coords_surjective (by norm_num : (2 : K) ≠ 0) v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← detSeries]
  change _ = -(6 * MvPolynomial.eval₂ _ _ _)
  rw [← Reversal.moment_eq]
  have h := LogDet.coeff_logDet_mul (symbol (rule A D fun _ _ => B)) j
  have he : (j : Laurent K) + 1 = AddMonoidAlgebra.single 0 ((j:K)+1) := by
    change _ = algebraMap K (Laurent K) ((j:K)+1)
    rw [map_add, map_one, map_natCast]
  rw [he, mul_comm] at h
  have hc := congrArg (fun f : Laurent K => f.coeff 0) h
  simpa only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, moment, Nat.cast_succ, mul_comm] using hc

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]

theorem log_trace (v : Fin 9 → R) (n : ℕ) (hn : 0 < n) :
    (coeff n (logOf (series v))).coeff 0 * (n : R) =
      -(6 * MvPolynomial.eval₂Hom (Int.castRingHom R) v (Reversal.T n)) := by
  let F := FractionRing R
  let L := AlgebraicClosure F
  let σ : R →+* L := (algebraMap F L).comp (algebraMap R F)
  have hi : Function.Injective σ :=
    (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  apply hi
  rw [map_mul, map_natCast, map_neg, map_mul, map_ofNat σ 6, MvPolynomial.map_eval₂Hom,
    RingHom.ext_int (σ.comp (Int.castRingHom R)) (Int.castRingHom L)]
  have h := alg_trace (σ ∘ v) n hn
  rw [← map_series, RepeatDegree.log_map _ _ (constant_series _), coeff_map,
    AddMonoidAlgebra.coeff_mapRingHom] at h
  exact h

theorem log_restore (v : Fin 8 → R) (n : ℕ) (hn : 0 < n) :
    (coeff (2*n) (logOf (series (restore v)))).coeff 0 * (n : R) =
      -3 * MvPolynomial.eval₂Hom (Int.castRingHom R) v (reduced (2*n)) := by
  have he : MvPolynomial.eval₂Hom (Int.castRingHom R) v (reduced (2*n)) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) (restore v) (Reversal.T (2*n)) := by
    rw [reduced, MvPolynomial.map_eval₂Hom]
    apply MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
    funext i
    fin_cases i <;> simp [Reversal.Poles.insert, restore]
  have h := log_trace (restore v) (2*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [he]
  apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  linear_combination h

end Turns.ReversalMoment
