import Turns.ReversalWalkTensorSymbol
import Turns.WalkTrace

/-!
# Specialization, reduction, and the straight factors

Only the nine invariants need to be integral for a reduction of the determinant
series. The straight series are evaluated via a two-state companion matrix
whose walks never change their initial ray.
-/

noncomputable section
namespace Turns.ReversalTensor
open PowerSeries Walk

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_invariant (φ : R →+* S) (p : Fin 9 → R) (x : R) (z : Fin 3 → R) :
    φ (invariantTensor p x z) = invariantTensor (φ ∘ p) (φ x) (φ ∘ z) := by
  simp only [invariantTensor, tensor, F, H, factor, xi, diff, omega, beta, delta, alpha,
    Function.comp_apply, map_add, map_mul, map_pow, map_sub, map_ofNat, map_one]

theorem map_restore (φ : R →+* S) (r : Fin 8 → R) :
    φ ∘ restore r = restore (φ ∘ r) := by
  funext i
  fin_cases i <;> simp [restore, map_ofNat]

@[simp] theorem constant_series (p : Fin 9 → R) :
    constantCoeff (series p) = 1 := by
  rw [series, map_invariant]
  simp [invariantTensor, tensor, F, H, factor, weight0, omega]

theorem map_weight (φ : R →+* S) (b : Bool) (i : Fin 3) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (weight b i) = weight b i := by
  simp [weight]

theorem map_scalar (φ : R →+* S) (a : R) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (scalar a) = scalar (φ a) := by
  change PowerSeries.map _ (C (AddMonoidAlgebra.single 0 a)) = C (AddMonoidAlgebra.single 0 (φ a))
  rw [map_C, AddMonoidAlgebra.mapRingHom_single]

theorem map_series (φ : R →+* S) (p : Fin 9 → R) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (series p) = series (φ ∘ p) := by
  rw [series, map_invariant, series, map_pow, map_X]
  congr 1
  · exact funext fun i => map_scalar φ (p i)
  · funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, map_weight]

theorem series_lift (φ : R →+* S) (A B D : Mat S) (r : Fin 8 → R)
    (h : Reversal.coords A B D = restore (φ ∘ r)) :
    LogDet.detSeries (symbol (rule A D fun _ _ => B)) =
      PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (series (restore r)) := by
  rw [detSeries, map_series, h, map_restore]

theorem restore_straight {r : Fin 8 → R} (h : IsStraight r) :
    series (restore r) =
      straightProduct (scalar (r 0)) (scalar (r 3)) (weight true) (weight false) := by
  rw [series, map_restore]
  refine straight_tensor ?_ _ _ _ weight_mul
  rcases h with ⟨hb, he, hg, hi, hh, h'⟩
  refine ⟨by simp [hb], by simp [he], by simp [hg], by simp [hi], by simp [hh], ?_⟩
  rcases h' with h' | h'
  · left
    simp [h']
  · right
    simpa only [Function.comp_apply, map_sub, map_ofNat, map_pow, map_mul] using
      congrArg scalar h'

def companion (a d : R) : Mat R := !![a, -d; 1, 0]

theorem companion_det (a d : R) :
    LogDet.detSeries (symbol (rule (companion a d) 0 fun _ _ => 0)) =
      straightProduct (scalar a) (scalar d) (weight true) (weight false) := by
  let r : Fin 8 → R := ![a,0,0,d,0,0,0,0]
  have hc : Reversal.coords (companion a d) 0 0 = restore r := by
    funext i
    fin_cases i <;> simp [Reversal.coords, companion, restore, r, Matrix.det_fin_two, Matrix.trace_fin_two]
  rw [detSeries, hc]
  exact restore_straight (by simp [IsStraight, r])

private theorem only_straight (A : Mat R) (n : ℕ) (i j : State) (d : Site)
    (hd : d ≠ n • Walk.step i.1) :
    walks (rule A 0 (fun _ _ => 0)) n i j d = 0 := by
  induction n generalizing i d with
  | zero => simp [walks, show d ≠ 0 by simpa using hd]
  | succ n ih =>
    rw [walks]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.1 = k.1
    · apply mul_eq_zero_of_right
      apply ih
      rw [← hk]
      intro he
      apply hd
      rw [succ_nsmul, ← he]
      abel
    · simp [rule, hk]

theorem straight_moment (A : Mat R) (n : ℕ) (hn : n ≠ 0) :
    moment (rule A 0 (fun _ _ => 0)) n = 0 := by
  rw [moment_walks]
  apply Finset.sum_eq_zero
  intro i _
  apply only_straight
  intro he
  have ht := congrFun he i.1.1
  cases hi : i.1.2 <;> simp [Pi.smul_apply, Walk.step, hi, hn] at ht
  exact hn (by exact_mod_cast ht.symm)

/-- The constant term of the formal logarithm vanishes identically on the
two straight loci, even if the presented matrices are not simultaneously
triangular in the given basis. -/
theorem straight_log [Algebra ℚ R] {r : Fin 8 → R} (h : IsStraight r) (n : ℕ) :
    (coeff n (logOf (series (restore r)))).coeff 0 = 0 := by
  rw [restore_straight h, ← companion_det]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (LogDet.constantCoeff_detSeries _)]
    simp
  | succ n =>
    rw [LogDet.coeff_logDet, show algebraMap ℚ (Laurent R) (-(n + 1 : ℚ)⁻¹) =
        AddMonoidAlgebra.single 0 (algebraMap ℚ R (-(n+1:ℚ)⁻¹)) from rfl,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
    exact mul_eq_zero_of_right _ (straight_moment _ _ (Nat.succ_ne_zero n))

end Turns.ReversalTensor
