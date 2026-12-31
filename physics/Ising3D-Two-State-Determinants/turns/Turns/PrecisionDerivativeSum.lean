import Turns.PrecisionDerivativeIdeal
import Turns.PrecisionDecay
import Turns.CycleTransformPointed
import Turns.CycleTraceRootSeries

/-!
# The pointed trace sum at arbitrary precision

Work in the unit disc, reduce the transformed matrix modulo the N-th power
of a contracting ideal, and use the finite matrix formula there. Lifting gives
an unconditional sum. The cyclic factor three is cancelled only in the field,
after taking the limit.
-/

noncomputable section
namespace Turns.Precision
open CyclicAlgebra CycleSeries PowerSeries Filter Topology

theorem pointed_quotient {R : Type*} [CommRing R]
    (δ h a b u v c d : R) (A : Full R)
    (hi : IsUnit (1 - U₀ h * M a b u v c d).det)
    (ht : transform (U₀ h) (M a b u v c d) = A)
    (J : Ideal R) (hA : ∀ i j, A i j ∈ J) (n N : ℕ) :
    Ideal.Quotient.mk (J ^ N) (Walk.moment (rule δ a b u v c d) (n+1)) =
      Ideal.Quotient.mk (J ^ N) (∑ j ∈ Finset.range N, (coeff n (pointed δ h A j)).coeff 0) := by
  let f := Ideal.Quotient.mk (J ^ N)
  have hi' := hi.map f
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_U₀, map_M] at hi'
  have ht' := congrArg f.mapMatrix ht
  rw [map_transform f hi, map_U₀, map_M] at ht'
  have hn := nilpotent (f δ) (f h) (f.mapMatrix A) N (Ideal.map f J) (quotient_nilpotent J N)
    (fun i j => Ideal.mem_map_of_mem f (hA i j))
  simp only [Walk.map_moment, map_rule, map_sum, map_pointed_ct]
  exact moment_pointed _ _ _ _ _ _ _ _ _ N hi' ht' hn n

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem pointed_hasSum_disc (δ h a b u v c d : disc F)
    (hs : Small a b u v c d) (n : ℕ) :
    HasSum (fun j => (disc F).subtype ((coeff n
      (pointed δ h (transform (U₀ h) (M a b u v c d)) j)).coeff 0))
      ((disc F).subtype (Walk.moment (rule δ a b u v c d) (n+1))) := by
  let A := transform (U₀ h) (M a b u v c d)
  have hA : (IsLocalRing.residue (disc F)).mapMatrix A = 0 := by
    unfold A; rw [transform, map_mul, (CyclicAlgebra.small_iff ..).mp hs, Matrix.zero_mul]
  have ha (i j : Label) : ‖(A i j : F)‖ < 1 := by
    apply (disc_small _).mp
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    exact congrArg (fun B : Full (IsLocalRing.ResidueField (disc F)) => B i j) hA
  obtain ⟨r,hr,hlt,hJ⟩ := common_precision A ha
  exact hasSum_of_reduction (u := fun j => (coeff n (pointed δ h A j)).coeff 0)
    hr hlt (pointed_quotient δ h a b u v c d A (hs.unit_det _) rfl _ hJ n)

variable {δ h a b u v c d : F} {A : Full F}

theorem pointed_hasSum
    (hδ : ‖δ‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (ht : transform (U₀ h) (M a b u v c d) = A) (n : ℕ) :
    HasSum (fun j => (coeff n (pointed δ h A j)).coeff 0)
      (Walk.moment (rule δ a b u v c d) (n+1)) := by
  have hs : Small (R := disc F) ⟨a,ha.le⟩ ⟨b,hb.le⟩ ⟨u,hu.le⟩ ⟨v,hv.le⟩
      ⟨c,hc.le⟩ ⟨d,hd.le⟩ := by
    simp only [CyclicAlgebra.Small, disc_small]
    exact ⟨ha,hb,hu,hv,hc,hd⟩
  have hp := pointed_hasSum_disc ⟨δ,hδ⟩ ⟨h,hh⟩ _ _ _ _ _ _ hs n
  have hi := hs.unit_det (U₀ ⟨h,hh⟩)
  simp only [Walk.map_moment, map_rule, map_pointed_ct, map_transform _ hi, map_U₀, map_M] at hp
  rw [← ht]
  exact hp

variable {κ s : F}

/-- Decay of the coefficients of the rescaled logarithmic derivative,
with arbitrary fixed pressure normalization κ. -/
theorem root_decay (hs : ‖s‖ < 1) (κ : F) :
    Tendsto (fun n => 2 * (κ * (Pressure.z (2*n) : F) * s ^ (2*n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp only [id]; omega) tendsto_id
  have hlim : Tendsto (fun n : ℕ => ‖κ‖ * ‖s‖ ^ (2*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hs).comp h).const_mul ‖κ‖
  have hz : Tendsto (fun n => κ * (Pressure.z (2*n) : F) * s ^ (2*n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze hlim (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
      (pow_nonneg (norm_nonneg _) _)
  simpa only [mul_zero] using hz.const_mul 2

variable [CharZero F]

theorem pointed_X_hasSum
    (hδ : ‖δ‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (ht : transform (U₀ h) (M a b u v c d) = A)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n) (n : ℕ) :
    HasSum (fun j => (coeff (2*n) (X * pointed δ h A j)).coeff 0 / 3)
      (2 * (κ * (Pressure.z (2*n) : F) * s ^ (2*n))) := by
  by_cases hn : n = 0
  · subst n
    have hz : Pressure.z 0 = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Pressure.z_cast]
      norm_num
    simp [hz]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*n ≠ 0)
  rw [hk]
  simp only [coeff_succ_X_mul]
  have hs := (pointed_hasSum hδ hh ha hb hu hv hc hd ht k).div_const 3
  rw [hm _ (Nat.succ_pos k), show 6 * κ * (Pressure.z (k+1) : F) * s ^ (k+1) / 3 =
    2 * (κ * (Pressure.z (k+1) : F) * s ^ (k+1)) by ring] at hs
  exact hs

theorem root_hasSum {α γ ξ η p q : F}
    (hδ : ‖δ‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (ht : transform (U₀ h) (M a b u v c d) = M α γ ξ η p q)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n) (n : ℕ) :
    HasSum (fun j => ∑ w : CycleTraceRoot.Root j, (coeff (2*n)
      (CycleTraceRoot.pointed (g δ h) (fun l => X * d⁄dX (g δ h l))
        ((lift F).mapMatrix (M α γ ξ η p q)) w.val)).coeff 0)
      (2 * (κ * (Pressure.z (2*n) : F) * s ^ (2*n))) := by
  have hs := pointed_X_hasSum hδ hh ha hb hu hv hc hd ht hm n
  simpa only [CycleTraceRoot.pointed_X_ct, mul_div_cancel_left₀ _ (by norm_num : (3:F) ≠ 0)]
    using hs

end Turns.Precision
