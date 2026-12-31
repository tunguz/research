import Turns.ReversalFirstExpansionBase
import Turns.ReversalFirstCoordPointed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Reversal moments as sums over rooted words

Reduce the original matrices in the norm valuation ring. The determinant
identity then gives a congruence modulo every power of one small ideal,
including powers beyond the Taylor coefficient in question. Passing to
the limit gives the desired sum before division by three.
-/

noncomputable section
namespace Turns.ReversalFirst
open PowerSeries CyclicAlgebra CycleSeries Precision

theorem pointed_quotient {R : Type*} [CommRing R]
    (δ h : R) (A B C : Walk.Mat R) (hK : A - C = !![1,0;0,δ]) (P : Full R)
    (hi : IsUnit (1 - U₀ h * couple C B).det)
    (ht : transform (U₀ h) (couple C B) = P)
    (J : Ideal R) (hP : ∀ i j, P i j ∈ J) (n N : ℕ) :
    Ideal.Quotient.mk (J ^ N) (Walk.moment (Walk.rule A C (fun _ _ => B)) (n+1)) =
      Ideal.Quotient.mk (J ^ N) (∑ j ∈ Finset.range N, (coeff n (pointed δ h P j)).coeff 0) := by
  let f := Ideal.Quotient.mk (J ^ N)
  have hi' := hi.map f
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_U₀, map_couple] at hi'
  have ht' := congrArg f.mapMatrix ht
  rw [map_transform f hi, map_U₀, map_couple] at ht'
  have hK' := congrArg f.mapMatrix hK
  rw [map_sub, map_straight] at hK'
  have hn := nilpotent (f δ) (f h) (f.mapMatrix P) N (Ideal.map f J) (quotient_nilpotent J N)
    (fun i j => Ideal.mem_map_of_mem f (hP i j))
  simp only [Walk.map_moment, Walk.map_rule, map_sum, map_pointed_ct]
  exact ReversalFirst.moment_pointed _ _ _ _ _ hK' _ N hi' ht' hn n

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem pointed_hasSum_disc (δ h : disc F) (A B C : Walk.Mat (disc F))
    (hK : A - C = !![1,0;0,δ])
    (hi : IsUnit (1 - U₀ h * couple C B).det)
    (hz : (IsLocalRing.residue (disc F)).mapMatrix (couple C B) = 0) (n : ℕ) :
    HasSum (fun j => (disc F).subtype ((coeff n
      (pointed δ h (transform (U₀ h) (couple C B)) j)).coeff 0))
      ((disc F).subtype (Walk.moment (Walk.rule A C (fun _ _ => B)) (n+1))) := by
  let P := transform (U₀ h) (couple C B)
  have hP : (IsLocalRing.residue (disc F)).mapMatrix P = 0 := by
    unfold P; rw [transform, map_mul, hz, Matrix.zero_mul]
  have ha (i j : Label) : ‖(P i j : F)‖ < 1 := by
    apply (disc_small _).mp
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    exact congrArg (fun B : Full (IsLocalRing.ResidueField (disc F)) => B i j) hP
  obtain ⟨r,hr,hlt,hJ⟩ := common_precision P ha
  exact hasSum_of_reduction (u := fun j => (coeff n (pointed δ h P j)).coeff 0)
    hr hlt (ReversalFirst.pointed_quotient δ h A B C hK P hi rfl _ hJ n)

variable {δ h : F} {A B C : Walk.Mat F} {P : Full F}

theorem pointed_hasSum
    (hK : A - C = !![1,0;0,δ]) (hδ : ‖δ‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1)
    (ht : transform (U₀ h) (couple C B) = P) (n : ℕ) :
    HasSum (fun j => (coeff n (pointed δ h P j)).coeff 0)
      (Walk.moment (Walk.rule A C (fun _ _ => B)) (n+1)) := by
  let f := (disc F).subtype
  let d : disc F := ⟨δ,hδ⟩
  let u : disc F := ⟨h,hh⟩
  let b : Walk.Mat (disc F) := Matrix.of fun i j => ⟨B i j, (hs i j).1.le⟩
  let c : Walk.Mat (disc F) := Matrix.of fun i j => ⟨C i j, (hs i j).2.le⟩
  let a : Walk.Mat (disc F) := !![1,0;0,d] + c
  have ha : f.mapMatrix a = A := by
    unfold a
    rw [map_add, map_straight]
    exact (sub_eq_iff_eq_add.mp hK).symm
  have hz : (IsLocalRing.residue (disc F)).mapMatrix (couple c b) = 0 := by
    ext (i|i) (j|j) <;> apply (IsLocalRing.residue_eq_zero_iff _).mpr <;>
      apply (disc_small _).mpr <;> simp [couple, D_apply] <;>
      split <;> first | exact (hs _ _).1 | exact (hs _ _).2
  have hi : IsUnit (1 - U₀ u * couple c b).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_sub, map_one, map_mul,
      hz, Matrix.mul_zero, sub_zero, Matrix.det_one]
    exact one_ne_zero
  have hp := ReversalFirst.pointed_hasSum_disc d u a b c (add_sub_cancel_right _ _) hi hz n
  simp only [Walk.map_moment, Walk.map_rule, map_pointed_ct, map_transform _ hi, map_U₀,
    map_couple] at hp
  rw [← ht, ← ha]
  exact hp

variable [CharZero F] {x : Parameters F}

theorem root_hasSum
    (hK : A - C = !![1,0;0,x.δ]) (hx : x.Small) (hh : ‖h‖ ≤ 1)
    (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1)
    (ht : transform (U₀ h) (couple C B) = x.block) (n : ℕ) :
    HasSum (fun j => ∑ w : CycleTraceRoot.Root j, (coeff (2*n)
      (CycleTraceRoot.pointed (g x.δ h) (fun l => X * d⁄dX (g x.δ h l))
        ((lift F).mapMatrix x.block) w.val)).coeff 0)
      (if n = 0 then 0 else Walk.moment (Walk.rule A C (fun _ _ => B)) (2*n) / 3) := by
  have H : HasSum (fun j => (coeff (2*n) (X * pointed x.δ h x.block j)).coeff 0 / 3)
      (if n = 0 then 0 else Walk.moment (Walk.rule A C (fun _ _ => B)) (2*n) / 3) := by
    by_cases hn : n = 0
    · subst n
      simp
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*n ≠ 0)
    rw [ite_eq_right hn, hk]
    simp only [coeff_succ_X_mul]
    exact (ReversalFirst.pointed_hasSum hK hx.delta.le hh hs ht k).div_const 3
  simpa only [ReversalFirst.pointed_X_ct, mul_div_cancel_left₀ _ (by norm_num : (3:F) ≠ 0)] using H


open Leading.TraceWord

/-- Convert each separate slow-series evaluation into the single
unconditional sum over all lengths, rooted words and slow degrees. -/
theorem rooted_of_word [CompleteSpace F]
    (hK : A - C = !![1,0;0,x.δ]) (hx : x.Small) (hh : ‖h‖ ≤ 1)
    (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1)
    (ht : transform (U₀ h) (couple C B) = x.block)
    (hw : ∀ (n r : ℕ) (w : Rooted r),
      (∑' d : Fin 3 → ℕ, ((coeff n (Decay.expand (kernel ⟨r,w,d⟩)) : ℤ) : F) *
        (x.δ ^ (∑ j, d j) * ∏ i, x.block (w.val i) (w.val (i+1)))) =
      (coeff (2*n) (CycleTraceRoot.pointed (g x.δ h) (fun l => X * d⁄dX (g x.δ h l))
        ((lift F).mapMatrix x.block) w.val)).coeff 0) :
    RootedExpansion x A B C := by
  refine ⟨0,fun n => ?_⟩
  rw [ReversalFirst.sum_words hx]
  simp_rw [word_trace_product, hw]
  exact ReversalFirst.root_hasSum hK hx hh hs ht n

end Turns.ReversalFirst
