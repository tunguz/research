import Ising.Shared.Criticality.InfraredBounds.Gaussian
import Magnetization.FieldMirror

/-!
# Gaussian domination with a uniform site field

The extremal argument of Appendix A applies even if the shifts on the
bonds do not come from a vertex potential. We use the reflection geometry,
the compactness lemma and the count of nonzero bonds from Li, Li, Qi and
Sun. The two invariances needed here allow an arbitrary uniform site field.
-/

namespace Magnetization

open Ising3D Metric

variable {V : Type*} [DecidableEq V]

theorem fieldZ_pos (Vs : Finset V) (E : Finset (Sym2 V)) (K h : ℝ) (f : V → V → ℝ) :
    0 < fieldZ Vs E K h f :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

private theorem fieldZ_continuous (Vs : Finset V) (E : Finset (Sym2 V)) (K h : ℝ) :
    Continuous (fieldZ Vs E K h) := by
  unfold fieldZ
  refine continuous_finsetSum _ fun S _ => ?_
  exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun e _ => infraTerm_continuous S e)))

/-- The field energy is invariant under relabelling together with the bond energy. -/
private theorem fieldZ_image {W : Type*} [DecidableEq W] {φ : V → W}
    (hinj : Function.Injective φ) (Vs : Finset V) (E : Finset (Sym2 V))
    (K h : ℝ) (g : W → W → ℝ) :
    fieldZ (Vs.image φ) (E.image (Sym2.map φ)) K h g =
      fieldZ Vs E K h (fun x y => g (φ x) (φ y)) := by
  unfold fieldZ
  rw [Finset.powerset_image, Finset.sum_image (Finset.image_injective hinj).injOn]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_image hinj.injOn, Finset.sum_image (Sym2.map.injective hinj).injOn]
  simp only [bubbleSymm_spin_image hinj]
  suffices (∑ e ∈ E, infraTerm g (S.image φ) (Sym2.map φ e)) =
      ∑ e ∈ E, infraTerm (fun x y => g (φ x) (φ y)) S e by rw [this]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y => rw [Sym2.map_mk, infraTerm_mk, infraTerm_mk, bubbleSymm_spin_image hinj,
      bubbleSymm_spin_image hinj]

private theorem fieldZ_shift_free (Vs : Finset V) (E : Finset (Sym2 V))
    (K h : ℝ) (f : V → V → ℝ) (hc : infraCount E f = 0) :
    fieldZ Vs E K h f = fieldZ Vs E K h 0 := by
  refine Finset.sum_congr rfl fun S _ => ?_
  have he : ∑ e ∈ E, infraTerm f S e = ∑ e ∈ E, infraTerm 0 S e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hq : infraQuad f e = 0 := by
      by_contra hf
      exact Finset.card_ne_zero.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hf⟩⟩ hc
    induction e using Sym2.ind with
    | _ x y =>
      rw [infraQuad_mk, sq_eq_zero_iff] at hq
      simp only [infraTerm_mk, hq, Pi.zero_apply, sub_self, zero_div]
  rw [he]

/-- If reflection preserves the maximum, each of its two factors is itself
a maximizer. The original minimizer's count therefore bounds both counts. -/
private theorem pair_minimum {X : Type*} {D : Set X} {Z : X → ℝ} {count : X → ℕ}
    {f p q : X} (hp : p ∈ D) (hq : q ∈ D) (hz : ∀ g, 0 < Z g)
    (hmax : ∀ g ∈ D, Z g ≤ Z f)
    (hmin : ∀ g ∈ D, (∀ t ∈ D, Z t ≤ Z g) → count f ≤ count g)
    (hsq : Z f ^ 2 ≤ Z p * Z q) :
    2 * count f ≤ count p + count q := by
  have hpair (a b : X) (ha : a ∈ D) (hb : b ∈ D) (hs : Z f ^ 2 ≤ Z a * Z b) :
      count f ≤ count a := by
    apply hmin a ha
    intro t ht
    refine (hmax t ht).trans (le_of_mul_le_mul_right ?_ (hz f))
    rw [← sq]
    exact hs.trans (mul_le_mul_of_nonneg_left (hmax b hb) (hz a).le)
  rw [two_mul]
  exact Nat.add_le_add (hpair p q hp hq hsq)
    (hpair q p hq hp (by rwa [mul_comm (Z q)]))

/-- Move a nonzero bond to the reflecting plane. LLQS's count lemma kills
that bond on both reflections, and the magnetic field term factors over
the two halves in `fieldZ_sq_le_mirror`. -/
private theorem improve_count (m : ℕ) [NeZero m] {K : ℝ} (hK : 0 ≤ K) (h : ℝ)
    (g : InfraSite (2 * m) → InfraSite (2 * m) → ℝ)
    (hne : infraCount (infraEdges (2 * m)) g ≠ 0) :
    let E := infraEdges (2 * m)
    let W := fieldZ Finset.univ E K h
    ∃ p q, ‖p‖ ≤ ‖g‖ ∧ ‖q‖ ≤ ‖g‖ ∧ W g ^ 2 ≤ W p * W q ∧
      infraCount E p + infraCount E q < 2 * infraCount E g := by
  obtain ⟨e, he⟩ := Finset.card_ne_zero.mp hne
  obtain ⟨he, hbad⟩ := Finset.mem_filter.mp he
  obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp he
  let y : InfraSite (2 * m) := fun _ => ((m - 1 : ℕ) : ZMod (2 * m))
  let c := x - y
  let u := fun a b => g (a + c) (b + c)
  have hv : (y i).val = m - 1 := by
    have := NeZero.ne m
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have hcross := (infraCross_mem_iff m (i := i) (x := y)).mpr (Or.inr hv)
  have hbad' : infraQuad u s(y, infraRefl (2 * m) i y) ≠ 0 := by
    have heq : y + c = x := by unfold c; abel
    rw [infraRefl_of_val_eq m i hv, infraQuad_mk]
    dsimp only [u]
    rw [add_right_comm y (infraUnit (2 * m) i), heq]
    exact hbad
  have hr := infraRefl_involutive (2 * m) i
  have hd := infraRefl_notMem_infraHalf m i
  have hedges := infraHalfEdges_mem m i
  have hsub := infraCross_subset m i
  have hcount := infraCount_mirror_add_le hr hd hedges hsub u hcross hbad'
  have hz := fieldZ_sq_le_mirror _ hr _ hd _ hedges _ hsub hK h u
  have hinv : fieldZ Finset.univ (infraEdges (2 * m)) K h u =
      fieldZ Finset.univ (infraEdges (2 * m)) K h g := by
    have hrel := fieldZ_image (add_left_injective c) Finset.univ (infraEdges (2 * m)) K h g
    rw [infra_univ_image_add, infraEdges_image_add] at hrel
    exact hrel.symm
  have hc : infraCount (infraEdges (2 * m)) u = infraCount (infraEdges (2 * m)) g :=
    infraCount_translate _ c g
  rw [infraHalf_union_image, ← infraEdges_mirror, hinv] at hz
  rw [← infraEdges_mirror, hc] at hcount
  have hu : ‖u‖ ≤ ‖g‖ := infra_translate_norm_le _ c g
  exact ⟨_, _, (infraMirrorPlus_norm_le _ _ u).trans hu,
    (infraMirrorMinus_norm_le _ _ u).trans hu, hz, by omega⟩

/-- Field version of Gaussian domination on every even torus.
The uniform site field can have either sign. -/
theorem field_gaussian (L : ℕ) [NeZero L] (hL : 2 ∣ L) {K : ℝ} (hK : 0 ≤ K)
    (h : ℝ) (f : InfraSite L → InfraSite L → ℝ) :
    fieldZ Finset.univ (infraEdges L) K h f ≤ fieldZ Finset.univ (infraEdges L) K h 0 := by
  obtain ⟨m, rfl⟩ := hL
  have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by rw [hm, mul_zero])⟩
  let E := infraEdges (2 * m)
  let Z := fieldZ Finset.univ E K h
  let D := closedBall (0 : InfraSite (2 * m) → InfraSite (2 * m) → ℝ) ‖f‖
  have hf : f ∈ D := mem_closedBall_zero_iff.mpr le_rfl
  obtain ⟨g, hg, hmax, hmin⟩ := infra_exists_max_min_count D
    (isCompact_closedBall _ _) ⟨f, hf⟩ Z (fieldZ_continuous _ _ _ _) (infraCount E)
  suffices hc : infraCount E g = 0 from
    (hmax f hf).trans_eq (fieldZ_shift_free _ E K h g hc)
  by_contra hbad
  obtain ⟨p, q, hp, hq, hsq, hlt⟩ := improve_count m hK h g hbad
  have hnorm := mem_closedBall_zero_iff.mp hg
  exact hlt.not_ge (pair_minimum (mem_closedBall_zero_iff.mpr (hp.trans hnorm))
    (mem_closedBall_zero_iff.mpr (hq.trans hnorm)) (fieldZ_pos _ E K h) hmax hmin hsq)

end Magnetization
