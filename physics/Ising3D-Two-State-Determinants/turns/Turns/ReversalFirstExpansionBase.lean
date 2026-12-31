import Turns.ReversalFirstPrecision
import Turns.CycleTraceRootSeries
import Turns.PrecisionDerivativeIdeal

/-!
# Cyclic projection and convergence for uniform turning blocks

For a uniform block all four label pairs have independent same-axis
and distinct-axis weights. Rotation still preserves every entry.
The derivative is pointed before the three axis choices are identified.
-/

noncomputable section
namespace Turns.ReversalFirst
open CyclicAlgebra Matrix PowerSeries

section Algebra
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_couple (f : R →+* S) (C B : Walk.Mat R) :
    f.mapMatrix (couple C B) = couple (f.mapMatrix C) (f.mapMatrix B) := by
  ext (i | i) (j | j) <;> simp [RingHom.mapMatrix_apply, couple, D_apply] <;> split <;> rfl

theorem map_straight (f : R →+* S) (δ : R) :
    f.mapMatrix (!![1,0;0,δ] : Walk.Mat R) = !![1,0;0,f δ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

open CycleTraceRoot
open CycleSeries (g lift)

theorem rotate_block (x : Parameters R) (j : Axis) (i k : State) :
    (lift R).mapMatrix x.block (rotate j i) (rotate j k) =
      rotateS R j ((lift R).mapMatrix x.block i k) := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rotateS_lift]
  cases i <;> cases k <;> simp [Parameters.block, D_apply, rotate]

theorem pointed_X_ct (δ h : R) (x : Parameters R) (n i : ℕ) :
    (coeff i (X * CycleSeries.pointed δ h x.block n)).coeff 0 =
      3 * ∑ w : Root n, (coeff i (pointed (g δ h) (fun l => X * d⁄dX (g δ h l))
        ((lift R).mapMatrix x.block) w.val)).coeff 0 := by
  have hd (j : Axis) (l : State) :
      X * d⁄dX (g δ h (rotate j l)) = rotateS R j (X * d⁄dX (g δ h l)) := by
    rw [rotateS_g, rotateS_d, map_mul]
    simp only [rotateS, map_X]
  have hX := trace_pointed_equivariant (g δ h) ((X : CycleSeries.S R) • (fun l => d⁄dX (g δ h l)))
    ((lift R).mapMatrix x.block) n (CT R i) (rotateS R)
    (CT_rotateS i) (rotateS_g δ h) hd (rotate_block x)
  rw [diagonal_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul] at hX
  exact hX

end Algebra

open Leading.TraceWord Filter Topology

theorem word_trace_product {F : Type*} [CommRing F] (x : Parameters F) {n : ℕ}
    (r : Rooted n) (d : Fin 3 → ℕ) :
    traceProduct (index ⟨n,r,d⟩) x =
      x.δ ^ (∑ j, d j) * ∏ i, x.block (r.val i) (r.val (i+1)) := by
  have he (i : Fin (n+1)) : (mkIndex r.val (∑ j, d j)).state i = r.val i := by
    change (if i ∈ active r.val then Sum.inl (axis (r.val i)) else Sum.inr (axis (r.val i))) = r.val i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    cases r.val i <;> simp [axis]
  change x.δ ^ (∑ j, d j) * (∏ i : Fin (n+1), x.block
    ((mkIndex r.val (∑ j, d j)).state i) ((mkIndex r.val (∑ j, d j)).state (i+(1:Fin (n+1))))) = _
  simp_rw [he]

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {x : Parameters F}

theorem summable_words (hx : x.Small) (a : Index → ℤ) :
    Summable (fun i => (a i : F) * traceProduct (index i) x) := by
  classical
  obtain ⟨q,hq,hlt,h⟩ := geometric hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).comp Precision.degree_proper
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have hf := eventually_cofinite.mp (ht.eventually_lt_const hε)
  refine ⟨hf.toFinset, ?_⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_left]
    rintro ⟨he,hs⟩
    rw [Finset.sum_insert hi]
    have hin : q ^ ((index i).degree + (index i).len) < ε :=
      not_not.mp (mt (hf.mem_toFinset (a := i)).mpr he)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (ih hs))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one F _)).trans_lt
      ((h _).trans_lt hin)

theorem sum_words (hx : x.Small) (a : Index → ℤ) (l : F) :
    HasSum (fun i => (a i : F) * traceProduct (index i) x) l ↔
    HasSum (fun n => ∑ r : Rooted n, ∑' d : Fin 3 → ℕ,
      (a ⟨n,r,d⟩ : F) * traceProduct (index ⟨n,r,d⟩) x) l := by
  let f (i : Index) := (a i : F) * traceProduct (index i) x
  have h : Summable f := summable_words hx a
  have he (n : ℕ) : ∑' b : Rooted n × (Fin 3 → ℕ), f ⟨n,b⟩ =
      ∑ r : Rooted n, ∑' d : Fin 3 → ℕ, f ⟨n,r,d⟩ := by
    rw [(h.sigma_factor n).tsum_prod, tsum_fintype]
  have hh := h.sigma
  simp_rw [he] at hh
  change HasSum f l ↔ HasSum (fun n => ∑ r : Rooted n, ∑' d : Fin 3 → ℕ, f ⟨n,r,d⟩) l
  rw [h.hasSum_iff, hh.hasSum_iff, h.tsum_sigma]
  simp_rw [he]

end Turns.ReversalFirst

