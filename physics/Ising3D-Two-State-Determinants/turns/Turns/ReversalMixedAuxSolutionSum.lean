import Turns.ReversalMixedSamples
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Specialization from a formal ray on the auxiliary axis

Only finitely many exponent pairs can contribute to a fixed coefficient of the
formal parameter. Once the diagonal identities hold, summing over all pairs gives
zero in the coefficient topology. Evaluation on the open unit ball is a
continuous homomorphism for this topology on integral series.
-/

noncomputable section
namespace Turns.ReversalMixed.Implicit
open Reversal.Poles PowerSeries Finset.HasAntidiagonal
open scoped PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R]

def Diag (e b : R) (F : ℕ × ℕ → R⟦X⟧) : Prop :=
  ∀ n, (∑ v ∈ Finset.range (n+1), ∑ ij ∈ antidiagonal v,
    e^ij.1 * b^ij.2 * coeff (n-v) (F ij)) = 0

theorem Diag.hasSum [TopologicalSpace R] {e b : R} {F : ℕ × ℕ → R⟦X⟧}
    (h : Diag e b F) :
    HasSum (fun i : ℕ × ℕ => C (e^i.1*b^i.2) * F i * X^(i.1+i.2)) 0 := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let s := (Finset.range (n+1)).biUnion antidiagonal
  have hd : (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint antidiagonal := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨ij,hij⟩
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hij
    exact (mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj)
  let f (i : ℕ × ℕ) := coeff n (C (e^i.1*b^i.2) * F i * X^(i.1+i.2))
  have ht : (∑ i ∈ s, f i) = 0 := by
    rw [Finset.sum_biUnion hd, ← h n]
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i hi => ?_
    have hvn : v ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
    dsimp only [f]
    rw [coeff_mul_X_pow', mem_antidiagonal.mp hi, ite_eq_left hvn,
      coeff_C_mul]
  rw [map_zero, ← ht]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have hn : ¬i.1 + i.2 ≤ n :=
    fun hle => hi (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), mem_antidiagonal.mpr rfl⟩)
  simp only [coeff_mul_X_pow', ite_eq_right hn]

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem scaleAxis (E l : integers K) (hE : residue E = 0) (hl : residue l = 0) :
    ∃ χ e b : integers K, residue χ = 0 ∧ E = χ*e ∧ l = χ*b ∧
      (E ≠ 0 → e ≠ 0) ∧ (χ = 0 → e = 1) := by
  obtain ⟨c,h|h⟩ := ValuationRing.cond E l
  · exact ⟨E,1,c,hE,(mul_one E).symm,h.symm,fun _ => one_ne_zero,fun _ => rfl⟩
  by_cases hl0 : l = 0
  · exact ⟨E,1,0,hE,(mul_one E).symm,hl0.trans (mul_zero E).symm,fun _ => one_ne_zero,
      fun _ => rfl⟩
  exact ⟨l,c,1,hl,h.symm,(mul_one l).symm,fun hE0 hc =>
    hE0 (h.symm.trans (by rw [hc,mul_zero])),fun hl => (hl0 hl).elim⟩

theorem integral_linear : IsLinearTopology (integers K) (integers K) := by
  constructor
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro r hr
    let I : Ideal (integers K) := {
      carrier := Metric.ball 0 r
      zero_mem' := Metric.mem_ball_self hr
      add_mem' := by
        intro x y hx hy
        rw [Metric.mem_ball,dist_zero_right] at hx hy ⊢
        exact (IsUltrametricDist.norm_add_le_max (x:K) (y:K)).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro x y hy
        rw [Metric.mem_ball,dist_zero_right] at hy ⊢
        change ‖(x:K)*(y:K)‖ < r
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) x.prop).trans_lt hy }
    exact ⟨I,Metric.ball_mem_nhds _ hr,Set.Subset.rfl⟩
  · intro I hI
    exact Metric.nhds_basis_ball.mem_iff.mp hI

variable [CompleteSpace K]

theorem integral_complete : CompleteSpace (integers K) := by
  have h : IsClosed (integers K : Set K) := isClosed_le continuous_norm continuous_const
  exact @IsClosed.completeSpace_coe K _ _ _ h

theorem specializeAxis (χ e b : integers K) (hχ : residue χ = 0)
    (Y : (integers K)⟦X⟧) (hY : constantCoeff Y = 0) :
    ∃ y : integers K, residue y = 0 ∧
    ∀ (x z : integers K) (f : Triple ℕ → integers K → integers K → integers K → integers K)
      (p : ℕ × ℕ → Polynomial (integers K)),
      (∀ i y, (p i).eval y = f (i.1,0,i.2) x y z) →
      Diag e b (fun i => (p i).eval₂ C Y) → Sums (χ*e) 0 (χ*b) f x y z := by
  let := integral_linear (K := K)
  let := integral_complete (K := K)
  have ha : HasEval χ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖χ‖ < 1 from (valnorm_lt χ).mp hχ)
  let φ := eval₂Hom (φ := RingHom.id (integers K)) continuous_id ha
  have hφ : ⇑φ = eval₂ (RingHom.id (integers K)) χ := coe_eval₂Hom continuous_id ha
  have hcont : Continuous φ := by
    rw [hφ]
    exact continuous_eval₂ (φ := RingHom.id (integers K)) continuous_id ha
  have hC (a : integers K) : φ (C a) = a := by rw [hφ,eval₂_C]; rfl
  have hX : φ X = χ := by rw [hφ,eval₂_X]
  have hcomp : φ.comp C = RingHom.id (integers K) := RingHom.ext hC
  refine ⟨φ Y,?_,?_⟩
  · obtain ⟨G,hG⟩ := X_dvd_iff.mpr hY
    rw [hG,map_mul,hX,map_mul,hχ,zero_mul]
  intro x z f p hp h
  have hh := (h.hasSum.map φ hcont).map (integers K).subtype continuous_subtypeVal
  rw [map_zero,map_zero] at hh
  let j : ℕ × ℕ → Triple ℕ := fun i => (i.1,0,i.2)
  have hj : Function.Injective j := fun _ _ he =>
    congrArg (fun t : Triple ℕ => (t.1,t.2.2)) he
  unfold Sums
  apply (hj.hasSum_iff ?_).mp
  · refine hh.congr_fun fun i => ?_
    simp only [Function.comp_apply,j,weight,pow_zero,one_mul,map_mul,hC,hX,map_pow,
      Polynomial.hom_eval₂,hcomp,Polynomial.eval₂_id,hp,pow_add,mul_pow]
    ring
  · rintro ⟨i,r,l⟩ hi
    have hr : r ≠ 0 := fun hr => hi ⟨(i,l),by simp [j,hr]⟩
    simp [weight,hr]

end Turns.ReversalMixed.Implicit
