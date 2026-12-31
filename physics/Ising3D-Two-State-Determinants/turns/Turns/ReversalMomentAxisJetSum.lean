import Turns.ReversalMomentExactTraceSupport
import Turns.ReversalMomentAxisJetPoly
import Turns.ReversalMomentAxisBalancedRead
import Turns.ReversalMomentAxisDualReadUpper

/-! # Exact upper single-axis projection of the actual normalized determinant -/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries Finset Reversal.Poles

namespace Cone
variable {K : Type*} [Field K] [CharZero K]

theorem read_one_log (p e g b : K) (m k : ℕ) (hk : 2 ≤ k) (t : K⟦X⟧)
    (ht : constantCoeff t = 1) (ht' : 2*coeff 1 t = -1) :
    representative oneActive k (k+2) (coeff m (logOf (symbol 0 0 0 p e g b))) =
      -singleRead K k (coeff (k+2) (coeff m (logOf ((actualJet t).reduced p e g b)))) := by
  erw [← Jet.mark_log_symbol, (actualJet t).mark_coeff _ m]
  let F := coeff m (logOf (symbol 0 0 0 p e g b))
  have h : ∑ i ∈ F.coeff.support, AddMonoidAlgebra.single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single _
  change representative oneActive k (k+2) F = -singleRead K k (coeff (k+2) ((actualJet t).eval F))
  rw [← h, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  erw [(actualJet t).eval_single, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  exact singleRead_eq _ k hk t ht ht' i (log_support _ _ _ _ _ _ _ m i hi)
    (balanced_log _ _ _ _ m i hi)

theorem read_one_sum (p e g b : K) (k : ℕ) (hk : 2 ≤ k) (t : K⟦X⟧)
    (ht : constantCoeff t = 1) (ht' : 2*coeff 1 t = -1) :
    ∑ᶠ m, representative oneActive k (k+2) (coeff m (logOf (symbol 0 0 0 p e g b))) =
      -singleRead K k (coeff (k+2)
        (dualLog (rootA p e t) (thirdB p e b) (thirdC p e g b t))) := by
  let f := actualJet t
  let F := logOf (f.reduced p e g b)
  obtain ⟨⟨N,hN⟩,hs⟩ := marker_sum (f.delta p e g b)
    (f.delta_zero _ _ _ _) (f.delta_dvd _ _ _ _) (k+2)
  rw [f.delta_coe] at hs
  simp only [f.delta_coe] at hN
  have hz : ∀ m ≥ N, coeff (k+2) (coeff m F) = 0 := hN
  have hu : ∑ m ∈ range N, coeff (k+2) (coeff m F) =
      coeff (k+2) (logOf (1 - (f.delta p e g b).eval 1)) := by
    rw [← hs, finsum_eq_sum_of_support_subset _ (s:=range N)]
    intro m hm
    exact mem_range.mpr (lt_of_not_ge (fun ge => hm (hz m ge)))
  simp only [fun m => read_one_log p e g b m k hk t ht ht']
  rw [finsum_eq_sum_of_support_subset _ (s:=range N)]
  · rw [Finset.sum_neg_distrib, ← map_sum, hu, show f = actualJet t from rfl, jet_eval]
  · intro m hm
    refine mem_range.mpr (lt_of_not_ge (fun ge => hm ?_))
    dsimp only
    rw [hz m ge, map_zero, neg_zero]

end Cone

open Cone (representative oneActive)

theorem upper_realized {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (h₃ : ‖(3:K)‖ < 1) (P E B G : integers K) :
    ∃ v : (integers K)⟦X⟧, ∃ U : ℕ → ℕ → integers K,
      ∃ H : ℕ → (Inactive (ClosedResidue K) →+ ClosedResidue K),
      constantCoeff v = 1 ∧
      (∀ u n, u ≤ 2 → residue (U u n) =
        H u ((rootA (residue P) (residue E) (PowerSeries.map residue v))^n)) ∧
      ∀ k : ℕ, 2 ≤ k → ¬ 3 ∣ k →
        ∑ m ∈ range (k+3), representative oneActive k (k+2)
          (coeff m (logOf (Cone.symbol 0 0 0 (P:K) E G B))) =
          upperCT (P:K) (E:K) (PowerSeries.map (integers K).subtype v)
            (fun u n => (U u n : K)) k := by
  obtain ⟨v,U,H,hv,hv',hc,hk⟩ := Cone.dual_upper h₃ P E B G
  refine ⟨v,U,H,hv,hc,?_⟩
  intro k h hn
  let t := PowerSeries.map (integers K).subtype v
  have ht : constantCoeff t = 1 := by
    rw [show t = _ from rfl, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hv, map_one]
  have ht' : 2*coeff 1 t = -1 := by
    have := congrArg (integers K).subtype hv'
    rw [map_mul, map_neg, map_ofNat, map_one] at this
    rw [show t = _ from rfl, coeff_map, this]
  rw [← hk k h hn, ← Cone.read_one_sum (P:K) E G B k h t ht ht',
    finsum_eq_sum_of_support_subset _ (s:=range (k+3))]
  intro m hm
  rw [Finset.mem_coe,mem_range]
  by_contra hu
  apply hm
  let F := coeff m (logOf (Cone.symbol 0 0 0 (P:K) E G B))
  have hs : ∑ i ∈ F.coeff.support, AddMonoidAlgebra.single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single F
  change representative oneActive k (k+2) F = 0
  rw [← hs,map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hd := Cone.even_support _ _ _ _ _ _ hi
  rw [Cone.representative_single,ite_eq_right (by omega)]

end Turns.ReversalMoment
