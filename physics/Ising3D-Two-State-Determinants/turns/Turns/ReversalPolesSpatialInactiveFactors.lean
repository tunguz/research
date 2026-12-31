import Turns.ReversalPolesSpatialInactiveSelect
import Turns.ReversalPolesSpatialInactiveHahn
import Turns.ReversalPolesSpatialInactiveBase
import Turns.ReversalPolesSpatialInactiveProduct

/-! # Evaluation of the inactive factors at arbitrary integral powers -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries RepeatDegree
open ProjectionMoments (Phases Exponents symPhase omegaSeries)

private theorem unit_powers {A : Type*} [CommRing A]
    (f : ℤ → A) (u : Aˣ) (h0 : f 0 = 1) (h1 : f 1 = u.val)
    (h : ∀ j k, f (j+k) = f j * f k) (d : ℤ) :
    f d = (u^d).val := by
  have hn (n : ℕ) : f (n:ℤ) = (u^(n:ℤ)).val := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ,h,ih,h1,zpow_add,zpow_one,Units.val_mul]
  rcases d.eq_nat_or_neg with ⟨n,hd|hd⟩
  · rw [hd,hn]
  · rw [hd]
    apply (u ^ (n:ℤ)).isUnit.mul_right_cancel
    rw [← hn, ← h, neg_add_cancel, h0, hn, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero]
    rfl

variable (K : Type*) [CommRing K]

theorem inactive_power (m : ℕ) (i : Fin 3) (d : ℤ) (hi : i.val < m → d = 0) :
    hahn K (embed K i (symPhase K d)) = (markAxis K m i ^ d).val := by
  by_cases h : i.val < m
  · rw [hi h, Spatial.phase_zero, map_one, map_one, zpow_zero]
    rfl
  refine unit_powers (fun j => hahn K (embed K i (symPhase K j))) (markAxis K m i)
    ?_ ?_ ?_ d
  · rw [Spatial.phase_zero,map_one,map_one]
  · rw [Spatial.phase_unit,embed_Y,hahn_phase,markAxis_val,ite_eq_right h]
  · intro a b
    rw [ProjectionMoments.symPhase_add,map_mul,map_mul]

def axisProduct (u : Mark.Deg) : (Phases K)⟦X⟧ :=
  (1-X^2)^u.2.1 * ∏ i, embed K i (symPhase K (u.2.2 i))

theorem axes_eq (m : ℕ) (u : Mark.Deg)
    (hu : ∀ i : Fin 3, i.val < m → u.2.2 i = 0) :
    axes K m u = hahn K (axisProduct K u) := by
  rw [axisProduct,map_mul,map_pow,hahn_tau,map_prod,axes]
  refine congrArg (fun z => (1-(x K).val)^u.2.1 * z) ?_
  exact Finset.prod_congr rfl (fun i _ => (inactive_power K m i _ (hu i)).symm)

theorem select_product (u : Mark.Deg) (e : Exponents) :
    select e (axisProduct K u) = (1-X^2)^u.2.1 *
      (project e.1 (symPhase K (u.2.2 0)) * project e.2.1 (symPhase K (u.2.2 1)) *
        project e.2.2 (symPhase K (u.2.2 2))) := by
  rw [axisProduct,select_tau,Fin.prod_univ_three]
  refine congrArg (fun z : K⟦X⟧ => (1-X^2)^u.2.1 * z) ?_
  ext1 n
  rw [select_coeff, product_coeff]

theorem select_ray (u : Mark.Deg) :
    select 0 (axisProduct K u) = PowerSeries.expand 2 (by decide) (Mark.Projection.ray K u) := by
  simp only [select_product,Mark.Projection.ray, Fin.prod_univ_three,Prod.fst_zero,
    Prod.snd_zero,project_zero,map_mul,map_pow,map_sub,map_one,expand_X]

end Turns.Reversal.Straight.Flux
