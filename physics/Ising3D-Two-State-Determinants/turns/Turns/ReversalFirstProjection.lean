import Turns.ReversalFirstPrecision
import Turns.ReversalFirstCoordScaled

/-!
# Vanishing of every uniform principal part

The derivative kills the order-dependent denominator before specialization.
Decay is needed at every Taylor order, while smallness in the Laurent
variable is uniform over the full countable rooted expansion.
-/

noncomputable section
namespace Turns.ReversalFirst

open Filter Topology Leading.TraceWord

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F]
variable {A B C : Walk.Mat F} {Q s : F} {x : Parameters F}

theorem ScaledMatch.decay (hm : ScaledMatch A B C Q s) (hs : ‖s‖ < 1) (c : F) :
    Tendsto (fun n : ℕ =>
      if n = 0 then c else Walk.moment (Walk.rule A C (fun _ _ => B)) (2*n) / 3)
      atTop (𝓝 0) := by
  have hd := (Precision.D_decay hs (1 : F)).const_mul (-Q)
  rw [mul_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ite_eq_right hn.ne', Precision.D]
  linear_combination -2 * hm (2*n) (by omega)

theorem projected (hx : x.Small) (h : RootedExpansion x A B C)
    (hm : ScaledMatch A B C Q s) (hs : ‖s‖ < 1) (k : ℕ) :
    HasSum (residue x k) 0 := by
  obtain ⟨c,hc⟩ := h
  have ht (n : ℕ) :
      HasSum (fun i : Index => PowerSeries.coeff n (Decay.expand (lifted x i)))
        (if n = 0 then c else Walk.moment (Walk.rule A C (fun _ _ => B)) (2*n) / 3) := by
    simpa only [lifted, Precision.coeff_expand_liftWord] using hc n
  unfold residue
  simpa only [lifted, Precision.coeff_liftWord] using
    Precision.project_zero (uniform_precision hx) ht (hm.decay hs c)
      (by omega : -((k+1:ℕ):ℤ) < 0)

end Turns.ReversalFirst
