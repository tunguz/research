import Turns.ReversalPolesOldCommon
import Turns.ReversalProjectionProjectHighKernel

/-!
# Regrouping a finite moment window by active order

A nonzero wave moment determines its degree on every passive axis.
Consequently the observation index depends only on the active order,
and the coefficient in each such fiber is the three-axis kernel.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset Infinity.Jet

variable {K : Type*} [NormedField K] [CharZero K]

omit [CharZero K] in
private theorem lane_regroup (s : Finset Extra) (a : Extra → ℕ) (w : Extra → K)
    (f : ℕ → K) (t : K) (j : ℕ) :
    (∑ i ∈ s, if 2 * a i ≤ j then t * w i * f (a i) else 0) =
    ∑ r ∈ range (j+1), if 2 * r ≤ j then
      t * (∑ i ∈ s, if a i = r then w i else 0) * f r else 0 := by
  have h (r : ℕ) :
      (if 2 * r ≤ j then t * (∑ i ∈ s, if a i = r then w i else 0) * f r else 0) =
      ∑ i ∈ s, if 2 * r ≤ j then t * (if a i = r then w i else 0) * f r else 0 := by
    by_cases hr : 2 * r ≤ j <;> simp [hr,mul_sum,sum_mul]
  rw [sum_congr (s₁ := range (j+1)) (s₂ := range (j+1)) rfl (fun r _ => h r)]
  rw [sum_comm (s := range (j+1))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 2 * a i ≤ j
  · rw [ite_eq_left hi,sum_eq_single_of_mem (a i) (mem_range.mpr (by omega))]
    · simp [hi]
    · intro b _ hb
      simp [Ne.symm hb]
  · rw [ite_eq_right hi]
    symm
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : a i = b
    · subst b
      simp [hi]
    · simp [hb]

theorem lane_weight (m n : ℕ) (b d : Exp) (u : Index) (hv : Valid m u)
    (F : Graded (Phase K)) (hd : b 5 + (∑ j, u (wi j)/2) ≤ d 5) :
    (∑ a ∈ window d, lane K m u a b n F) =
      ∑ r ∈ range (b 5+1), if 2*r ≤ b 5 then
        ((Mark.Projection.factor m : K) * PowerSeries.coeff r (Mark.Projection.kernel K m (pitch u))) *
        (∏ j : Fin 3, (central (u (wi j)):K)) *
        peek F (b 5 - 2*r) (pick n b 0 0 + 2*(r:ℤ) -
          ((∑ j, u (wi j) : ℕ):ℤ)) 0 b else 0 := by
  let c := (Mark.Projection.factor m : K)
  let v := fun a : Extra => ((∏ i, phaseWeight m u a i : ℤ):K)
  let f := fun r : ℕ => peek F (b 5 - 2*r)
    (pick n b 0 0 + 2*(r:ℤ) - ((∑ j, u (wi j) : ℕ):ℤ)) 0 b
  have ha (a : Extra) : lane K m u a b n F =
      if 2 * activeCount m a ≤ b 5 then c * v a * f (activeCount m a) else 0 := by
    by_cases hw : (∏ i, phaseWeight m u a i : ℤ) = 0
    · simp only [lane,v,hw,Int.cast_zero,mul_zero,zero_mul]
    have he : 2*(waveCount m a:ℤ) = ((∑ j, u (wi j) : ℕ):ℤ) := by
      exact_mod_cast wave_eq hv hw
    rw [lane,he]
  rw [sum_congr rfl (fun a _ => ha a),lane_regroup]
  refine sum_congr rfl fun r hr => ?_
  have he : r + (∑ j, u (wi j)/2) ≤ d 5 := by
    rw [mem_range] at hr
    omega
  have hk := kernel_central (K:=K) m u hv r d he
  dsimp only [c,v,f]
  rw [hk,←mul_assoc]

end Turns.Reversal.Straight.Flux
