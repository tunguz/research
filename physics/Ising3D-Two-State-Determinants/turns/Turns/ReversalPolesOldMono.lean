import Turns.ReversalPolesOldCommon
import Turns.ReversalPolesBridgeOld

/-! # Separating the polynomial and Fourier factors of the transformed jet -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet PowerSeries

private theorem split_chart {A : Type*} [CommMonoid A] (f : Fin 16 → A) :
    ∏ i, f i = (f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6) *
      ((∏ j, f (wi j)) * (∏ j, f (vi j)) * (∏ j, f (zi j))) := by
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,mul_assoc]
  rfl

variable (K : Type*) [NormedField K]

private def oldChart : Fin 16 → Graded (Phase K) :=
  Transform.chart (x K) (param K 0) (param K 1) (param K 2) (param K 3) (param K 4)
    (scal K (1/2)) (W K) (U K) (Ui K)

private theorem single_shift {a b : ℤ} {r : Phase K} (h : a = b) :
    HahnSeries.single a r = HahnSeries.single b r := by rw [h]

set_option maxHeartbeats 600000 in
private theorem oldChart_wave (u : Index) :
    (∏ j, oldChart K (wi j) ^ u (wi j)) * (∏ j, oldChart K (vi j) ^ u (vi j)) *
      (∏ j, oldChart K (zi j) ^ u (zi j)) =
      C (HahnSeries.single (waveIndex u) (wave K u)) := by
  have hw (j : Fin 3) : oldChart K (wi j) = C (W K j) := by fin_cases j <;> rfl
  have hv (j : Fin 3) : oldChart K (vi j) = C (U K j) := by fin_cases j <;> rfl
  have hz (j : Fin 3) : oldChart K (zi j) = C (Ui K j) := by fin_cases j <;> rfl
  simp only [hw,hv,hz,← map_pow C,← map_prod C,← map_mul C]
  apply congrArg C
  simp only [wave,Finset.prod_mul_distrib]
  simp only [waveIndex,pitch,Fin.prod_univ_three,Fin.sum_univ_three,W,U,Ui,
    HahnSeries.single_pow,HahnSeries.single_mul_single,nsmul_eq_mul,mul_one,mul_neg_one,
    Nat.cast_add]
  apply single_shift
  omega

private theorem block_order {A : Type*} [CommRing A] (a b c d e h r t : A) (u : Index) :
    ((a-8*(t*b))*h)^u 0 * b^u 1 * (c-2*d+4*(t*b))^u 2 * d^u 3 * e^u 4 *
      1^u 5 * r^u 6 =
      (d^u 3 * (e^u 4 * (b^u 1 * (h*(a-8*t*b))^u 0 * (c-2*d+4*t*b)^u 2))) * r^u 6 := by
  rw [one_pow,mul_one,mul_comm _ h,mul_assoc 8,mul_assoc 4]
  ac_rfl

private theorem oldChart_block (u : Index) :
    oldChart K 0 ^ u 0 * oldChart K 1 ^ u 1 * oldChart K 2 ^ u 2 *
    oldChart K 3 ^ u 3 * oldChart K 4 ^ u 4 * oldChart K 5 ^ u 5 * oldChart K 6 ^ u 6 =
      polymap K (block K (floorExp u)) * C (((x K)⁻¹).val ^ u 6) := by
  simp only [block,map_mul,map_pow,map_sub,map_add,polymap_C,
    show polymap K (MvPolynomial.X 0) = C (param K 0) from polymap_X K 0,
    show polymap K (MvPolynomial.X 1) = C (param K 1) from polymap_X K 1,
    show polymap K (MvPolynomial.X 2) = C (param K 2) from polymap_X K 2,
    show polymap K (MvPolynomial.X 3) = C (param K 3) from polymap_X K 3,
    show polymap K (MvPolynomial.X 4) = C (param K 4) from polymap_X K 4,
    polymap_last,map_ofNat]
  rw [← one_div (2:K)]
  exact block_order (C (param K 0)) (C (param K 1)) (C (param K 2)) (C (param K 3))
    (C (param K 4)) (C (scal K (1/2))) (C ((x K)⁻¹).val) X u

variable [CharZero K]

theorem old_mono (m N : ℕ) :
    old K m N = ∑ u ∈ (Infinity.Jet.logarithm K m N).coeff.support,
      jetMono K (Infinity.Jet.logarithm K m N) u := by
  let f := Infinity.Jet.logarithm K m N
  change ∑ u ∈ f.coeff.support, Transform.lift (scal K) (x K) (wd u) (f.coeff u) *
    u.prod (fun j n => oldChart K j ^ n) = _
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.prod_pow,split_chart,oldChart_wave,oldChart_block,jetMono,core]
  ac_rfl

end Turns.Reversal.Straight.Flux
