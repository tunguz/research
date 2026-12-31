import Turns.ReversalPolesTransfer
import Turns.ReversalProjectionFluxDen
import Turns.ReversalPolesRead
import Turns.ReversalPolesBridgeOld
import Turns.ReversalPolesBridgeMark

/-!
# Reading a weighted Laurent congruence at one order

The discarded axis factors must each vanish after projection.  The
weighted comparison permits arbitrarily negative inner powers at higher
radial orders.  The signed observation only reads terms of weight at
most `reach b n`.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Finset Filter
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]

def DenVanish (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ m N : ℕ, ∀ j : Fin 3, ∀ b n, reach b n < (N : ℤ) →
    ct m b n (logN N (oldDen K m N j)) = 0

def Ratio (K : Type*) [NormedField K] [CharZero K] : Prop :=
  ∀ m N t : ℕ, 0 < N → N ≤ t →
    Close (N:ℤ) (old K m N) (3*marked K m N t +
      (logN N (oldDen K m N 0) + logN N (oldDen K m N 1) + logN N (oldDen K m N 2)))

theorem compare_axis (hd : DenVanish K) (hr : Ratio K)
    (m N t : ℕ) (b : Exp) (n : ℕ) (hN : 0 < N) (ht : N ≤ t) (hz : reach b n < (N : ℤ)) :
    ct m b n (old K m N) = 3 * ct m b n (marked K m N t) := by
  rw [ct_close (m:=m) (hr m N t hN ht) hz, map_add,map_add,map_add,
    hd m N 0 b n hz,hd m N 1 b n hz,hd m N 2 b n hz,add_zero,add_zero,add_zero]
  rw [show (3:Graded (Phase K)) * marked K m N t = 3 • marked K m N t by
    rw [nsmul_eq_mul]; norm_num, map_nsmul, nsmul_eq_mul]
  norm_num

theorem compare_windows (hd : DenVanish K) (hr : Ratio K)
    (ho : ∀ n N b, ∑ m ∈ range 4, ct m b n (old K m N) = Jet.readWindow K n N b)
    (hm : ∀ n N t b, b 5 < N → ∑ m ∈ range 4, ct m b n (marked K m N t) =
      moment (Mark.Projection.row K N t) b n)
    (b : Exp) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      Jet.readWindow K n N b = 3 * moment (Mark.Projection.row K N t) b n := by
  filter_upwards [eventually_gt_atTop (reach b n).toNat,eventually_gt_atTop (b 5)]
    with N hN hN'
  filter_upwards [eventually_ge_atTop N] with t ht
  rw [← ho,← hm n N t b hN',mul_sum]
  exact sum_congr rfl fun m _ => compare_axis hd hr m N t b n (by omega) ht (by omega)

end Turns.Reversal.Straight.Flux

