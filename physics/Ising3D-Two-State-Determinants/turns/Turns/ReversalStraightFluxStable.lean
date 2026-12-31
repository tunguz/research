import Turns.ReversalStraightFluxStableEntry
import Turns.ReversalStraightFluxStablePair
import Turns.ReversalStraightFluxStableLog

/-!
# Finite logarithm windows stabilize at every signed weight

Each determinant entry is compared at two independent geometric
truncations. The unit terms in the three diagonal entries are removed
before comparing precision, so each power of the logarithm argument
raises the cost by at least one.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor

variable {K : Type*} [CommRing K] {m N L : ℕ}
    {i j k i' j' k' : Site (Ring K)} {s : State (Ring K)}
    {x y u v : Ring K}

private def Around (m N : ℕ) (x y : Ring K) := FluxStable m N 1 (x-1) (y-1)

private theorem Around.base (h : Around m N x y) : FluxStable m N 0 x y := by
  have ht := (FluxStable.mono h (by decide : (0:ℤ) ≤ 1)).add FluxStable.one
  rwa [sub_add_cancel,sub_add_cancel] at ht

private theorem Around.mul (h : Around m N x y) (g : Around m N u v) :
    Around m N (x*u) (y*v) := by
  have z (a b : Ring K) : a*b-1=(a-1)*b+(b-1) := by ring
  rw [Around,z,z y v]
  exact (FluxStable.mul h g.base).add g

private theorem Around.sub (h : Around m N x y) (g : FluxStable m N 1 u v) :
    Around m N (x-u) (y-v) := by
  rw [Around, sub_right_comm,sub_right_comm y]
  exact FluxStable.sub h g

private theorem Around.add (h : Around m N x y) (g : FluxStable m N 1 u v) :
    Around m N (x+u) (y+v) := by
  rw [Around, add_sub_right_comm,add_sub_right_comm y]
  exact FluxStable.add h g

set_option maxHeartbeats 600000 in
theorem Seed.stable (h : Seed m s)
    (hi : Link m N i i') (hj : Link m N j j') (hk : Link m N k k') :
    FluxStable m N 1 (Adjust.det s i j k - 1) (Adjust.det s i' j' k' - 1) := by
  have a : Around m N (Adjust.diag s i) (Adjust.diag s i') := h.diag hi
  have b : Around m N (Adjust.diag s j) (Adjust.diag s j') := h.diag hj
  have c : Around m N (Adjust.diag s k) (Adjust.diag s k') := h.diag hk
  have u := h.U hi
  have v := h.U hj
  have w := h.U hk
  have h₀ := ((a.mul b).mul c).sub (((a.base.mul v).mul w).mono (by decide))
  have h₁ := (h₀.sub (((b.base.mul w).mul u).mono (by decide))).sub
    (((c.base.mul u).mul v).mono (by decide))
  have h₂ := h₁.sub ((((FluxStable.two.mul u).mul v).mul w).mono (by decide))
  have h₃ := h₂.add ((h.pair hi hj).mul (c.base.add (w.mono (by decide))))
  exact (h₃.add ((h.pair hj hk).mul (a.base.add (u.mono (by decide))))).add
    ((h.pair hk hi).mul (b.base.add (v.mono (by decide))))

theorem adjusted_precision (m : ℕ) (hl : N ≤ L) :
    FluxStable m N 1 (1 - adjusted K m N) (1 - adjusted K m L) := by
  have h := ((seed (K:=K) m).stable (linked m hl 0) (linked m hl 1) (linked m hl 2)).neg
  rw [neg_sub,neg_sub] at h
  exact h

theorem adjusted_high (m N : ℕ) : High m 1 (1 - adjusted K m N) :=
  (adjusted_precision m (le_refl N)).left

theorem adjusted_stable (m N L : ℕ) (hL : N ≤ L) :
    High m (N:ℤ) (adjusted K m N - adjusted K m L) := by
  have h := (adjusted_precision (K:=K) m hL).err.neg
  rw [neg_sub,sub_sub_sub_cancel_left] at h
  exact h.mono (by omega)

theorem logarithm_stable [Algebra ℚ K] (m N L : ℕ) (hN : 1 ≤ N) (hL : N ≤ L) :
    High m (N:ℤ) (logarithm K m N - logarithm K m L) :=
  logarithm_stable_of m N L hN hL (adjusted_precision m hL)

end Turns.Reversal.Straight.Infinity.Jet
