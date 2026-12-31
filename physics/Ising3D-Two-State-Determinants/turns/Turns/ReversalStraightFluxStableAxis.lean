import Turns.ReversalStraightFluxStableBasic
import Turns.ReversalStraightGrowthDetFace

/-! # Precision of the two geometric inverses -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial Tensor
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {m N L : ℕ}

set_option maxHeartbeats 1000000
namespace High

theorem param (j : Fin 16) (hj : j.val < 6) : High m 4 (X j : Ring K) := by
  apply var
  fin_cases j <;> first | contradiction | norm_num [cost, Fin.sum_univ_three, vi, zi, wi,
    Finsupp.single_apply]

theorem invY : High m 0 (X 6 : Ring K) := by
  apply var
  norm_num [cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply]

theorem passive (j : Fin 3) (h : ¬ j.val < m) :
    High m 1 (X (wi j) : Ring K) := by
  apply var
  have hm : m ≤ 2 := by omega
  interval_cases m <;> fin_cases j <;> first | contradiction | norm_num [cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply]
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩

theorem active (j : Fin 3) (h : j.val < m) :
    High m 1 (X (vi j) : Ring K) := by
  apply var
  fin_cases j <;> norm_num [cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply] at h ⊢ <;> split_ifs <;> omega

theorem inverse (j : Fin 3) :
    High m (-1) (X (zi j) : Ring K) := by
  apply var
  fin_cases j <;> norm_num [cost, Fin.sum_univ_three, vi, zi, wi, Finsupp.single_apply] <;> split_ifs <;> omega

end High

structure Seed (m : ℕ) (s : State (Ring K)) : Prop where
  ρ : High m 4 s.ρ
  a : High m 4 s.a
  p : High m 4 s.p
  E : High m 4 s.E
  q : High m 4 s.q
  B : High m 4 s.B
  ℓ : High m 4 s.ℓ
  T : High m 0 s.T
  r : High m 4 s.r
  d : High m 4 s.d
  e : High m 4 s.e
  c : High m 4 s.c

theorem seed (m : ℕ) : Seed m (data K) := by
  have h (j : Fin 16) (hj : j.val < 6) := High.param (K:=K) (m:=m) j hj
  have y := High.c (m:=m) (Y K)
  have h₂ : High m 0 (2 : Ring K) := (FluxStable.two (m:=m) (N:=0)).left
  exact ⟨h 5 (by decide),(h 5 (by decide)).mul High.invY,h 0 (by decide),h 1 (by decide),
    h 4 (by decide),h 3 (by decide),(h 2 (by decide)).sub (h₂.mul (h 4 (by decide))),
    High.invY,y.mul (h 5 (by decide)),h₂.mul (y.mul (h 0 (by decide))),
    y.mul (h 1 (by decide)),y.mul (h 2 (by decide))⟩

structure Link (m N : ℕ) (i j : Site (Ring K)) : Prop where
  active : i.active = j.active
  w : FluxStable m N 0 i.w j.w
  W : FluxStable m N 1 i.W j.W
  z : FluxStable m N (-1) i.z j.z
  u : FluxStable m N 0 i.u j.u

theorem linked (m : ℕ) (hL : N ≤ L) (j : Fin 3) :
    Link m N (axis K m N j) (axis K m L j) := by
  rw [axis,axis]
  split
  next h =>
    have hr : High m 0 (ratio K) := (High.c _).neg
    have hv := High.active (K:=K) j h
    exact ⟨rfl, FluxStable.same ((High.one.add ((seed m).a.mono (by decide))).sub
      (hv.mono (by decide))), FluxStable.zero, FluxStable.same (High.inverse _),
      (FluxStable.same hr).mul (FluxStable.geom (hr.mul hv) hL)⟩
  next h =>
    have hw := High.passive (K:=K) j h
    have hu : High m 1 (X (wi j) * X 6 : Ring K) := hw.mul High.invY
    exact ⟨rfl, FluxStable.same (hu.mono (by decide)), FluxStable.same hw,
      (FluxStable.geom (hu.sub ((seed m).a.mono (by decide))) hL).mono (by decide), FluxStable.zero⟩

end Turns.Reversal.Straight.Infinity.Jet
