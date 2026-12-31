import Turns.ReversalStraightFluxStableAxis

/-! # Signed precision in each pairing of two axes -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor

variable {K : Type*} [CommRing K] {m N : ℕ}
    {i j i' j' : Site (Ring K)} {s : State (Ring K)}

set_option maxHeartbeats 500000

theorem Seed.cross (h : Seed m s) (hi : Link m N i i') (hj : Link m N j j') :
    FluxStable m N 1 (Tensor.cross s i j) (Tensor.cross s i' j') := by
  have ha := ((FluxStable.one (N:=N)).sub ((FluxStable.same h.a).mono (by decide))).pow 2
  have hc : FluxStable m N (-2) ((1-s.a)^2*i.z*j.z) ((1-s.a)^2*i'.z*j'.z) :=
    (ha.mul hi.z).mul hj.z
  have hw : FluxStable m N 0 ((i.w-j.w)^2) ((i'.w-j'.w)^2) := (hi.w.sub hj.w).pow 2
  have hW : FluxStable m N 0 ((i.W-j.W)^2) ((i'.W-j'.W)^2) :=
    ((hi.W.sub hj.W).pow 2).mono (by decide)
  rw [Tensor.cross,Tensor.cross,hi.active,hj.active]
  refine (hc.mul (b:=4) ?_).mono (by decide)
  split_ifs
  · exact ((((FluxStable.same h.E).mul hw).mul hi.u).mul hj.u).neg
  · exact ((FluxStable.same h.e).mul hw).mul hi.u
  · exact ((FluxStable.same h.e).mul hw).mul hj.u
  · exact ((FluxStable.same h.E).mul hW).neg

theorem Seed.mixed (h : Seed m s) (hi : Link m N i i') (hj : Link m N j j') :
    FluxStable m N 1 (Adjust.mixed s i j) (Adjust.mixed s i' j') := by
  have ha := ((FluxStable.one (N:=N)).sub ((FluxStable.same h.a).mono (by decide))).pow 2
  have hb := ((FluxStable.same h.a).mono (by decide : (0:ℤ) ≤ 4)).sub hj.w
  have ht := FluxStable.one.add (((FluxStable.same h.T).add (FluxStable.two.mul hb)).mul hi.u)
  have h₁ := ((hi.z.sub (FluxStable.one.mono (by decide))).mul ht)
  have h₂ := (((hb.pow 2).mul hi.u).mul hi.z)
  exact (((ha.mul hj.z).mul (FluxStable.same h.e)).mul (h₁.add h₂)).mono (by decide)

theorem Seed.pair (h : Seed m s) (hi : Link m N i i') (hj : Link m N j j') :
    FluxStable m N 1 (Adjust.pair s i j) (Adjust.pair s i' j') := by
  rw [Adjust.pair,Adjust.pair,hi.active,hj.active]
  split_ifs
  · exact h.cross hi hj
  · exact h.mixed hi hj
  · exact h.mixed hj hi
  · exact h.cross hi hj

end Turns.Reversal.Straight.Infinity.Jet
