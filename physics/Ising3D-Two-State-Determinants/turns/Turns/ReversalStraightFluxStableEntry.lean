import Turns.ReversalStraightFluxStableAxis

/-! # Relative precision of the normalized two-type determinant entries -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor

variable {K : Type*} [CommRing K] {m N : ℕ}
    {i j k i' j' k' : Site (Ring K)} {s : State (Ring K)}

set_option maxHeartbeats 500000

theorem Link.phase (h : Link m N i i') :
    FluxStable m N (-1) (Tensor.phase i) (Tensor.phase i') :=
  ((h.w.sub FluxStable.two).pow 2).mul h.z

theorem Link.excess (h : Link m N i i') (hs : Seed m s) :
    FluxStable m N 0 (Tensor.excess s i) (Tensor.excess s i') :=
  ((h.W.mul h.w).sub ((FluxStable.four.mul (FluxStable.same hs.ρ)).mono (by decide))).mul h.z

theorem Seed.p' (h : Seed m s) :
    FluxStable m N 4 (s.p + 2*s.ρ*s.E) (s.p + 2*s.ρ*s.E) :=
  (FluxStable.same h.p).add (((FluxStable.two.mul (FluxStable.same h.ρ)).mul (FluxStable.same h.E)).mono (by decide))

theorem Seed.q' (h : Seed m s) :
    FluxStable m N 4 (s.q - s.ρ*s.E) (s.q - s.ρ*s.E) :=
  (FluxStable.same h.q).sub (((FluxStable.same h.ρ).mul (FluxStable.same h.E)).mono (by decide))

theorem Seed.diag (h : Seed m s) (hi : Link m N i i') :
    FluxStable m N 1 (Adjust.diag s i-1) (Adjust.diag s i'-1) := by
  rw [Adjust.diag,Adjust.diag,hi.active]
  split
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    have t := FluxStable.same (N:=N) (h.a.sub h.ρ)
    have d := (t.mono (by decide : (3:ℤ) ≤ 4)).sub (h.p'.mul hi.phase)
    have r := d.add ((FluxStable.two.mul (FluxStable.same h.p)).mono (by decide))
    exact (r.mul hi.u).mono (by decide)
  · rw [Tensor.H,Tensor.H,hi.active,ite_eq_right (by assumption),ite_eq_right (by assumption)]
    have ev (a b c d e : Ring K) : 1+a-b+c+d+e-1=a-b+c+d+e := by ring
    rw [ev,ev]
    have a := ((FluxStable.same h.r).mono (by decide : (1:ℤ) ≤ 4)).sub hi.W
    have b := a.add ((FluxStable.same h.d).mono (by decide))
    have c := b.add (((FluxStable.eight.mul (FluxStable.same h.ρ)).mul (FluxStable.same h.e)).mono (by decide))
    exact c.add ((h.p'.mul (hi.excess h)).mono (by decide))

theorem Seed.U (h : Seed m s) (hi : Link m N i i') :
    FluxStable m N 1 (Tensor.U s i) (Tensor.U s i') := by
  rw [Tensor.U,Tensor.U,hi.active]
  split
  · have a := ((FluxStable.same (N:=N) h.B).mul hi.w).add (FluxStable.same h.ℓ)
    have b := (a.mono (by decide : (3:ℤ) ≤ 4+0)).add (h.q'.mul hi.phase)
    have c := b.sub ((FluxStable.two.mul (FluxStable.same h.q)).mono (by decide))
    exact (c.neg.mul hi.u).mono (by decide)
  · have a := (((FluxStable.same h.B).mul hi.W).mono (by decide : (4:ℤ) ≤ 4+1)).add (FluxStable.same h.c)
    have b := a.sub (((FluxStable.four.mul (FluxStable.same h.ρ)).mul (FluxStable.same h.e)).mono (by decide))
    exact (b.add (h.q'.mul (hi.excess h))).mono (by decide)

end Turns.Reversal.Straight.Infinity.Jet
