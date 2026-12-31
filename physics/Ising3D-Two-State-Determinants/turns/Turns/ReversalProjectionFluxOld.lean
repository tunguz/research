import Turns.ReversalProjectionFluxOldState

/-!
# The projected adjusted determinant has constant term one

The geometric truncation only enters the active inverse relation. Its
order is the full truncation length in the weighted Laurent filtration.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Old
open PowerSeries Infinity.Jet

private theorem adjusted_inverse {A : Type*} [CommRing A] {t c y : Graded A}
    (a : Graded A) (N : ℕ) (hc : (1-t)*c = 1) (hy : At 1 (c*y)) :
    Close N ((1+a-y-a-t)*(c*geom (c*y) N)) 1 := by
  have he : (1+a-y-a-t)*c = 1-c*y := by
    linear_combination hc
  rw [← mul_assoc,he]
  exact geometric_inv hy N

private theorem normalized {A : Type*} [CommRing A] {t : Tensor.State (Graded A)}
    {v : Tensor.Site (Graded A)} (ht : StateBound t) (hv : SiteBound v)
    (hi : v.active → Close 1 ((v.w-t.a-t.T)*v.u) 1) :
    Close 1 (if v.active then (-t.T+v.w-t.ρ)*v.u else 1+t.r-v.W) 1 := by
  split
  next h =>
    rw [Close,show (-t.T+v.w-t.ρ)*v.u-1 =
      (v.w-t.a-t.T)*v.u-1+(t.a-t.ρ)*v.u by ring]
    exact At.add (hi h) ((ht.a.sub ht.ρ).mul_le hv.u (by decide))
  · rw [Close,sub_right_comm,add_sub_cancel_left]
    exact (ht.r.mono (show (1 : ℤ) ≤ 2 by decide)).sub hv.W

variable (K : Type*) [Field K] (m N : ℕ) (j k : Fin 3)

theorem u : At 0 (i K m N j).u :=
  (siteBound K m N j).u

theorem active_inv (h : (i K m N j).active) :
    Close N (((i K m N j).w - (s K).a - (s K).T) * (i K m N j).u) 1 := by
  have hj := (active K m N j).mp h
  simp only [i,Transform.phase,ite_eq_left hj,s,Transform.second]
  exact adjusted_inverse _ N (scale_inv K) (ratioBound K j)

theorem active_z (h : (i K m N j).active) :
    (1 + (s K).a - (i K m N j).w) * (i K m N j).z = 1 := by
  have hj := (active K m N j).mp h
  simp only [i,Transform.phase,ite_eq_left hj,s,Transform.second,sub_sub_cancel,
    ← map_mul,U_mul_Ui,map_one]

theorem norm (hN : 0 < N) :
    Close 1 (if (i K m N j).active then
      (-(s K).T + (i K m N j).w - (s K).ρ) * (i K m N j).u
      else 1 + (s K).r - (i K m N j).W) 1 :=
  normalized (stateBound K) (siteBound K m N j) fun h =>
    (active_inv K m N j h).mono (by omega)

theorem diag : Close 1 (Adjust.diag (s K) (i K m N j)) 1 :=
  (stateBound K).diag (siteBound K m N j)

theorem U : At 1 (Tensor.U (s K) (i K m N j)) :=
  (stateBound K).U (siteBound K m N j)

theorem mixed_multiplier :
    At 0 ((1-(s K).a)^2 * (i K m N k).z * (s K).e * ((i K m N j).z-1)) :=
  (stateBound K).mixed_multiplier (siteBound K m N j) (siteBound K m N k)

theorem pair : At 1 (Adjust.pair (s K) (i K m N j) (i K m N k)) :=
  (stateBound K).pair (siteBound K m N j) (siteBound K m N k)

theorem det : Close 1 (Adjust.det (s K) (i K m N 0) (i K m N 1) (i K m N 2)) 1 :=
  (stateBound K).det (siteBound K m N 0) (siteBound K m N 1) (siteBound K m N 2)

end Turns.Reversal.Straight.Flux.Old
