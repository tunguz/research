import Turns.ReversalPolesFluxClose
import Turns.ReversalStraightGrowthDetFace

/-!
# Filtration estimates for the adjusted determinant

An active inverse phase can cost one unit of weight. The stronger
bounds on the coupling coefficients absorb both inverse phases in a
crossing even when both axes are active.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Old
open Infinity.Jet

variable {A : Type*} [CommRing A]

structure StateBound (t : Tensor.State (Graded A)) : Prop where
  ρ : At 2 t.ρ
  a : At 2 t.a
  p : At 2 t.p
  E : At 4 t.E
  q : At 2 t.q
  B : At 2 t.B
  ℓ : At 2 t.ℓ
  T : At 2 t.T
  r : At 2 t.r
  d : At 2 t.d
  e : At 4 t.e
  c : At 2 t.c

structure SiteBound (v : Tensor.Site (Graded A)) : Prop where
  w : At 0 v.w
  W : At 1 v.W
  z : At (-1) v.z
  u : At 0 v.u

theorem two : At 0 (2 : Graded A) := by
  rw [← one_add_one_eq_two]
  exact At.one.add At.one

theorem four : At 0 (4 : Graded A) := by
  rw [show (4 : Graded A) = 2+2 by norm_num]
  exact two.add two

theorem eight : At 0 (8 : Graded A) := by
  rw [show (8 : Graded A) = 4+4 by norm_num]
  exact four.add four

theorem geometric {f : Graded A} (hf : At 0 f) (N : ℕ) : At 0 (geom f N) :=
  At.sum fun j _ => hf.pow_zero j

theorem geometric_inv {f : Graded A} (hf : At 1 f) (N : ℕ) :
    Close N ((1-f)*geom f N) 1 := by
  rw [Close,geom,← neg_sub f 1,neg_mul,mul_geom_sum,neg_sub,sub_right_comm,sub_self,zero_sub]
  simpa only [one_mul] using (hf.pow N).neg

variable {t : Tensor.State (Graded A)} {v w : Tensor.Site (Graded A)}

theorem SiteBound.phase (hv : SiteBound v) : At (-1) (Tensor.phase v) :=
  ((hv.w.sub two).pow_zero 2).mul_le hv.z (by decide)

theorem StateBound.excess (ht : StateBound t) (hv : SiteBound v) :
    At 0 (Tensor.excess t v) :=
  ((hv.W.mul hv.w).sub (four.mul_le ht.ρ (by decide))).mul_le hv.z (by decide)

theorem StateBound.pE (ht : StateBound t) : At 2 (t.p+2*t.ρ*t.E) :=
  ht.p.add ((two.mul ht.ρ).mul_le ht.E (by decide))

theorem StateBound.qE (ht : StateBound t) : At 2 (t.q-t.ρ*t.E) :=
  ht.q.sub (ht.ρ.mul_le ht.E (by decide))

theorem StateBound.diag (ht : StateBound t) (hv : SiteBound v) :
    Close 1 (Adjust.diag t v) 1 := by
  rw [Adjust.diag,Close]
  split
  · rw [add_sub_cancel_left]
    have hp := (ht.a.sub ht.ρ).mono (show (1 : ℤ) ≤ 2 by decide)
    exact ((hp.sub (ht.pE.mul_le hv.phase (by decide))).add
      (two.mul_le ht.p (by decide))).mul_le hv.u (by decide)
  next h =>
    rw [Tensor.H,ite_eq_right h,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,
      sub_right_comm,add_sub_cancel_left]
    exact ((((ht.r.mono (by decide)).sub hv.W).add (ht.d.mono (by decide))).add
      ((eight.mul ht.ρ).mul_le ht.e (by decide))).add
      (ht.pE.mul_le (ht.excess hv) (by decide))

theorem StateBound.U (ht : StateBound t) (hv : SiteBound v) : At 1 (Tensor.U t v) := by
  rw [Tensor.U]
  split
  · have h := (ht.B.mul_le hv.w (show (1 : ℤ) ≤ 2+0 by decide)).add (ht.ℓ.mono (by decide))
    exact ((h.add (ht.qE.mul_le hv.phase (by decide))).sub
      (two.mul_le ht.q (by decide))).neg.mul_le hv.u (by decide)
  · have h := (ht.B.mul_le hv.W (show (1 : ℤ) ≤ 2+1 by decide)).add (ht.c.mono (by decide))
    exact (h.sub ((four.mul ht.ρ).mul_le ht.e (by decide))).add
      (ht.qE.mul_le (ht.excess hv) (by decide))

theorem StateBound.mixed_multiplier (ht : StateBound t) (hv : SiteBound v) (hw : SiteBound w) :
    At 0 ((1-t.a)^2 * w.z * t.e * (v.z-1)) := by
  have hf := (((At.one.sub (ht.a.mono (by decide))).pow_zero 2).mul hw.z).mul ht.e
  exact hf.mul_le (hv.z.sub (At.one.mono (by decide))) (by decide)

theorem StateBound.mixed (ht : StateBound t) (hv : SiteBound v) (hw : SiteBound w) :
    At 1 (Adjust.mixed t v w) := by
  have hb := (ht.a.mono (show (0 : ℤ) ≤ 2 by decide)).sub hw.w
  have hf := (((At.one.sub (ht.a.mono (by decide))).pow_zero 2).mul hw.z).mul ht.e
  have hu := At.one.add (((ht.T.mono (show (0 : ℤ) ≤ 2 by decide)).add
    (two.mul_le hb (by decide))).mul_le hv.u (by decide))
  have hz := hv.z.sub (At.one.mono (by decide))
  exact hf.mul_le ((hz.mul hu).add (((hb.pow_zero 2).mul hv.u).mul_le hv.z
    (by decide))) (by decide)

theorem StateBound.cross (ht : StateBound t) (hv : SiteBound v) (hw : SiteBound w)
    (h : v.active = w.active) : At 1 (Tensor.cross t v w) := by
  have hf := (((At.one.sub (ht.a.mono (by decide))).pow_zero 2).mul hv.z).mul hw.z
  rw [Tensor.cross,h]
  split_ifs
  · exact hf.mul_le ((((ht.E.mul ((hv.w.sub hw.w).pow_zero 2)).mul hv.u).mul hw.u).neg)
      (by decide)
  · exact hf.mul_le (ht.E.mul ((hv.W.sub hw.W).pow 2)).neg (by decide)

theorem StateBound.pair (ht : StateBound t) (hv : SiteBound v) (hw : SiteBound w) :
    At 1 (Adjust.pair t v w) := by
  rw [Adjust.pair]
  split_ifs
  · exact ht.cross hv hw (by simp_all)
  · exact ht.mixed hv hw
  · exact ht.mixed hw hv
  · exact ht.cross hv hw (by simp_all)

private theorem mul_close {f g : Graded A} (hf : Close 1 f 1) (hg : Close 1 g 1) :
    Close 1 (f*g) 1 := by
  simpa only [one_mul] using hf.mul hg hf.at_zero At.one

private theorem sub_at {f g : Graded A} (hf : Close 1 f 1) (hg : At 1 g) :
    Close 1 (f-g) 1 := by
  rw [Close,sub_right_comm]
  exact At.sub hf hg

private theorem add_at {f g : Graded A} (hf : Close 1 f 1) (hg : At 1 g) :
    Close 1 (f+g) 1 := by
  rw [Close,add_sub_right_comm]
  exact At.add hf hg

theorem StateBound.det {l : Tensor.Site (Graded A)} (ht : StateBound t) (hv : SiteBound v)
    (hw : SiteBound w) (hl : SiteBound l) : Close 1 (Adjust.det t v w l) 1 := by
  have a := ht.diag hv
  have b := ht.diag hw
  have c := ht.diag hl
  have u := ht.U hv
  have y := ht.U hw
  have z := ht.U hl
  have h₀ := mul_close (mul_close a b) c
  have h₁ := sub_at h₀ ((a.at_zero.mul y).mul_le z (by decide))
  have h₂ := sub_at h₁ ((b.at_zero.mul z).mul_le u (by decide))
  have h₃ := sub_at h₂ ((c.at_zero.mul u).mul_le y (by decide))
  have h₄ := sub_at h₃ (((two.mul u).mul y).mul_le z (by decide))
  have h₅ := add_at h₄ ((ht.pair hv hw).mul_le (add_at c z).at_zero (by decide))
  have h₆ := add_at h₅ ((ht.pair hw hl).mul_le (add_at a u).at_zero (by decide))
  exact add_at h₆ ((ht.pair hl hv).mul_le (add_at b y).at_zero (by decide))

end Turns.Reversal.Straight.Flux.Old
