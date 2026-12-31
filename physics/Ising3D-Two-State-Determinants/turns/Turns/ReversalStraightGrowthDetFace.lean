import Turns.ReversalStraightGrowthTensor
import Turns.ReversalStraightTensorFace

/-!
# Canceling the active inverses before taking finite windows

The mixed crossing and the active diagonal are simplified using the two
exact inverse identities, then the inverses can be replaced by finite
geometric polynomials. In the leading specialization neither of these
entries uses the truncated active inverse.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor

namespace Adjust

variable {R A : Type*} [CommRing R] [CommRing A]
    (s : State R) (i j k : Site R)

def diag :=
  if i.active then 1 + (s.a-s.ρ-(s.p+2*s.ρ*s.E)*phase i + 2*s.p)*i.u
  else H s i

def mixed :=
  let b := s.a - j.w
  (1-s.a)^2 * j.z * s.e *
    ((i.z-1)*(1+(s.T+2*b)*i.u) + b^2*i.u*i.z)

def pair :=
  if i.active then
    if j.active then cross s i j else mixed s i j
  else if j.active then mixed s j i else cross s i j

def det :=
  tri (diag s i) (diag s j) (diag s k) (Tensor.U s i) (Tensor.U s j) (Tensor.U s k)
    (pair s i j) (pair s j k) (pair s k i)

end Adjust

def adjusted (K : Type*) [CommRing K] (m N : ℕ) : Ring K :=
  let i := axis K m N
  Adjust.det (data K) (i 0) (i 1) (i 2)

variable {K : Type*} [CommRing K]
    {i j k : Site (Ring K)} {s : State (Ring K)}

theorem Ready.adj_diag (h : Ready s) (hi : Axis i) : Good (Adjust.diag s i) := by
  rw [Adjust.diag]
  split
  · have hp := h.p.add ((Good.two.mul h.ρ).mul h.E)
    exact Good.one.add ((((h.a.sub h.ρ).sub (hp.mul hi.phase)).add (Good.two.mul h.p)).mul hi.u)
  · exact h.H hi

theorem Ready.adj_mixed (h : Ready s) (hi : Axis i) (hj : Axis j) :
    Good (Adjust.mixed s i j) := by
  have b := h.a.sub hj.w
  have t := Good.one.add ((h.T.add (Good.two.mul b)).mul hi.u)
  exact ((((Good.one.sub h.a).pow 2).mul hj.z).mul h.e).mul
    (((hi.z.sub Good.one).mul t).add (((b.pow 2).mul hi.u).mul hi.z))

theorem Ready.adj_pair (h : Ready s) (hi : Axis i) (hj : Axis j) :
    Good (Adjust.pair s i j) := by
  rw [Adjust.pair]
  split_ifs
  · exact h.cross hi hj
  · exact h.adj_mixed hi hj
  · exact h.adj_mixed hj hi
  · exact h.cross hi hj

set_option maxHeartbeats 500000 in
theorem Ready.adj_det (h : Ready s) (hi : Axis i) (hj : Axis j) (hk : Axis k) :
    Good (Adjust.det s i j k) := by
  have a := h.adj_diag hi
  have b := h.adj_diag hj
  have c := h.adj_diag hk
  have u := h.U hi
  have v := h.U hj
  have w := h.U hk
  have h₀ := ((a.mul b).mul c).sub ((a.mul v).mul w)
  have h₁ := (h₀.sub ((b.mul w).mul u)).sub ((c.mul u).mul v)
  have h₂ := h₁.sub (((Good.two.mul u).mul v).mul w)
  have h₃ := h₂.add ((h.adj_pair hi hj).mul (c.add w))
  exact (h₃.add ((h.adj_pair hj hk).mul (a.add u))).add ((h.adj_pair hk hi).mul (b.add v))

theorem Good.adjusted (m N : ℕ) : Good (Jet.adjusted K m N) :=
  ready.adj_det (axial m N 0) (axial m N 1) (axial m N 2)

end Turns.Reversal.Straight.Infinity.Jet
