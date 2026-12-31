import Turns.ReversalMomentExactTraceRows
import Turns.ReversalMomentMarker

/-!
# Recovering the seven parameters from a centered marker

The trace normalization uses the coordinate r instead of x. The two
quadratic coordinates containing j and p determine their sum and
difference. Thus even when some parameters vanish the evaluated
polynomial identifies all seven marked scalars.
-/

noncomputable section
namespace Turns.ReversalMoment.Marker
open LastPole.Tensor Polynomial
open Reversal.Poles (integers)

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {r j q p e g b : K}

private theorem recover {R : Type*} [Field R] [CharZero R]
    {r j q p e g b r' j' q' p' e' g' b' : R}
    (h : point r' j' q' p' e' g' b' = point r j q p e g b) :
    r' = r ∧ j' = j ∧ q' = q ∧ p' = p ∧ e' = e ∧ g' = g ∧ b' = b := by
  have hr : r' = r := congrFun h 2
  have hb : b' = b := congrFun h 1
  have he : e' = e := congrFun h 4
  subst r' b' e'
  have hd := congrFun h 3
  have hh := congrFun h 6
  have hq := congrFun h 5
  have hg := congrFun h 7
  simp [point] at hd hh hq hg
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · linear_combination (hd + hh) / 2
  · linear_combination hq
  · linear_combination (hd - hh) / 2
  · linear_combination hg + hq

private theorem map_point {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r j q p e g b : R) :
    (fun i => φ (point r j q p e g b i)) =
      point (φ r) (φ j) (φ q) (φ p) (φ e) (φ g) (φ b) := by
  funext i
  fin_cases i <;> simp [point, map_ofNat]

theorem identify (M : Marker (point r j q p e g b))
    (h x j' q' p' e' g' b' : integers K) (hh : 2*h = 1)
    (hy : M.y = point ((1-X*C x)*C h) (X*C j') (X*C q') (X*C p') (X*C e') (X*C g') (X*C b')) :
    M.t*(x : K) = 1-2*r ∧ M.t*(j' : K) = j ∧ M.t*(q' : K) = q ∧ M.t*(p' : K) = p ∧
    M.t*(e' : K) = e ∧ M.t*(g' : K) = g ∧ M.t*(b' : K) = b := by
  let φ := eval₂RingHom (integers K).subtype M.t
  have hh' : 2 * (h : K) = 1 := by
    rw [← ValuationSubring.subtype_apply, ← map_ofNat (integers K).subtype 2, ← map_mul, hh, map_one]
  have hline (a : integers K) : φ (X*C a) = M.t * (a : K) := by simp [φ]; rw [mul_comm]
  have he : (fun i => φ (M.y i)) = point r j q p e g b := funext M.eval
  rw [hy, map_point, map_mul, map_sub, map_one, show φ (C h) = (h : K) by simp [φ]] at he
  simp only [hline] at he
  obtain ⟨hr,hs⟩ := recover he
  refine ⟨?_,hs⟩
  conv_rhs => rw [← hr]
  rw [mul_left_comm (2:K), hh', mul_one, sub_sub_cancel]

end Turns.ReversalMoment.Marker
