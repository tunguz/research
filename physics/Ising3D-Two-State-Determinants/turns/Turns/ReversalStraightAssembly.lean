import Turns.ReversalStraightCanonical
import Turns.ReversalStraightActual
import Turns.ReversalStraightLimitEval

/-!
# Remaining determinant identities for the straight chart

The first expansion supplies the radius bound and the full divided
rows. The actual walk supplies the logarithmic derivative of the lift.
A single approximation for the undivided norm gives both integrality
and equality after reduction.
-/
noncomputable section
namespace Turns.Reversal.Straight
open PowerSeries Poles IsUltrametricDist

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} {x : RepeatScaled Q K} {y : K} {v : Point K} {P : Exp → ℕ → K}
  {a : Infinity.Input v P Q y} {hy : ‖y‖ < 1} {hg : Infinity.Growth a.F}
  {p : LiftParams v y} {h₃ : ‖(3:K)‖ < 1}

/-- N is the product from active differences of the limiting tensors.
The formal energy variable is retained in the finite row comparison,
before division in characteristic zero. -/
structure TopIdentity (x : RepeatScaled Q K) (a : Infinity.Input v P Q y)
    (hy : ‖y‖ < 1) (hg : Infinity.Growth a.F) (p : LiftParams v y)
    (h₃ : ‖(3:K)‖ < 1) where
  r : integers K
  root : r^2 = p.R
  N : (Polynomial (integers K))⟦X⟧
  norm : Boundary.ProjectedNorm (Polynomial.C r) (Polynomial.C p.D)
    Polynomial.X (Polynomial.C p.C) N
  difference : ∀ j : ℕ,
    ‖coeff j (actualNorm x p.g) - (integers K).subtype ((coeff j N).eval p.E)‖ < 1
  leading : ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
    6 * Infinity.row a hy hg p h₃ n = coeff (2*n) (Boundary.euler N)

variable (t : TopIdentity x a hy hg p h₃)

include t in
theorem TopIdentity.integral : IntegralNorm x p.g := by
  intro n
  have hh := (norm_add_le_max _ _).trans
    (max_le (t.difference n).le (((coeff n t.N).eval p.E).property :
      ‖(integers K).subtype ((coeff n t.N).eval p.E)‖ ≤ 1))
  rwa [ValuationSubring.subtype_apply,sub_add_cancel] at hh

theorem TopIdentity.mapped :
    PowerSeries.map residue (integralLift x p.g t.integral) =
      PowerSeries.map (residue.comp (Polynomial.evalRingHom p.E)) t.N := by
  ext n
  rw [coeff_map,coeff_map,RingHom.comp_apply,← sub_eq_zero,← map_sub,valnorm_lt]
  change ‖(integers K).subtype (_ - _)‖ < 1
  rw [map_sub,← coeff_map,map_lift]
  exact t.difference _

include t in
theorem TopIdentity.lift (hx : Small v) (hr : v 5 ≠ 0)
    (hf : First.Pattern P) (hc : Q ≠ 0) :
    Nonempty (Lift v y (integers K) (ClosedResidue K)) := by
  have he := hf.estimates (Infinity.firstProjection a hy) hx h₃
  have hd : residue p.E = residue p.D := by
    rw [eq_comm,← sub_eq_zero,← map_sub,valnorm_lt]
    change ‖(p.D:K)-(p.E:K)‖ < 1
    have hu : 0 < ‖p.χ‖ := p.size.symm ▸ base_pos hr
    rw [p.straight,p.energy,← sub_div,norm_div,div_lt_one hu,p.size]
    exact he.relation h₃ hx hr
  let p' : LiftParams v y := { p with
    r := residue t.r
    root := by rw [←map_pow,t.root] }
  have hrow : RawLiftRows p' Q :=
    ⟨integralLift x p.g t.integral, lift_one x p.g _, lift_ghost x p.g _,
      Infinity.row a hy hg p h₃,
      fun n _ _ => Infinity.row_is_canonical a hy hg p h₃ hx n,
      fun n hl hu => t.norm.straight t.root hl hu (t.leading n hl hu),
      t.norm.specialize residue hd t.mapped⟩
  exact hrow.lift hc hr (Infinity.radiusEstimate a hy hg hx h₃)

/-- Chart expansions with their geometric support and identification
of the determinant at infinity. Neither integrality of the evaluated norm,
nor pole vanishing, nor a bound on y in terms of the new radius is assumed. -/
structure ExpandedData (x : RepeatScaled Q K) (v : Point K) (y : K) where
  P : Exp → ℕ → K
  A : Exp → ℕ → K
  first : Infinity.Input v A Q y
  faces : First.Pattern A
  growth : Infinity.Growth first.F
  top : ∀ (hy : ‖y‖ < 1) (p : LiftParams v y) (h₃ : ‖(3:K)‖ < 1),
    Nonempty (TopIdentity x first hy growth p h₃)
  second : Expansion (First.nextScale v) P ((Q : K)/2) (y / v 5)
  marked : MarkedExpansion (First.nextScale v) P

def ExpandedInput (x : RepeatScaled Q K) : Prop :=
  ∀ μ : integers K, μ*x.M = 1 →
    Nonempty (ExpandedData x (chart x μ) ((μ:K)*x.y))

theorem ExpandedInput.chart [IsAlgClosed K] (h : ExpandedInput x) (h₃ : ‖(3:K)‖ < 1)
    (hc : Q ≠ 0) (hb : residue x.B = 0) : ChartInput x := by
  intro μ hμ
  obtain ⟨d⟩ := h μ hμ
  have hsmall := chart_small x μ hb
  have hr : Straight.chart x μ 5 ≠ 0 := by
    have hm := x.unit.resolve_right (not_not.mpr hb)
    have hu : (x.M : K) ≠ 0 := norm_pos_iff.mp (by rw [norm_unit _ hm]; exact zero_lt_one)
    exact mul_ne_zero x.rho_ne hu
  have hy : ‖(μ:K)*x.y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) μ.property).trans_lt x.y_small
  have hbound := Infinity.radiusEstimate d.first hy d.growth hsmall h₃
  have hQ : (Q:K) ≠ 0 := by exact_mod_cast hc
  obtain ⟨p⟩ := liftParams h₃ hr (hbound.le h₃ hQ hr)
  obtain ⟨ht⟩ := d.top hy p h₃
  obtain ⟨l⟩ := ht.lift hsmall hr d.faces hc
  exact ⟨d.P,d.A,d.first,d.faces,l,d.second,d.marked⟩

end Turns.Reversal.Straight
