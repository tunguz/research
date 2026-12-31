import Turns.ReversalMixedMatchInverse
import Turns.ReversalMixedMoving

/-!
# The moving double pole as a linear coefficient

Translate the numerator and complementary denominator together by the
inverse affine change. The first two terms of their quotient determine
the principal part, even if the complementary denominator is nonconstant.
-/

noncomputable section
namespace Turns.ReversalMixed.Match

open scoped Polynomial PowerSeries
open Polynomial
open Turns.Decay Turns.Decay.PoleGroup

variable {R : Type*} [CommRing R]

private theorem first_two {L : R⟦X⟧} {T S : R[X]} (h : L * ↑S = ↑T) :
    X^2 ∣ T - (C (PowerSeries.constantCoeff L) + C (PowerSeries.coeff 1 L) * X)*S := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [← coeff_coe, coe_sub, coe_mul, coe_add, coe_mul, coe_C, coe_C, coe_X, ← h]
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · simp
  · simp [PowerSeries.coeff_one_mul]

private theorem shift_two {A D : R[X]} {α r : R} (hr : r*α = 1)
    {L : R⟦X⟧}
    (h : L * ↑(D.comp (C r * (1-X))) = ↑(A.comp (C r * (1-X)))) :
    factor α ^ 2 ∣ A - (C (PowerSeries.constantCoeff L) +
      C (PowerSeries.coeff 1 L) * factor α)*D := by
  have hi : (C r * (1-X)).comp (factor α) = X := by
    rw [mul_comp,C_comp,sub_comp,one_comp,X_comp,factor,sub_sub_cancel,
      ← mul_assoc,← map_mul,hr,map_one,one_mul]
  obtain ⟨q,hq⟩ := first_two h
  refine ⟨q.comp (factor α),?_⟩
  have he := congrArg (fun p : R[X] => p.comp (factor α)) hq
  simpa only [sub_comp,mul_comp,add_comp,C_comp,X_comp,comp_assoc,hi,comp_X,pow_comp] using he

private theorem get_summands {α a b : R} :
    ∃ f g : R⟦X⟧, f * (1-PowerSeries.C α*PowerSeries.X)^1 = PowerSeries.C a ∧
      g * (1-PowerSeries.C α*PowerSeries.X)^2 = PowerSeries.C b := by
  have hu : IsUnit (1-PowerSeries.C α*PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u,hu'⟩ := hu.exists_left_inv
  refine ⟨PowerSeries.C a*u, PowerSeries.C b*(u^2),?_,?_⟩
  · rw [pow_one,mul_assoc,hu',mul_one]
  · rw [mul_assoc,← mul_pow,hu',one_pow,mul_one]

variable (G : PoleGroup R) [Nontrivial R]

private theorem read_two {α a b : R} (hα : IsUnit α) (hp : factor α ∈ G.pole)
    {A D : R[X]} (hd : D ∈ G.away)
    {L : R⟦X⟧} (hf : L * ↑(D*factor α^2) = ↑A)
    (h : factor α^2 ∣ A-(C b+C a*factor α)*D) :
    α * PowerSeries.coeff 1 (G.test (PowerSeries.X * d⁄dX L)) = a := by
  obtain ⟨u,v,hu,hv⟩ := get_summands (α:=α) (a:=a) (b:=b)
  obtain ⟨q,hq⟩ := h
  have ha := congrArg (fun p : R[X] => (p : R⟦X⟧)) hq
  simp only [coe_sub,coe_add,coe_mul,coe_pow,coe_C, factor,coe_X,coe_one] at ha hf
  have hleft : L - (u+v) ∈ G.split.right := by
    apply G.right_iff.mpr
    refine ⟨D,hd,q,?_⟩
    have ht : IsUnit (1-PowerSeries.C α*PowerSeries.X) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    apply (ht.pow 2).mul_right_cancel
    linear_combination hf + ha - (↑D:R⟦X⟧)*(1-PowerSeries.C α*PowerSeries.X)*hu - (↑D:R⟦X⟧)*hv
  have hm := fraction_mem G hα hp (by decide : 0<1) hu
  have hn := fraction_mem G hα hp (by decide : 0<2) hv
  have hr := G.right_euler hleft
  have ht : L = (L - (u+v)) + (u+v) := (sub_add_cancel ..).symm
  rw [ht, map_add, mul_add, map_add, mul_add,
    G.test_add (G.split.rmem hr) (G.split.ambient.add_mem hm hn),G.test_right hr,zero_add,
    G.test_add hm hn, map_add,mul_add,(fraction G hα hp (by decide : 0<1) hu).1,
    (fraction G hα hp (by decide : 0<2) hv).1]
  simp

/-- The first principal coefficient of a fraction with a double pole at
the unit reciprocal of α equals the slope of its translated numerator
after dividing by the translated complementary denominator. -/
theorem double_pole {α r : R} (hr : r*α = 1) (hp : factor α ∈ G.pole)
    {A D : R[X]} (hd : D ∈ G.away)
    {g L : R⟦X⟧} (hg : g * ↑(D*factor α^2) = ↑A)
    (hL : L * ↑(D.comp (C r * (1-X))) = ↑(A.comp (C r * (1-X)))) :
    α * PowerSeries.coeff 1 (G.test (PowerSeries.X * d⁄dX g)) = PowerSeries.coeff 1 L :=
  read_two G (isUnit_iff_exists_inv.mpr ⟨r, by rw [mul_comm,hr]⟩)
    hp hd hg (shift_two hr hL)

end Turns.ReversalMixed.Match
