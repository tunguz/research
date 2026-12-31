import Turns.ReversalMixedCubic
import Turns.ReversalMixedChart
import Turns.ReversalProjectionInitial

/-!
# The mixed-pole reduction at the secondary scale

This interface separates the analytic inputs concerning the projections
from the consequences proved using valuations and the matrix walk. It
uses the actual secondary scale, prior to dividing by M.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} (x : RepeatScaled c K)

/-- Projection inputs assembled in ReversalMixedFinish.

* At the first nonzero scale of p,E,q, the reduced leading Euler
  derivatives are regular in the indicated groups.
* At the mixed common pole, after taking p as scale, the quadratic
  term has a moving double pole and the cubic term admits the
  indicated specialization.
* In the chart where M and B have equal nonzero residue, principal
  coefficients satisfy the simultaneous approximations in PrincipalInput.
-/
structure ProjectedData : Prop where
  initial : residue x.B ≠ 0 → ∀ χ P E Q : integers K, χ ≠ 0 → residue χ = 0 →
    p x = χ*P → x.E = χ*E → q x = χ*Q →
    (residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue Q ≠ 0) →
    Projection.Initial (residue x.M) (residue x.B) (residue P) (residue E) (residue Q)
  cubic : residue x.B ≠ 0 → residue x.M-residue x.B ≠ 0 → p x ≠ 0 →
    ∀ e t : integers K, x.E = p x*e → q x = p x*t → residue t = -1 →
    CommonSeries residue (p x)
  principal : PrincipalInput x

theorem reduction_scale (hne : p x ≠ 0 ∨ x.E ≠ 0 ∨ q x ≠ 0) :
    ∃ χ P E Q : integers K, χ ≠ 0 ∧ residue χ = 0 ∧
    p x = χ*P ∧ x.E = χ*E ∧ q x = χ*Q ∧
    (residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue Q ≠ 0) := by
  obtain ⟨χ,P,E,Q,hχ,hp,he,hq,hu⟩ := normalize residue (p x) x.E (q x)
    (by rw [p,map_sub,x.d_eq,sub_self]) x.e_eq (by simp [q,x.g_eq,x.rho_small])
  have hn : χ ≠ 0 := by
    intro hz
    simp [hp,he,hq,hz] at hne
  refine ⟨χ,P,E,Q,hn,hχ,hp,he,hq,?_⟩
  rcases hu with h|h|h
  · exact .inl (by rw [h,map_one]; exact one_ne_zero)
  · exact .inr (.inl (by rw [h,map_one]; exact one_ne_zero))
  · exact .inr (.inr (by rw [h,map_one]; exact one_ne_zero))

theorem no_distinct [CharP (ClosedResidue K) 3] (h : ProjectedData x)
    (hb : residue x.B ≠ 0) {χ P E Q : integers K} (hne : χ ≠ 0)
    (hp : p x = χ*P) (he : x.E = χ*E) (hq : q x = χ*Q)
    (hu : residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue Q ≠ 0)
    (hfirst : Leading (residue x.M) (residue x.B) (residue P) (residue E) (residue Q)) :
    residue x.M = residue x.B := by
  by_contra hmb
  have hc := sub_ne_zero.mpr hmb
  have hP := hfirst.p_unit hb hc hu
  obtain ⟨v,hv⟩ := (unit_lift _ hP).exists_right_inv
  have hn : p x ≠ 0 := by rw [hp]; exact mul_ne_zero hne (unit_lift _ hP).ne_zero
  have hr : residue P*residue v = 1 := by rw [← map_mul,hv,map_one]
  apply no_common_series residue hn
  apply h.cubic hb hc hn (v*E) (v*Q)
  · rw [he,hp,mul_assoc,← mul_assoc P,hv,one_mul]
  · rw [hq,hp,mul_assoc,← mul_assoc P,hv,one_mul]
  · rw [map_mul]
    linear_combination residue v*(hfirst.common hc)-hr

theorem require_small [IsAlgClosed K] (h₃ : ‖(3:K)‖ < 1)
    (hne : x.D-x.M ≠ 0 ∨ x.E ≠ 0 ∨ x.G-x.ρ*x.M*x.B ≠ 0)
    (h : ProjectedData x) : residue x.B = 0 := by
  let := residue_char h₃
  by_contra hb
  obtain ⟨χ,P,E,Q,hn,hχ,hp,he,hq,hu⟩ := reduction_scale x hne
  have hi := h.initial hb χ P E Q hn hχ hp he hq hu
  have hfirst : Leading (residue x.M) (residue x.B) (residue P) (residue E) (residue Q) :=
    ⟨hi.first, hi.second hb, hi.common hb⟩
  have hmb := no_distinct x h hb hn hp he hq hu hfirst
  obtain ⟨he₀,hp₀,hq₀⟩ := hfirst.mixed hb hmb hu
  obtain ⟨μ,hμ⟩ := (unit_lift x.M (hmb.trans_ne hb)).exists_left_inv
  obtain ⟨v,hv⟩ := (unit_lift E he₀).exists_right_inv
  have hr : residue E*residue v = 1 := by rw [← map_mul,hv,map_one]
  apply chart_exclusion x h₃ h.principal hmb hb (P := x.M*P*v) (Q := x.M*Q*v) hμ
  · rw [hp,he]
    linear_combination (μ*χ*P*E*v)*hμ + (μ*χ*P)*hv
  · rw [hq,he]
    linear_combination (μ*χ*Q*E*v)*hμ + (μ*χ*Q)*hv
  · rw [map_mul,map_mul,hp₀,mul_assoc,hr,mul_one]
  · rw [map_mul,map_mul,hq₀,hr]
  · rw [he]; exact mul_ne_zero hn (unit_lift _ he₀).ne_zero

end Turns.ReversalMixed
