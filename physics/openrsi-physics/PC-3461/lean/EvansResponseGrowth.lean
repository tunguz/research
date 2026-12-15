import EvansReflectPolar
import EvansGaugeEquation

/-! Growth can be seen both at a fixed exterior radius and in the
coefficient of the order-four normalizable term with zero source. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans
open Symbol

def elapse (x : Idx → ℝ) (T : ℝ) := Function.update x 0 (x 0 + Kerr.ω * T)

theorem elapse_time (s : Rate) (x T : ℝ) :
    Real.exp (w s * (x + Kerr.ω * T)) = Real.exp (s.val*T) * Real.exp (w s*x) := by
  rw [mul_add,Real.exp_add,Kerr.growth,mul_comm]

theorem response_change (s : Rate) (b : Amplitude) (x : Reflect.Coord)
    (T : ℝ) (i j : Idx) :
    Reflect.coefficient s b (elapse x T) i j =
      Real.exp (s.val*T) * Reflect.coefficient s b x i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Reflect.coefficient,Reflect.block,Fin.lastCases_last,Fin.lastCases_castSucc,mul_zero]
  have h2 : elapse x T 2 = x 2 := Function.update_of_ne (by decide) _ _
  have h4 : elapse x T 4 = x 4 := Function.update_of_ne (by decide) _ _
  have h0 : elapse x T 0 = x 0 + Kerr.ω * T := Function.update_self _ _ _
  simp only [Reflect.stress,Reflect.frame,h2,h4,h0,elapse_time,mul_neg,mul_assoc]

theorem rate_growth {s : Rate} {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (he : ∀ T, f T = Real.exp (s.val*T) * c) :
    Tendsto (fun T => |f T|) atTop atTop := by
  have hs : 0 < s.val := bracket.1.trans_le s.property.1
  have ht : Tendsto (fun T : ℝ => s.val*T) atTop atTop := tendsto_id.const_mul_atTop hs
  simp only [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (Real.tendsto_exp_atTop.comp ht).atTop_mul_const (abs_pos.mpr hc)

theorem boundary_growth {s : Rate} {b : Amplitude} (hb : b ≠ 0) :
    ∃ x ∈ Reflect.strip, x 4 = 0 ∧ ∃ i j, Reflect.coefficient s b x i j ≠ 0 ∧
      Tendsto (fun T => |Reflect.coefficient s b (elapse x T) i j|) atTop atTop := by
  obtain ⟨x,hx,hr,i,j,hn⟩ := Reflect.coefficient_ne s b hb
  exact ⟨x,hx,hr,i,j,hn,rate_growth (s := s) hn (fun T => response_change s b x T i j)⟩

def InteriorGrowth (s : Rate) (H : MetricField) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ p : Domain, p.r < δ ∧ p.m = 1/2 ∧ p.w = w s ∧
    ∃ i j : Idx, i ≠ 0 ∧ j ≠ 0 ∧ H 0 p i j ≠ 0 ∧
    Tendsto (fun T => |chartLift s H (atPoint (Kerr.ω*T) p) i j|) atTop atTop

theorem cutoff_growth {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    InteriorGrowth s (cutoffField s a b g) := by
  intro δ hδ
  obtain ⟨p,hr,hm,hw,i,j,hi,hj,hn⟩ := h.nonzero (min δ 1) (lt_min hδ zero_lt_one)
  have he : cutoffField s a b g 0 p i.castSucc j.castSucc ≠ 0 := by
    rw [cutoff_inner s a b g 0 p hw (lt_min_iff.mp hr).2.le]
    exact hn
  refine ⟨p,(lt_min_iff.mp hr).1,hm,hw,i.castSucc,j.castSucc,?_,?_,he,
    rate_growth (s := s) he ?_⟩
  · exact fun hx => hi (Fin.castSucc_injective 4 hx)
  · exact fun hx => hj (Fin.castSucc_injective 4 hx)
  · intro T
    rw [chartLift,atPoint_eq s _ p hw]
    exact congrArg (fun x : Square => x i.castSucc j.castSucc) (cutoff_time s a b g T p hw)

#print axioms response_change
#print axioms boundary_growth
#print axioms cutoff_growth
end PC3461.Evans
