import EvansChart
import EvansGeometryMode

/-! The simplified coordinate formulas agree with the moving coframe on
the full open exterior. The inverse identities use both contractions. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Matrix
noncomputable section
namespace PC3461.Evans.Symbol

private theorem inverse_check : ∀ i j : Fin 5,
    Scalar.equal ⟨2^192,16,1⟩ (Scalar.sum fun k => metInv i k * (met k j).v)
      (if i = j then 1 else 0) = true := by decide +kernel

theorem metInv_left (p : Domain) (i j : Fin 5) :
    ∑ k, (metInv i k).val p * (met k j).v.val p = if i = j then 1 else 0 := by
  have h := Scalar.sound_eq (inverse_check i j) p
  by_cases he : i = j <;> simpa [he] using h

theorem metInv_right (p : Domain) (i j : Fin 5) :
    ∑ k, (met i k).v.val p * (metInv k j).val p = if i = j then 1 else 0 := by
  have h := metInv_left p j i
  simp only [eq_comm (a := j) (b := i)] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [met_symm,metInv_symm,mul_comm]

private theorem num (n : ℕ) (p : Domain) :
    (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p

theorem met_radial (p : Domain) :
    (met 4 4).v.val p = Geometry.lapse (p.r/(p.r+7/5)) ^ 2 / p.r^2 := by
  have hr := p.hr
  rw [(Geometry.kerr_chart hr).2.1]
  norm_num [met,Den.val,num 5,num 7]
  field_simp
  ring

theorem met_mixed (i : Fin 4) : met i.castSucc 4 = 0 := by
  fin_cases i <;> rfl

theorem orient_radial (i : Fin 5) (a : Fin 10) : orient i 4 a = 0 := by
  fin_cases i <;> rfl

theorem met_tangent (p : Domain) (i j : Fin 4) :
    (met i.castSucc j.castSucc).v.val p =
      (p.r+7/5) * Geometry.metric (p.r/(p.r+7/5)) p.m i j := by
  have hr := p.hr
  have hv := p.hv
  have h := Geometry.kerr_chart hr
  have hx := h.2.2.1
  have ht := h.2.2.2.1
  fin_cases i <;> fin_cases j <;>
    norm_num [met,Den.val,Geometry.metric, hx,ht,Geometry.cross,
      num 5,num 7,num 14,num 125,num 350,num 1176,num 931] <;>
    field_simp <;> ring

theorem orient_tangent (p : Domain) (q : Fin 10 → ℝ) (i j : Fin 4) :
    let L := Geometry.coframe (p.r/(p.r+7/5)) p.m
    ∑ a, (orient i.castSucc j.castSucc a).v.val p * q a =
      (p.r+7/5) * (Lᵀ * Geometry.amplitudes p.m q * L) i j := by
  have hr := p.hr
  have hv := p.hv
  have hs : Geometry.cross (p.r/(p.r+7/5)) / fibre (p.r/(p.r+7/5)) =
      25*p.r*(5*p.r+14)/(125*p.r^2 + 350*p.r + 1176) := by
    rw [(Geometry.kerr_chart hr).2.2.2.2.1]
    field_simp
    ring
  fin_cases i <;> fin_cases j <;>
    norm_num [orient, Den.val, Matrix.mul_apply, Geometry.coframe, Geometry.amplitudes,
      Fin.sum_univ_succ, hs, num 2,num 3,num 5,num 14,num 25] <;>
    field_simp <;> ring

#print axioms orient_tangent
#print axioms metInv_left
#print axioms metInv_right
#print axioms met_tangent
#print axioms met_radial
#print axioms met_mixed
#print axioms orient_radial
end PC3461.Evans.Symbol
