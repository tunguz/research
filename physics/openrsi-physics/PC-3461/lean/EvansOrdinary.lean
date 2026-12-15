import EvansLinearFlow
import EvansGridEquation

/-! Ordinary continuation, for all rates simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Finset
namespace PC3461.Evans.Pack

abbrev Operator := Vec →L[ℝ] Vec

def cut (b : Side) : ℝ := (freqDen b:ℝ)⁻¹

theorem cut_pos (b : Side) : 0 < cut b := inv_pos.mpr (freq_pos _)
theorem cut_lt (b : Side) : cut b < 1 := by cases b <;> norm_num [cut, freqDen]

theorem cut_eq (b : Side) : (freqDen b:ℝ) * cut b = 1 := mul_inv_cancel₀ (freq_pos b).ne'

theorem Form.cont (p : Form) : Continuous (fun s => p.eval s) := by
  apply Continuous.div_const
  induction p.row with
  | nil => simp only [evaluate]; exact continuous_const
  | cons u r ih =>
    obtain ⟨q,l⟩ := u
    simp only [evaluate]
    exact (continuous_const.mul (Arb.mono_cont l)).add ih

def motion (b : Side) (x : ℝ) (s : Rate) : Operator :=
  let T := system b s
  ContinuousLinearMap.pi fun i : Fin 20 =>
    (value T.g x)⁻¹ • ∑ j, value (T.a i j) x •
      (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ)

theorem motion_val (b : Side) (x : ℝ) (s : Rate) (v : Vec) (i : Fin 20) :
    motion b x s v i = (value (system b s).g x)⁻¹ * act (system b s) x v i := by
  simp only [motion, ContinuousLinearMap.pi_apply, _root_.smul_apply, _root_.sum_apply,
    smul_eq_mul, act]
  rfl

theorem motion_iff (b : Side) (s : Rate) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (v z : Vec) :
    z = motion b x s v ↔
      ∀ i, value (system b s).g x * z i = act (system b s) x v i := by
  rw [funext_iff]
  exact forall_congr' fun i => by rw [motion_val, ← div_eq_inv_mul, eq_div_iff ((system b s).pos _ hx).ne', mul_comm]

theorem motion_cont {P : Type} [TopologicalSpace P] (b : Side)
    {x : P → ℝ} {s : P → Rate} (hx : Continuous x) (hs : Continuous s)
    (hv : ∀ p, x p ∈ Ioc (0:ℝ) 1) :
    Continuous (fun p => motion b (x p) (s p)) := by
  have he (r : Fin 20 → Form) :
      Continuous (fun p => value (fun l => (r l).eval (s p)) (x p)) :=
    continuous_finsetSum _ fun l _ => ((r l).cont.comp hs).mul (hx.pow _)
  apply continuous_clm_apply.mpr
  intro v
  refine continuous_pi fun i => ?_
  simp only [motion_val, act]
  exact ((he (fullG b)).inv₀ (fun p => ((system b (s p)).pos _ (hv p)).ne')).mul
    (continuous_finsetSum _ fun j _ => (he (fullA b i j)).mul continuous_const)

theorem motion_cont_on (b : Side) (s : Rate) :
    ContinuousOn (fun x => motion b x s) (Ioc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact motion_cont b continuous_subtype_val continuous_const (fun p => p.property)

theorem continue_flow (b : Side) :
    ∃ Φ : ℝ → C(Rate,Operator), (∀ s v, Φ (cut b) s v = v) ∧
      ∀ x ∈ Icc (cut b) 1, ∀ s v,
        HasDerivWithinAt (fun r => Φ r s v) (motion b x s (Φ x s v)) (Icc (cut b) 1) x := by
  refine linear_flow (cut_lt b) (motion b) ?_
  exact motion_cont b (continuous_subtype_val.comp continuous_fst) continuous_snd
    (fun p => ⟨(cut_pos b).trans_le p.1.property.1, p.1.property.2⟩)

#print axioms motion_iff
#print axioms motion_cont_on
#print axioms continue_flow
end PC3461.Evans.Pack
