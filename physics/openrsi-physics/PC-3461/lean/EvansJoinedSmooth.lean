import EvansJoinedEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Joint smoothness in all five coordinates of the open chart.
The components on the two phase directions are independent of the
corresponding angular coordinates. The interval y > 0 includes y = 1. -/
open Set Matrix Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Symbol

def chartInterior : Set (Idx → ℝ) := {x | 0 < x 4 ∧ x 2 ∈ Ioo (-1:ℝ) 1}

theorem chart_open : IsOpen chartInterior := by
  exact (isOpen_lt continuous_const (continuous_apply (4 : Idx))).inter
    (isOpen_Ioo.preimage (continuous_apply (2 : Idx)))

def chartPoint (s : Rate) (x : Idx → ℝ) : Domain := by
  classical
  have hw : 0 < w s := by linarith [(Arb.w_bounds s).1]
  exact if h : x ∈ chartInterior then ⟨⟨x 4,w s,x 2⟩,h.1,hw,h.2⟩
    else ⟨⟨1,w s,0⟩,by norm_num,hw,by constructor <;> norm_num⟩

theorem chartPoint_eq (s : Rate) {x : Idx → ℝ} (hx : x ∈ chartInterior) :
    (chartPoint s x).r = x 4 ∧ (chartPoint s x).m = x 2 ∧ (chartPoint s x).w = w s := by
  simp [chartPoint,hx]

theorem chart_r (s : Rate) : ContDiffOn ℝ ∞ (fun x => (chartPoint s x).r) chartInterior :=
  (contDiffOn_apply ℝ (fun _ => ℝ) 4 chartInterior).congr
    (fun _ hx => (chartPoint_eq s hx).1)

theorem chart_m (s : Rate) : ContDiffOn ℝ ∞ (fun x => (chartPoint s x).m) chartInterior :=
  (contDiffOn_apply ℝ (fun _ => ℝ) 2 chartInterior).congr
    (fun _ hx => (chartPoint_eq s hx).2.1)

theorem chart_inv (s : Rate) (d : Den) :
    ContDiffOn ℝ ∞ (fun x => (d.val (chartPoint s x))⁻¹) chartInterior := by
  have hr := chart_r s
  have hm := chart_m s
  have hw : ContDiffOn ℝ ∞ (fun x => (chartPoint s x).w) chartInterior :=
    contDiffOn_const.congr (fun _ hx => (chartPoint_eq s hx).2.2)
  apply ContDiffOn.inv _ (fun _ _ => (d.pos _).ne')
  unfold Den.val
  fun_prop

private theorem smooth_nat (n : ℕ) (p : Domain) :
    (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p

theorem background_smooth (s : Rate) (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => background (chartPoint s x) i j) chartInterior := by
  have hr := chart_r s
  have hm := chart_m s
  have hi := chart_inv s
  simp only [background,Matrix.of_apply,met]
  split <;> simp [-inv_pow,smooth_nat 5,smooth_nat 7,smooth_nat 14,smooth_nat 125,smooth_nat 350,
    smooth_nat 931,smooth_nat 1176] <;> fun_prop

theorem orient_smooth (s : Rate) (i j : Idx) (a : Fin 10) :
    ContDiffOn ℝ ∞ (fun x => (orient i j a).v.val (chartPoint s x)) chartInterior := by
  have hr := chart_r s
  have hm := chart_m s
  have hi := chart_inv s
  simp only [orient]
  split <;> simp [-inv_pow,smooth_nat 2,smooth_nat 3,smooth_nat 5,smooth_nat 14,smooth_nat 25]
    <;> fun_prop

theorem top_smooth (s : Rate) (i j : Idx) (a : Dir) :
    ContDiffOn ℝ ∞ (fun x => (top i j a).v.val (chartPoint s x)) chartInterior := by
  induction a using Fin.addCases (m := 10) (n := 10) with
  | left l =>
    simp only [top,Fin.append_left]
    exact orient_smooth s i j l
  | right l =>
    simp only [top,Fin.append_right,Function2.v_zero,Scalar.val_zero]
    exact contDiffOn_const

theorem joinedField_smooth {s : Rate} {a b g : Amplitude}
    (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
    (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => joinedField s a b g (x 0) (chartPoint s x) i j) chartInterior := by
  have hj := (joinedJet_smooth hmatch).comp (chart_r s) (fun x _ => (chartPoint s x).hr)
  simp only [joinedField,radialField,solution,Response.field,Matrix.of_apply,Response.weigh]
  exact (contDiffOn_const.mul (contDiffOn_apply ℝ (fun _ => ℝ) 0 chartInterior)).exp.mul
    (ContDiffOn.sum fun t _ => (top_smooth s i j t).mul (contDiffOn_pi.mp hj t))

#print axioms chart_open
#print axioms background_smooth
#print axioms orient_smooth
#print axioms joinedField_smooth
end PC3461.Evans.Symbol
