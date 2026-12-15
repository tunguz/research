import EvansCutoffLie
import EvansJoinedSmooth

/-! Smoothness of the global representative on the open five-dimensional
chart, including the junction and both endpoints of the transition. -/
open Set Matrix Finset
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Symbol

theorem cutDisplacement_smooth (s : Rate) (g : Amplitude) :
    ContDiffOn ℝ ∞ (cutDisplacement (displacement (w s) g)) (Ioi 0) :=
  cutoff_smooth.contDiffOn.smul (displacement_smooth _ _)

private theorem basis_smooth (s : Rate) (i l : Idx) :
    ContDiffOn ℝ ∞ (fun x => (xiBasis i l).v.val (chartPoint s x)) chartInterior := by
  have hr := chart_r s
  have hm := chart_m s
  have h3 (p : Domain) : (Function2.v 3).val p = 3 := by
    rw [Function2.v_nat 3, Scalar.val_nat 3]; norm_num
  simp only [xiBasis]
  split <;> simp [h3] <;> fun_prop

theorem extraCoef_smooth (s : Rate) (i j l : Idx) :
    ContDiffOn ℝ ∞ (fun x => (extraCoef i j l).v.val (chartPoint s x)) chartInterior := by
  simp only [extraCoef_val]
  exact ContDiffOn.sum fun k _ =>
    ((background_smooth s k j).mul (contDiffOn_const.mul (basis_smooth s k l))).add
      ((background_smooth s i k).mul (contDiffOn_const.mul (basis_smooth s k l)))

theorem moved_smooth (u : ℝ) (g : Amplitude) (t : Fin 20) :
    ContDiffOn ℝ ∞ (fun y => (G y u *ᵥ displacement u g y) t) (Ioi 0) :=
  ContDiffOn.sum (s := Finset.univ) fun i _ => (radial_fraction_smooth u (disp t i)).mul
    (contDiffOn_pi.mp (displacement_smooth u g) i)

theorem cutoff_expansion (s : Rate) (a b g : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) (i j : Idx) :
    cutoffField s a b g τ p i j = joinedField s a b g τ p i j +
      (cutoff p.r * (Real.exp (w s * τ) *
        ∑ t, (top i j t).v.val p * (G p.r (w s) *ᵥ displacement (w s) g p.r) t) +
      deriv cutoff p.r * (Real.exp (w s * τ) *
        ∑ l, (extraCoef i j l).v.val p * displacement (w s) g p.r l)) := by
  have hd : ∀ i, HasDerivAt (fun y => displacement (w s) g y i)
      ((L p.r p.w *ᵥ displacement (w s) g p.r) i / p.r) p.r := by
    rw [hw]; exact displacement_deriv (w s) g p.hr
  rw [cutoffField,of_apply,cutoff_lie s g τ p hw,lie_eq _ τ p hd,hw]

theorem cutoffField_smooth {s : Rate} {a b g : Amplitude}
    (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
    (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => cutoffField s a b g (x 0) (chartPoint s x) i j)
      chartInterior := by
  have hr : MapsTo (fun x => (chartPoint s x).r) chartInterior (Ioi 0) :=
    fun x _ => (chartPoint s x).hr
  have hD := (displacement_smooth (w s) g).comp (chart_r s) hr
  have hC := cutoff_smooth.comp_contDiffOn (chart_r s)
  have hC' := (contDiff_infty_iff_deriv.mp cutoff_smooth).2.comp_contDiffOn (chart_r s)
  have he : ContDiffOn ℝ ∞ (fun x => Real.exp (w s * x 0)) chartInterior :=
    (contDiffOn_const.mul (contDiffOn_apply ℝ (fun _ => ℝ) 0 chartInterior)).exp
  refine ((joinedField_smooth hmatch i j).add
    ((hC.mul (he.mul (ContDiffOn.sum (s := Finset.univ) (fun t _ =>
      (top_smooth s i j t).mul ((moved_smooth (w s) g t).comp (chart_r s) hr))))).add
    (hC'.mul (he.mul (ContDiffOn.sum (s := Finset.univ) (fun l _ =>
      (extraCoef_smooth s i j l).mul (contDiffOn_pi.mp hD l))))))).congr ?_
  intro x hx
  exact cutoff_expansion s a b g (x 0) (chartPoint s x) (chartPoint_eq s hx).2.2 i j

#print axioms cutDisplacement_smooth
#print axioms cutoff_expansion
#print axioms cutoffField_smooth
end PC3461.Evans.Symbol
