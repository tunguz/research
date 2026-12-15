import EvansReflectFrame
import EvansCutoff

/-! Pull back the physical background and metric perturbation through
the radial coordinate change before multiplying by ρ². The matching
convention supplies the minus sign on the outer jet. -/
open Set Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace PC3461.Evans.Reflect
open Symbol

theorem y_cutoff {r : ℝ} (hr : r ∈ collar) (hne : r ≠ 0) : 2 ≤ y r := by
  have h : r^2 < 1/4 := by nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)]
  unfold y
  rw [inv_pow,le_sub_iff_add_le,le_inv_comm₀ (by norm_num) (sq_pos_of_ne_zero hne)]
  norm_num
  linarith

def block (T : Fin 4 → Fin 4 → ℝ) (N : ℝ) (i j : Idx) : ℝ :=
  Fin.lastCases (Fin.lastCases N (fun _ => 0) j)
    (fun a => Fin.lastCases 0 (T a) j) i

def base (x : Coord) := block (tangential x) (normal (x 4))
def coefficient (s : Rate) (a : Amplitude) (x : Coord) :=
  block (fun i j => -stress s a x i j) 0

def jacobian (r : ℝ) (i : Idx) := if i = 4 then -2/r^3 else 1
def pull (M : Square) (r : ℝ) (i j : Idx) :=
  r^2 * jacobian r i * jacobian r j * M i j

theorem base_eq (p : Domain) (x : Coord) (hx : x ∈ strip) (hne : x 4 ≠ 0)
    (hy : p.r = y (x 4)) (hm : p.m = x 2) (i j : Idx) :
    pull (background p) (x 4) i j = base x i j := by
  unfold pull base block
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · change _ = normal (x 4)
    have ht := t_pos hx.1
    have hA : 0 < 5*p.r+26 := by have := p.hr; positivity
    have hp := p.hr
    change _ * background p 4 4 = _
    have hn (n : ℕ) : (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p
    norm_num [jacobian,Fin.last,background,met,Den.val,hn 5,hn 7,
      normal]
    rw [hy] at hA hp ⊢
    have h1 : 0 < 1+19/5*(x 4)^2 := by positivity
    field_simp
    unfold y t
    field_simp
    ring
  · rename_i j
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    change _ * background p 4 j.castSucc = 0
    rw [background,of_apply,met_symm,met_mixed]
    simp
  · rename_i i
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    change _ * background p i.castSucc 4 = 0
    rw [background,of_apply,met_mixed]
    simp
  · rename_i i j
    have hi : i.castSucc ≠ (4:Idx) := by fin_cases i <;> decide
    have hj : j.castSucc ≠ (4:Idx) := by fin_cases j <;> decide
    simp only [jacobian,ite_eq_right hi,ite_eq_right hj,mul_one,background,of_apply,
      met_tangent,hy,hm,t_eq hne,← mul_assoc,norm_eq hne,one_mul,Fin.lastCases_castSucc,
      tangential]

theorem Q_matches (s : Rate) (a : Amplitude) (p : Domain) (x : Coord)
    (hx : x ∈ strip) (hne : x 4 ≠ 0) (hy : p.r = y (x 4)) :
    Q .outer s a p = (x 4)^4 • modes s a (x 4) := by
  funext i
  rw [Q,hy]
  exact data_matches s a hx.1 hne _

theorem amplitudes_scale (μ : ℝ) (q : Fin 10 → ℝ) (c : ℝ) :
    Geometry.amplitudes μ (c • q) = c • Geometry.amplitudes μ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Geometry.amplitudes] <;> ring

theorem outer_eq (s : Rate) (a : Amplitude) (p : Domain) (x : Coord)
    (hx : x ∈ strip) (hne : x 4 ≠ 0) (hy : p.r = y (x 4)) (hm : p.m = x 2)
    (i j : Idx) :
    pull (outerMode s a (x 0) p) (x 4) i j = (x 4)^4 * coefficient s a x i j := by
  have h (i j : Idx) : outerMode s a (x 0) p i j =
      -W .outer s a (x 0) p (fun k => (top i j k).v) := rfl
  rw [pull,h,coefficient,block]
  induction j using Fin.lastCases with
  | last =>
    change _ * -W .outer s a (x 0) p (fun k => (top i 4 k).v) = _
    rw [W_radial]
    induction i using Fin.lastCases <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc,neg_zero,mul_zero]
  | cast j =>
    induction i using Fin.lastCases with
    | last =>
      have he : top (Fin.last 4) j.castSucc = top j.castSucc 4 := by
        have ho : orient 4 j.castSucc = orient j.castSucc 4 := funext (orient_symm _ _)
        change top 4 _ = _
        rw [top,top,ho]
      rw [he,W_radial]
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc,neg_zero,mul_zero]
    | cast i =>
      have hi : i.castSucc ≠ (4:Idx) := by fin_cases i <;> decide
      have hj : j.castSucc ≠ (4:Idx) := by fin_cases j <;> decide
      simp only [jacobian,ite_eq_right hi,ite_eq_right hj,mul_one,Fin.lastCases_castSucc]
      rw [W_tangent,Q_matches s a p x hx hne hy,hy,hm,t_eq hne,amplitudes_scale]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,stress,frame]
      generalize Real.exp (w s*x 0) = e
      rw [mul_neg,← mul_assoc,mul_right_comm _ e, ← mul_assoc _ (y (x 4) + 7/5),norm_eq hne]
      ring

#print axioms base_eq
#print axioms outer_eq
end PC3461.Evans.Reflect
