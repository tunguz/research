import AxisVolterra
import Mathlib.Tactic.FinCases

/- Uniform bounds for the complex Volterra integrands. Each bound
   carries both sup bounds and one product-rule difference estimate. -/
open Set Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Volterra

structure Bound (d : ℝ) (x y : ℂ) (M L : ℝ) : Prop where
  left : ‖x‖ ≤ M
  right : ‖y‖ ≤ M
  change : ‖x-y‖ ≤ L*d

namespace Bound
variable {d M L N J : ℝ} {x y z w : ℂ}

theorem same (d : ℝ) (hx : ‖x‖ ≤ M) : Bound d x x M 0 :=
  ⟨hx, hx, by simp⟩

theorem add (h : Bound d x y M L) (g : Bound d z w N J) :
    Bound d (x+z) (y+w) (M+N) (L+J) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left g.left),
    (norm_add_le _ _).trans (add_le_add h.right g.right), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.change g.change)

theorem neg (h : Bound d x y M L) : Bound d (-x) (-y) M L := by
  refine ⟨by simpa using h.left, by simpa using h.right, ?_⟩
  rw [show -x - -y = -(x-y) by ring, norm_neg]
  exact h.change

theorem mul (h : Bound d x y M L) (g : Bound d z w N J) :
    Bound d (x*z) (y*w) (M*N) (L*N+M*J) := by
  have hm := (norm_nonneg _).trans h.left

  refine ⟨?_,?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul h.left g.left (norm_nonneg _) hm
  · rw [norm_mul]
    exact mul_le_mul h.right g.right (norm_nonneg _) hm
  rw [show x*z-y*w = (x-y)*z+y*(z-w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, add_mul, mul_assoc M, mul_right_comm L]
  exact add_le_add (mul_le_mul h.change g.left (norm_nonneg _) ((norm_nonneg _).trans h.change))
    (mul_le_mul h.right g.change (norm_nonneg _) hm)

theorem denom (hx : ‖x‖ ≤ M) (hm : M < 1) : 1 - x ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hx
  exact hm.not_ge hx

theorem inverse (h : Bound d x y M L) (hm : M < 1) :
    Bound d (1-x)⁻¹ (1-y)⁻¹ (1-M)⁻¹ ((1-M)⁻¹*(1-M)⁻¹*L) := by
  have hs (a : ℂ) (ha : ‖a‖ ≤ M) : ‖(1-a)⁻¹‖ ≤ (1-M)⁻¹ := by
    rw [norm_inv]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (sub_pos.mpr hm)
    have h0 := norm_sub_norm_le (1:ℂ) a
    rw [norm_one] at h0
    exact (sub_le_sub_left ha 1).trans h0
  have hx := hs x h.left
  have hy := hs y h.right
  refine ⟨hx,hy,?_⟩
  have ex := denom h.left hm
  have ey := denom h.right hm
  rw [show (1-x)⁻¹-(1-y)⁻¹ = (1-x)⁻¹*(1-y)⁻¹*(x-y) by
    field_simp
    ring, norm_mul, norm_mul, mul_assoc _ L]
  have hp := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  exact mul_le_mul hp h.change (norm_nonneg _) ((by positivity : 0 ≤ ‖(1-x)⁻¹‖*‖(1-y)⁻¹‖).trans hp)

theorem relax (h : Bound d x y M L) (hd : 0 ≤ d) (hm : M ≤ N) (hl : L ≤ J) :
    Bound d x y N J :=
  ⟨h.left.trans hm,h.right.trans hm,h.change.trans (mul_le_mul_of_nonneg_right hl hd)⟩

theorem coord {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : Fin 4) :
    Bound ‖u-v‖ (u i) (v i) 1 1 :=
  ⟨(norm_le_pi_norm _ _).trans hu, (norm_le_pi_norm _ _).trans hv,
    by rw [one_mul]; exact norm_le_pi_norm (u-v) i⟩

end Bound

def regular (g a d t Δ : ℂ) (u : E) : E :=
  let G := 2 * u 0
  let A := 10 * u 1
  let D := 80 * u 2
  let h := 4 * u 3
  let C := 6 * G + -2
  let J := (1-2*C*t)⁻¹
  ![(g+Δ*A*J)*2⁻¹, (a+Δ*(C*A+D)*J)*10⁻¹, (d+Δ*((2*C+G*h)*D)*J)*80⁻¹,
    (-10 + -(t*(5*C*h+G*(h*h))))*J*12⁻¹]

structure Jet (g a d : ℂ) : Prop where
  g0 : ‖g‖ ≤ 5/4
  a0 : ‖a‖ ≤ 7
  d0 : ‖d‖ ≤ 64

variable {g a d t Δ : ℂ} {u v : E}

theorem guard (ht : ‖t‖ ≤ 1/1024) (hu : ‖u‖ ≤ 1) :
    1 - 2 * (6 * (2 * u 0) + -2) * t ≠ 0 := by
  have h2 := Bound.same 0 (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h6 := Bound.same 0 (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have hG := h2.mul (Bound.same 0 ((norm_le_pi_norm u 0).trans hu))
  have hC := (h6.mul hG).add h2.neg
  exact Bound.denom (((h2.mul hC).mul (Bound.same 0 ht)).left) (by norm_num)

set_option maxHeartbeats 800000 in
theorem regular_bound (h : Jet g a d) (ht : ‖t‖ ≤ 1/1024) (hs : ‖Δ‖ ≤ 1/1024)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : Fin 4) :
    Bound ‖u-v‖ (regular g a d t Δ u i) (regular g a d t Δ v i) 1 (1/8) := by
  have b {x : ℂ} {m : ℝ} (h : ‖x‖ ≤ m) := Bound.same ‖u-v‖ h
  have h2 := b (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h4 := b (show ‖(4:ℂ)‖ ≤ 4 by norm_num)
  have h5 := b (show ‖(5:ℂ)‖ ≤ 5 by norm_num)
  have h6 := b (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have h10 := b (show ‖(10:ℂ)‖ ≤ 10 by norm_num)
  have h80 := b (show ‖(80:ℂ)‖ ≤ 80 by norm_num)
  have hG := h2.mul (Bound.coord hu hv 0)
  have hA := h10.mul (Bound.coord hu hv 1)
  have hD := h80.mul (Bound.coord hu hv 2)
  have hh := h4.mul (Bound.coord hu hv 3)
  have hC := (h6.mul hG).add h2.neg
  have hJ := ((h2.mul hC).mul (b ht)).inverse (by norm_num)
  have z := norm_nonneg (u-v)
  fin_cases i
  · have R := ((b h.g0).add (((b hs).mul hA).mul hJ)).mul
      (b (show ‖(2:ℂ)⁻¹‖ ≤ 1/2 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)
  · have V := (hC.mul hA).add hD
    have R := ((b h.a0).add (((b hs).mul V).mul hJ)).mul
      (b (show ‖(10:ℂ)⁻¹‖ ≤ 1/10 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)
  · have V := ((h2.mul hC).add (hG.mul hh)).mul hD
    have R := ((b h.d0).add (((b hs).mul V).mul hJ)).mul
      (b (show ‖(80:ℂ)⁻¹‖ ≤ 1/80 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)
  · have V := ((h5.mul hC).mul hh).add (hG.mul (hh.mul hh))
    have R := ((h10.neg.add ((b ht).mul V).neg).mul hJ).mul
      (b (show ‖(12:ℂ)⁻¹‖ ≤ 1/12 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)

theorem regular_rule (h : Jet g a d) : Rule (1/1024) (1/8) (regular g a d) where
  k0 := by norm_num
  k1 := by norm_num
  bounded _ _ _ ht hs hu i := (regular_bound h ht hs hu hu i).left
  lip _ _ _ _ ht hs hu hv i := (regular_bound h ht hs hu hv i).change
  cont := by
    intro X _ t Δ x ct cs cx ht _ hx i
    have hj : Continuous (fun s => (1-2*(6*(2*x s 0)+ -2)*t s)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun s => guard (ht s) (hx s))
    fin_cases i <;> simp only [regular] <;> fun_prop

theorem regular_forward (h : Jet g a d) :
    ∃! u : Ball (disk (1/1024) (by norm_num)), IntegralSolution (regular g a d) u :=
  unique _ (regular_rule h)

theorem regular_inverse (h : Jet g a d) :
    ∃! u : Ball (backward (1/1024) (by norm_num)), IntegralSolution (regular g a d) u :=
  unique _ (regular_rule h)

/-- SHOT_EXAMPLES.md. Input coordinates are G, a, divided d/2, divided e/10.
The fixed parameter m is the amplitude Gₓₓ(0). -/
def divided (g a m t Δ : ℂ) (u : E) : E :=
  let G := u 0
  let A := u 1
  let D := 2 * u 2
  let e := 10 * u 3
  let C := 6 * G + -2
  let J := (1-2*C*t)⁻¹
  ![g+Δ*A*J, a+Δ*(C*A+m*D)*J, (1+Δ*(2*C*D+G*e)*J)*2⁻¹,
    (-(10*D) + -(3*C*t*e))*J*30⁻¹]

structure Small (g a m : ℂ) : Prop where
  g0 : ‖g‖ ≤ 1/2
  a0 : ‖a‖ ≤ 1/10
  m0 : ‖m‖ ≤ 1

theorem divided_guard (ht : ‖t‖ ≤ 1/256) (hu : ‖u‖ ≤ 1) :
    1 - 2 * (6 * u 0 + -2) * t ≠ 0 := by
  have h2 := Bound.same 0 (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h6 := Bound.same 0 (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have hG := Bound.same 0 ((norm_le_pi_norm u 0).trans hu)
  have hC := (h6.mul hG).add h2.neg
  exact Bound.denom (((h2.mul hC).mul (Bound.same 0 ht)).left) (by norm_num)

variable {m : ℂ}

set_option maxHeartbeats 800000 in
theorem divided_bound (h : Small g a m) (ht : ‖t‖ ≤ 1/256) (hs : ‖Δ‖ ≤ 1/256)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : Fin 4) :
    Bound ‖u-v‖ (divided g a m t Δ u i) (divided g a m t Δ v i) 1 (9/10) := by
  have b {x : ℂ} {c : ℝ} (hx : ‖x‖ ≤ c) := Bound.same ‖u-v‖ hx
  have h1 := b (show ‖(1:ℂ)‖ ≤ 1 by norm_num)
  have h2 := b (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h3 := b (show ‖(3:ℂ)‖ ≤ 3 by norm_num)
  have h6 := b (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have h10 := b (show ‖(10:ℂ)‖ ≤ 10 by norm_num)
  have hG := Bound.coord hu hv 0
  have hA := Bound.coord hu hv 1
  have hD := h2.mul (Bound.coord hu hv 2)
  have he := h10.mul (Bound.coord hu hv 3)
  have hC := (h6.mul hG).add h2.neg
  have hJ := ((h2.mul hC).mul (b ht)).inverse (by norm_num)
  have z := norm_nonneg (u-v)
  fin_cases i
  · exact ((b h.g0).add (((b hs).mul hA).mul hJ)).relax z (by norm_num) (by norm_num)
  · have V := (hC.mul hA).add ((b h.m0).mul hD)
    exact ((b h.a0).add (((b hs).mul V).mul hJ)).relax z (by norm_num) (by norm_num)
  · have V := ((h2.mul hC).mul hD).add (hG.mul he)
    have R := (h1.add (((b hs).mul V).mul hJ)).mul
      (b (show ‖(2:ℂ)⁻¹‖ ≤ 1/2 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)
  · have V := (((h3.mul hC).mul (b ht)).mul he)
    have R := ((((h10.mul hD).neg).add V.neg).mul hJ).mul
      (b (show ‖(30:ℂ)⁻¹‖ ≤ 1/30 by norm_num))
    exact R.relax z (by norm_num) (by norm_num)

theorem divided_rule (h : Small g a m) : Rule (1/256) (9/10) (divided g a m) where
  k0 := by norm_num
  k1 := by norm_num
  bounded _ _ _ ht hs hu i := (divided_bound h ht hs hu hu i).left
  lip _ _ _ _ ht hs hu hv i := (divided_bound h ht hs hu hv i).change
  cont := by
    intro X _ t Δ x ct cs cx ht _ hx i
    have hj : Continuous (fun s => (1-2*(6*x s 0 + -2)*t s)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun s => divided_guard (ht s) (hx s))
    fin_cases i <;> simp only [divided] <;> fun_prop

theorem divided_forward (h : Small g a m) :
    ∃! u : Ball (disk (1/256) (by norm_num)), IntegralSolution (divided g a m) u :=
  unique _ (divided_rule h)

#print axioms guard
#print axioms regular_bound
#print axioms regular_rule
#print axioms regular_forward
#print axioms regular_inverse
#print axioms divided_guard
#print axioms divided_bound
#print axioms divided_rule
#print axioms divided_forward
end PC3461.Projection.Volterra
