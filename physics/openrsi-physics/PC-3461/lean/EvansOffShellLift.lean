import EvansDefect

/-! Every twice continuously differentiable choice of the ten radial
coefficients gives an off-shell jet. Its acceleration error vanishes
exactly when the jet solves the homogeneous first-order system. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set
noncomputable section
namespace PC3461.Evans.Symbol

def profileJet (Q : ℝ → Fin 10 → ℝ) (y : ℝ) : Jet :=
  Fin.append (Q y) (fun l => y * deriv (fun z => Q z l) y)

def profileError (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (y : ℝ) (l : Fin 10) : ℝ :=
  deriv (deriv (fun z => Q z l)) y -
    ((∑ t, coeff y u (Fin.natAdd 10 l) t * profileJet Q y t) -
      profileJet Q y (Fin.natAdd 10 l)) / y^2

theorem profile_offShell (u : ℝ) {Q : ℝ → Fin 10 → ℝ}
    (hQ : ContDiffOn ℝ 2 Q (Ioi 0)) :
    offShell u (profileJet Q) (profileError u Q) := by
  intro y hy i
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left l =>
    rw [radial_upper_action,Fin.append_left,add_zero]
    simp only [profileJet,Fin.append_left,Fin.append_right,mul_div_cancel_left₀ _ hy.ne']
    have h := (contDiffOn_pi.mp hQ l).differentiableOn (by norm_num)
    exact (h.differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  | right l =>
    have h : ContDiffOn ℝ 1 (deriv (fun z => Q z l)) (Ioi 0) :=
      (contDiffOn_pi.mp hQ l).deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd := ((h.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
    simp only [profileError,profileJet,Fin.append_right]
    refine ((hasDerivAt_id' y).mul hd).congr_deriv ?_
    field_simp
    ring

theorem offShell_radial_iff {u : ℝ} {J : ℝ → Jet} {E : ℝ → Fin 10 → ℝ}
    (h : offShell u J E) :
    isRadial u J ↔ ∀ y : ℝ, 0 < y → E y = 0 := by
  constructor
  · intro hJ y hy
    funext i
    have hd := (h y hy (Fin.natAdd 10 i)).unique (hJ y hy (Fin.natAdd 10 i))
    rw [Fin.append_right] at hd
    exact (mul_eq_zero.mp (add_left_cancel (hd.trans (add_zero _).symm))).resolve_left hy.ne'
  · intro he y hy i
    have hd := h y hy i
    induction i using Fin.addCases (m := 10) (n := 10) with
    | left i => rwa [Fin.append_left, add_zero] at hd
    | right i => rwa [Fin.append_right,he y hy,Pi.zero_apply,mul_zero,add_zero] at hd

/-- Only the ten arbitrary profile values occur in the metric. -/
theorem profile_field (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain)
    (i j : Idx) :
    (solution u (profileJet Q) τ p).field i j =
      Real.exp (u*τ) * driver p (Q p.r) i j := by
  simp only [solution,Response.field,Response.weigh,Matrix.of_apply]
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [top,profileJet,Fin.append_left,Fin.append_right,Function2.v_zero,
    Scalar.val_zero,zero_mul,Finset.sum_const_zero,add_zero,driver]

#print axioms profile_field
#print axioms profile_offShell
#print axioms offShell_radial_iff
end PC3461.Evans.Symbol
