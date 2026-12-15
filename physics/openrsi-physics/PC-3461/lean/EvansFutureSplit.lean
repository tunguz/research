import EvansFutureColumn

/-! The singular ODE gives a smooth factor of y on the complement
of the horizon projection. Applying the first-order cancellation to
that identity gives the second factor in its time-time entry. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Finset
open scoped ContDiff
noncomputable section
namespace PC3461.Evans.Future.Radial
open Horizon

theorem series (s : Rate) (y : ℝ) :
    poly (Arb.C .inner s) (n*y) = Arb.C .inner s 0 + (n*y) • tail s y := by
  rw [tail,poly,Fin.sum_univ_succ,poly,Finset.smul_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ',mul_smul]

theorem equation (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ inside) :
    K (k s) (X s j y) = y • ((factor s y * radius) • M₁ (k s) (X s j y) + y • B s j y) := by
  let Z := scale weights
  let q := Pack.unflatten (Y s j y)
  have hg : Z (generator .inner s q) = K (k s) (X s j y) := scale_inv _
  have hc : Z (Arb.C .inner s 0 q) = radius • M₁ (k s) (X s j y) := by
    rw [Arb.C_zero,_root_.smul_apply,map_smul]
    exact congrArg (radius • ·) (scale_inv _)
  have h := congrArg Z (raw_equation s j hy)
  rw [series, _root_.add_apply,_root_.smul_apply,
    map_smul,map_add,map_neg,map_smul,map_add,map_smul,hc,hg] at h
  change y^2 • D s j y = -K (k s) (X s j y) +
    (factor s y * y) • (radius • M₁ (k s) (X s j y) + (n*y) • Z (tail s y q)) at h
  rw [show B s j y = (factor s y * n) • Z (tail s y q) - D s j y from rfl]
  rw [eq_neg_add_iff_add_eq] at h
  rw [eq_sub_of_add_eq h]
  module

def S (s : Rate) (j : Fin 5) (y : ℝ) :=
  W (k s) ((factor s y * radius) • M₁ (k s) (X s j y) + y • B s j y)

def T (s : Rate) (j : Fin 5) (y : ℝ) :=
  W (k s) ((factor s y * radius) • M₁ (k s) (S s j y) + B s j y)

theorem smooth_s (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (S s j) strip :=
  (cl (W (k s))).contDiff.comp_contDiffOn
    ((((smooth_factor s).mul contDiffOn_const).smul
      ((cl (M₁ (k s))).contDiff.comp_contDiffOn (smooth_x s j))).add
        (contDiffOn_id.smul (smooth_b s j)))

theorem smooth_t (s : Rate) (j : Fin 5) : ContDiffOn ℝ ∞ (T s j) strip :=
  (cl (W (k s))).contDiff.comp_contDiffOn
    ((((smooth_factor s).mul contDiffOn_const).smul
      ((cl (M₁ (k s))).contDiff.comp_contDiffOn (smooth_s s j))).add (smooth_b s j))

theorem split_column (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ inside) :
    X s j y = P (X s j y) + y • S s j y := by
  have h := W_K (k_pos s).ne' (X s j y)
  rw [equation s j hy,map_smul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

theorem split_time (s : Rate) (j : Fin 5) {y : ℝ} (hy : y ∈ inside) :
    (S s j y).1 0 = y * (T s j y).1 0 := by
  conv_lhs => rw [S,split_column s j hy]
  simp only [T,map_add,map_smul,Prod.fst_add,Prod.smul_fst,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,W_M_P]
  ring

#print axioms equation
#print axioms split_column
#print axioms split_time
end PC3461.Evans.Future.Radial
