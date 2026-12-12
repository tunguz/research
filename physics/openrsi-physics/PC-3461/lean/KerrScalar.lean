import KerrData

/- The affine family for negative Einstein constant, with no sign
restriction on the slope. Both endpoint tests are strict. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Kerr
open Global

structure Range (Λ c m s : ℝ) : Prop where
  ads : Λ < 0
  warp : |s| < m
  left : 0 < c+3*Λ*m-Λ*s
  right : 0 < c+3*Λ*m+Λ*s

def G (m s x : ℝ) := m+s*x
def N (Λ c m s x : ℝ) := c*(G m s x)^2+(c+2*Λ*m)*(m^2-s^2)
def P (Λ c m s x : ℝ) := N Λ c m s x / G m s x
def Q (Λ c m s x : ℝ) := (1-x^2)*(c+3*Λ*m+Λ*s*x)
def S (Λ c m s x : ℝ) := Λ*s-(2*(c+3*Λ*m)*x+3*Λ*s*x^2)
def K (Λ c m s : ℝ) := 8*m*(m^2-s^2)*(c+2*Λ*m)*((c+Λ*m)^2-Λ^2*s^2)

variable {Λ c m s x : ℝ}

theorem dG (m s x : ℝ) : HasDerivAt (G m s) s x :=
  (((hasDerivAt_id' x).const_mul s).const_add m).congr_deriv (mul_one s)

theorem dQ (Λ c m s x : ℝ) : HasDerivAt (Q Λ c m s) (S Λ c m s x) x := by
  have h := hasDerivAt_id' x
  refine (((h.fun_pow 2).const_sub 1).fun_mul
    ((h.const_mul (Λ*s)).const_add (c+3*Λ*m))).congr_deriv ?_
  unfold S
  ring

theorem acc (Λ c m s x : ℝ) : HasDerivAt (deriv (Q Λ c m s)) (-2*c-6*Λ*G m s x) x := by
  rw [show deriv (Q Λ c m s) = S Λ c m s from funext (fun y => (dQ _ _ _ _ y).deriv)]
  have h := hasDerivAt_id' x
  refine ((((h.const_mul (2*(c+3*Λ*m))).fun_add
    ((h.fun_pow 2).const_mul (3*Λ*s))).const_sub (Λ*s))).congr_deriv ?_
  unfold G
  ring

namespace Range
variable (h : Range Λ c m s)
include h

theorem pm : 0 < m := (abs_nonneg s).trans_lt h.warp
theorem pc₂ : 0 < c+2*Λ*m := by
  linarith [h.left,h.right,mul_neg_of_neg_of_pos h.ads h.pm]
theorem pc : 0 < c := by linarith [h.pc₂,mul_neg_of_neg_of_pos h.ads h.pm]
theorem pd : 0 < m^2-s^2 := by
  have p := abs_lt.mp h.warp
  nlinarith [mul_pos (sub_pos.mpr p.2) (show 0 < m+s by linarith [p.1])]
theorem pg (hx : x ∈ I) : 0 < G m s x := by
  have l := abs_lt.mp h.warp
  unfold G
  rcases le_total 0 s with e|e
  · nlinarith [hx.1,l.2]
  nlinarith [hx.2,l.1]
theorem pn (x : ℝ) : 0 < N Λ c m s x :=
  add_pos_of_nonneg_of_pos (mul_nonneg h.pc.le (sq_nonneg _)) (mul_pos h.pc₂ h.pd)
theorem pp (hx : x ∈ I) : 0 < P Λ c m s x := div_pos (h.pn _) (h.pg hx)
theorem pq (hx : x ∈ J) : 0 < Q Λ c m s x := by
  have a : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  refine mul_pos a ?_
  rcases le_total 0 (Λ*s) with e|e
  · nlinarith [h.left,hx.1]
  nlinarith [h.right,hx.2]
theorem pk : 0 < K Λ c m s := by
  unfold K
  rw [show (c+Λ*m)^2-Λ^2*s^2 = (c+Λ*m-Λ*s)*(c+Λ*m+Λ*s) by ring]
  have a := mul_neg_of_neg_of_pos h.ads h.pm
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h.pm) h.pd) h.pc₂)
    (mul_pos (by linarith [h.left]) (by linarith [h.right]))

theorem first (hx : x ∈ J) :
    HasDerivAt (fun y => Q Λ c m s y*(deriv (G m s) y/G m s y))
      (P Λ c m s x/G m s x-2*c-2*Λ*G m s x) x := by
  have hg := (h.pg (Ioo_subset_Icc_self hx)).ne'
  rw [show deriv (G m s) = fun _ => s from funext (fun y => (dG m s y).deriv)]
  refine ((dQ _ _ _ _ x).fun_mul
    ((hasDerivAt_const x s).fun_div (dG m s x) hg)).congr_deriv ?_
  unfold P
  field_simp
  unfold N Q S G
  ring

theorem second (hx : x ∈ J) :
    HasDerivAt (fun y => Q Λ c m s y*(deriv (P Λ c m s) y/P Λ c m s y))
      (K Λ c m s/(G m s x*P Λ c m s x^2)-P Λ c m s x/G m s x-2*Λ*G m s x) x := by
  have hg := (h.pg (Ioo_subset_Icc_self hx)).ne'
  have hn := (h.pn x).ne'
  have dn (x : ℝ) : HasDerivAt (N Λ c m s) (2*c*s*G m s x) x := by
    refine ((((dG m s x).fun_pow 2).const_mul c).add_const ((c+2*Λ*m)*(m^2-s^2))).congr_deriv ?_
    ring
  have d := ((dQ Λ c m s x).fun_mul
    (((dG m s x).const_mul (2*c*s)).fun_div (dn x) hn)).fun_sub (h.first hx)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold P
    field_simp
    unfold N Q S K G
    ring
  filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
  have gy := (h.pg (Ioo_subset_Icc_self hy)).ne'
  have ny := (h.pn y).ne'
  rw [show deriv (P Λ c m s) y = _ from ((dn y).fun_div (dG m s y) gy).deriv,
    (dG _ _ _).deriv,P]
  field_simp

theorem system : Negative.System Λ c (K Λ c m s) (-1) 1 (G m s) (P Λ c m s) (Q Λ c m s) := by
  have a : ContDiffOn ℝ ∞ (G m s) I := by unfold G; fun_prop
  have b : ContDiffOn ℝ ∞ (N Λ c m s) I := by unfold N G; fun_prop
  have l : (-1:ℝ) < 1 := by norm_num
  refine ⟨l,a,b.div a (fun _ hx => (h.pg hx).ne'),by unfold Q; fun_prop,
    fun _ hx => h.pg hx,fun _ hx => h.pp hx,fun _ hx => h.pq hx,by norm_num [Q],
    by norm_num [Q],?_,?_,fun _ _ => acc _ _ _ _ _,fun _ hx => h.first hx,fun _ hx => h.second hx⟩
  · rw [(dQ _ _ _ _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc l _ (by norm_num)),S]
    linarith [h.left]
  rw [(dQ _ _ _ _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc l _ (by norm_num)),S]
  linarith [h.right]

#print axioms pk
#print axioms first
#print axioms second
#print axioms system
end Range
end PC3461.Kerr
end
