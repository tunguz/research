import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- The two-mode test of ONE_ATTACHMENT.md §4. The basis integrals,
variational inequality and maximal-function bounds remain analytic inputs.
Everything after these scalar estimates uses exact real inequalities. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.One

def budget : ℝ := 175/1000
def q : ℝ := 21/26
def a : ℝ := (467/1000)*budget

variable {h x y r s t B n : ℝ}

/-- n is the centered norm, (x,y) are the normalized mode-test
coefficients, (r,s,t) the linear perturbation and B the square term. -/
structure Test (h n x y r s t B : ℝ) : Prop where
  mean : q*h ≤ 1
  unit : x^2+y^2 = 1
  row33 : r^2 ≤ (2602684/72501)*n^2
  row34 : s^2 ≤ (649544/24167)*n^2
  row44 : t^2 ≤ (23198756/410839)*n^2
  test : 14*h ≤ -8*(1-q*h)*x^2 + r*x^2 + 2*s*x*y + t*y^2 + B
  coarse : B ≤ 9*(q*(283/100)*budget+a)*(246/100)
  refined : (1-q*h-a)*B ≤ 9*a^2
  square : 0 ≤ B

/-- Schur complement with no square-root approximation. -/
theorem matrix {u v w L : ℝ} (unit : x^2+y^2=1) (hp : 0 < L-u)
    (det : v^2 ≤ (L-u)*(L-w)) :
    u*x^2 + 2*v*x*y + w*y^2 ≤ L := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right det (sq_nonneg y),
    sq_nonneg ((L-u)*x-v*y), congrArg (fun z : ℝ => (L-u)*L*z) unit]

private theorem bound {u C d : ℝ} (hs : u^2 ≤ C*n^2) (hn : n^2 ≤ budget^2)
    (hd : 0 ≤ d) (hcd : C ≤ d^2) : |u| ≤ d*budget := by
  apply (sq_le_sq₀ (abs_nonneg u) (mul_nonneg hd (by norm_num [budget]))).mp
  rw [sq_abs,mul_pow]
  exact hs.trans (mul_le_mul hcd hn (sq_nonneg _) (sq_nonneg _))

variable (H : Test h n x y r s t B)
include H

theorem entries (hn : n^2 ≤ budget^2) :
    |r| ≤ 6*budget ∧ |s| ≤ 519/100*budget ∧ |t| ≤ 752/100*budget := by
  exact ⟨bound H.row33 hn (by norm_num) (by norm_num),
    bound H.row34 hn (by norm_num) (by norm_num),
    bound H.row44 hn (by norm_num) (by norm_num)⟩

def upper (b : ℝ) : ℝ := 6*budget - 8*(1-q*b)

/-- Any rational bound passing the two principal minor tests gives an update. -/
theorem estimate (hn : n^2 ≤ budget^2) {b L : ℝ} (hb : h ≤ b)
    (hp : 0 < L-upper b)
    (det : (519/100*budget)^2 ≤ (L-upper b)*(L-752/100*budget)) :
    14*h ≤ L+B := by
  obtain ⟨hr,hs,ht⟩ := entries H hn
  have cross : s*x*y ≤ (519/100*budget)*|x| * |y| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num [q] : 0 ≤ q)) (sq_nonneg x)
  have e := matrix (x := |x|) (y := |y|) (by simpa only [sq_abs] using H.unit) hp det
  rw [sq_abs,sq_abs] at e
  unfold upper at e
  linarith only [H.test,e,hh,cross,mul_le_mul_of_nonneg_right (le_abs_self r |>.trans hr)
    (sq_nonneg x), mul_le_mul_of_nonneg_right (le_abs_self t |>.trans ht) (sq_nonneg y)]

private theorem step (hn : n^2 ≤ budget^2) {b L u : ℝ} (hb : h ≤ b)
    (hp : 0 < L-upper b)
    (det : (519/100*budget)^2 ≤ (L-upper b)*(L-752/100*budget))
    (hden : 0 < 1-q*b-a) (hu : L+9*a^2/(1-q*b-a) < 14*u) : h < u := by
  have e : B ≤ 9*a^2/(1-q*b-a) := by
    apply (le_div_iff₀ hden).mpr
    have hq := mul_le_mul_of_nonneg_left hb (by norm_num [q] : 0 ≤ q)
    linarith only [H.refined, mul_le_mul_of_nonneg_right hq H.square]
  linarith only [estimate H hn hb hp det,hu,e]

/-- Four explicit passes, using a global square bound only on the first. -/
theorem meanBarrier (hn : n^2 ≤ budget^2) : h < 107/1000 := by
  have h₀ : h ≤ 26/21 := by
    have m := H.mean
    unfold q at m
    linarith only [m]
  have h₁ : h < 913/1000 := by
    have e := estimate H hn (L := 2101/1000) h₀
      (by norm_num [q,budget,upper]) (by norm_num [q,budget,upper])
    have c := H.coarse
    unfold a q budget at c
    linarith only [e,c]
  have h₂ : h < 14/100 := by
    apply step H hn (L := 1625/1000) h₁.le <;> norm_num [a,q,budget,upper]
  have h₃ : h < 108/1000 := by
    apply step H hn (L := 1427/1000) h₂.le <;> norm_num [a,q,budget,upper]
  apply step H hn (L := 1424/1000) h₃.le <;> norm_num [a,q,budget,upper]

#print axioms matrix
#print axioms entries
#print axioms estimate
#print axioms meanBarrier
end PC3461.Projection.One
