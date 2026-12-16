import Mathlib

/-!
A separate check for the angular comparison in the Kerr growing-mode note.
The input is the scalar-sector system of Durkee and Reall, (B.58),
with the redundant row omitted and X = 7/5, κ = 2, m = 0, N = 1.
Put a = √24 z and b = √24 conjugate(z). Only their product is needed.
This file proves the algebra of that system, independently of the
exterior proof. The identification with the published operator is external.
-/

open Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.KerrThroat

def μ (l : ℝ) := (104:ℝ)/5 * l
def D (l : ℝ) := 16 - μ l
def G (l : ℝ) := 368/5 - μ l
def F (l : ℝ) := 464/5 - μ l
def Q (l : ℝ) := G l * D l - 4*16*(62/5)
def P (l : ℝ) := F l * Q l - 12*(1488/5)*D l

def scalarMode (a b : ℂ) (l : ℝ) : Prop :=
  ∃ u v w y z : ℂ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    F l * u + 2*b*v + 2*a*w = 0 ∧
    3*a*u + G l * v + (2/3)*b*y = 0 ∧
    3*b*u + G l * w + (2/3)*a*z = 0 ∧
    4*a*v + D l * y = 0 ∧ 4*b*w + D l * z = 0

def cubic (l : ℝ) := 2197*l^3 - 19266*l^2 + 26039*l + 5250

theorem factor (l : ℝ) : P l = -(512/125)*cubic l := by
  unfold P F Q G D μ cubic
  ring

theorem positive_blocks {l : ℝ} (hl : l ≤ 0) : 0 < D l ∧ 0 < Q l := by
  unfold Q D G μ
  constructor <;> nlinarith [sq_nonneg l]

theorem scalar_iff {a b : ℂ} (h : a*b = 1488/5) {l : ℝ} (hl : l ≤ 0) :
    scalarMode a b l ↔ cubic l = 0 := by
  obtain ⟨hd,hq⟩ := positive_blocks hl
  have hd' : (D l : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq' : (Q l : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hh : (Q l : ℂ) = (G l : ℂ)*D l - (8/3)*a*b := by
    unfold Q
    push_cast
    rw [mul_assoc (8/3),h]
    ring
  have he : (P l : ℂ) = (F l : ℂ)*Q l - 12*a*b*D l := by
    unfold P
    push_cast
    rw [mul_assoc 12 a b,h]
  rw [← show P l = 0 ↔ cubic l = 0 by rw [factor]; norm_num]
  constructor
  · rintro ⟨u,v,w,y,z,hn,h0,h1,h2,h3,h4⟩
    have hv : (Q l : ℂ)*v + 3*a*D l*u = 0 := by
      rw [hh]
      linear_combination (D l : ℂ)*h1 - 2/3*b*h3
    have hw : (Q l : ℂ)*w + 3*b*D l*u = 0 := by
      rw [hh]
      linear_combination (D l : ℂ)*h2 - 2/3*a*h4
    have hu : u ≠ 0 := by
      rintro rfl
      simp only [mul_zero,add_zero] at hv hw
      obtain rfl := (mul_eq_zero.mp hv).resolve_left hq'
      obtain rfl := (mul_eq_zero.mp hw).resolve_left hq'
      simp [hd'] at h3 h4
      simp [h3,h4] at hn
    have hp : (P l : ℂ)*u = 0 := by
      rw [he]
      linear_combination (Q l : ℂ)*h0 - 2*b*hv - 2*a*hw
    exact_mod_cast (mul_eq_zero.mp hp).resolve_right hu
  intro hp
  refine ⟨Q l,-3*a*D l,-3*b*D l,12*a^2,12*b^2,Or.inl hq',?_,?_,?_,?_,?_⟩
  · have eq : (P l : ℂ) = 0 := by exact_mod_cast hp
    rw [he] at eq
    linear_combination eq
  · rw [hh]; ring
  · rw [hh]; ring
  · ring
  · ring

def lo : ℝ := -17776567757221252317 / 10^20
def hi : ℝ := -17776567757221252316 / 10^20

theorem increase : StrictMonoOn cubic (Iic 0) := by
  intro x _ y hy hxy
  have h : x^2 ≥ y^2 := by nlinarith [show y ≤ 0 from hy]
  have g : x^3 < y^3 := by
    have hp : 0 < x^2+x*y+y^2 := by nlinarith [show y ≤ 0 from hy,sq_nonneg (x+y)]
    nlinarith [mul_pos (sub_pos.mpr hxy) hp]
  unfold cubic
  linarith

/-- One common real nonpositive eigenvalue for all phases.
The enclosures use exact integer arithmetic. -/
theorem isolated_root :
    ∃ l ∈ Ioo lo hi, -(1/4:ℝ) < l ∧ l < 0 ∧
      ∀ a b : ℂ, a*b = 1488/5 → ∀ x : ℝ, x ≤ 0 → (scalarMode a b x ↔ x = l) := by
  have hl : cubic lo < 0 := by norm_num [lo,cubic]
  have hh : 0 < cubic hi := by norm_num [hi,cubic]
  have hb : lo < hi := by norm_num [lo,hi]
  have hc : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨l,hm,he⟩ := intermediate_value_Ioo hb.le hc.continuousOn (show 0 ∈ Ioo _ _ from ⟨hl,hh⟩)
  have hn := hm.2.trans (show hi < 0 by norm_num [hi])
  refine ⟨l,hm,lt_trans (by norm_num [lo]) hm.1,hn,?_⟩
  intro a b hab x hx
  rw [scalar_iff hab hx]
  exact ⟨fun h => increase.injOn hx hn.le (h.trans he.symm),fun e => e.symm ▸ he⟩

theorem no_bf_violation {a b : ℂ} (h : a*b = 1488/5) {l : ℝ} (he : scalarMode a b l) :
    -(1/4:ℝ) < l := by
  obtain ⟨t,_,ht,_,h₁⟩ := isolated_root
  by_cases hn : l ≤ 0
  · rw [(h₁ a b h l hn).mp he]
    exact ht
  linarith

#print axioms scalar_iff
#print axioms isolated_root
#print axioms no_bf_violation
end PC3461.KerrThroat
end
