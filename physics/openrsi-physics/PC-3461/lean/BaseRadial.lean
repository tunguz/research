import BasePolynomial
import HopfConjugate
import ConeOverlap

/- The target zero slice is connected. A nonconstant quadratic
coefficient would split its preimage into a straight line and a
disjoint hyperbola, times the compact horizon. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space}

theorem extend {F G : Spacetime q → ℝ} (ha : Twisted a) (hb : Twisted b)
    (cf : Continuous F) (cg : Continuous G)
    (eq : ∀ x ∈ common a b q w φ, F (projection a q x) = G (projection a q x)) :
    ∀ y, F y = G y := by
  have d := (ambient ha q).dense.inter_of_isOpen_left
    ((ambient hb w).dense.preimage φ.isOpenMap) (ambient ha q).isOpen
  have e : EqOn F G (projection a q '' band ∩ φ ⁻¹' (projection b w '' band)) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    exact eq x ⟨hx,hy⟩
  exact fun y => e.closure cf cg (d y)

private theorem nonsplit (u : ℝ)
    (split : ∀ y : Spacetime q, (φ y).2.1 = 0 ↔ (y.1-u)*((y.1-u)*y.2.1+2)=0) : False := by
  let := Cone.connected
  let := (orbit_surj w).connectedSpace (orbit_cont w)
  let F (x : ℝ × Horizon w) := φ.symm (x.1,0,x.2)
  let H (y : Spacetime q) := (y.1-u)*y.2.1
  have c : Continuous (H ∘ F) := by unfold F H; fun_prop
  have hit (y : Spacetime q) (hy : (y.1-u)*((y.1-u)*y.2.1+2)=0) :
      ∃ x, F x = y := by
    refine ⟨((φ y).1,(φ y).2.2),?_⟩
    unfold F
    dsimp only
    rw [← (split y).mpr hy]
    exact φ.symm_apply_apply _
  obtain ⟨x,hx⟩ := hit (u+1,-2,orbit q (initial 0)) (by dsimp; ring)
  obtain ⟨y,hy⟩ := hit (u,0,orbit q (initial 0)) (by simp)
  have mid : (-1:ℝ) ∈ Icc ((H ∘ F) x) ((H ∘ F) y) := by
    rw [Function.comp_apply,Function.comp_apply,hx,hy]
    unfold H
    constructor <;> dsimp <;> linarith
  obtain ⟨z,hz⟩ := intermediate_value_univ x y c mid
  have h0 := (split (F z)).mp (by simp [F])
  change ((F z).1-u)*(F z).2.1 = -1 at hz
  rw [hz] at h0
  have e : (F z).1-u=0 := (mul_eq_zero.mp h0).resolve_right (by norm_num)
  rw [e,zero_mul] at hz
  norm_num at hz

theorem scaling {A B C : ℝ} (disc : B^2 = 2*A*C)
    (eq : ∀ y, (φ y).2.1 = poly A B C y.1 y.2.1) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ y, (φ y).2.1 = k*y.2.1 := by
  by_cases hc : C = 0
  · have hb : B=0 := by rw [hc,mul_zero] at disc; nlinarith
    simp only [poly,hc,hb,zero_mul,zero_div,add_zero] at eq
    refine ⟨A,?_,eq⟩
    intro ha
    have e := eq (φ.symm (0,1,orbit w (initial 0)))
    simp [ha] at e
  let u := -B/C
  have fact (V R : ℝ) : poly A B C V R = C/2*((V-u)*((V-u)*R+2)) := by
    unfold poly u
    field_simp
    linear_combination -R*disc
  exfalso
  apply nonsplit (φ := φ) u
  intro y
  rw [eq,fact,mul_eq_zero]
  exact or_iff_right (div_ne_zero hc (by norm_num))

theorem radial (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ y, (φ y).2.1 = k*y.2.1 := by
  have loc := actual ha hb eq (common_connected ha hb φ).1
  obtain ⟨A,B,C,disc,formula⟩ := loc.polynomial
  apply scaling disc
  exact extend (φ := φ) ha hb (by fun_prop) (by unfold poly; fun_prop) formula

#print axioms scaling
#print axioms radial
end PC3461.Base
end
