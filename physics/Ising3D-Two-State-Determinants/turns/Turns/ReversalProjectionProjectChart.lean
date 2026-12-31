import Turns.ReversalProjectionProjectRing

/-! # The transformed finite determinant in independent phase variables

The formal variable of the target ring is ρ. The active phase and its
inverse are kept independent until the final marked quotient is taken.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries Tensor
open scoped LaurentPolynomial PowerSeries

variable {K R : Type*} [CommRing K] [CommRing R]
    (φ : K →+* R) (x : Rˣ) (z : Fin 16 → R⟦X⟧)

theorem project_nat (n : ℕ) : project φ x z (n:Jet.Ring K) = (n:R⟦X⟧) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,map_zero]
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ,map_add,ih,project_one]

theorem project_two : project φ x z 2 = 2 := by simpa using project_nat φ x z 2

theorem project_pow {f : Jet.Ring K} (h : Good f) (n : ℕ) :
    project φ x z (f^n) = (project φ x z f)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,project_one]
  | succ n ih => rw [pow_succ,pow_succ,project_mul φ x z (h.pow n) h,ih]

theorem project_geom {f : Jet.Ring K} (h : Good f) (n : ℕ) :
    project φ x z (geom f n) = geom (project φ x z f) n := by
  simp only [geom,map_sum,project_pow _ _ _ h]

variable (D e V B q h : R) (W U Ui : Fin 3 → R)

def chart : Fin 16 → R⟦X⟧ :=
  ![(C D-8*(X*C e))*C h,C e,C V-2*C B+4*(X*C e),C B,C q,1,C (x⁻¹).val,
    C (W 0),C (W 1),C (W 2),C (U 0),C (U 1),C (U 2),C (Ui 0),C (Ui 1),C (Ui 2)]

def second : State R⟦X⟧ :=
  let E := X*C e
  let A := C D-8*E
  let F := C V-2*C B+4*E
  ⟨X,X^2*C (x⁻¹).val,X*A*C h,E,C q,C B,X*F-2*C q,X*C (x⁻¹).val,
    C x.val,A*C x.val,C e*C x.val,F*C x.val⟩

def scale : R⟦X⟧ := -(C x.val) * ((units x)⁻¹).val

def phase (m N : ℕ) (j : Fin 3) : Site R⟦X⟧ :=
  let a := X^2*C (x⁻¹).val
  if j.val < m then
    ⟨true,1+a-C (U j),0,C (Ui j),scale x * geom (scale x * C (U j)) N⟩
  else
    let w := C (W j) * (X*C (x⁻¹).val)
    ⟨false,w,C (W j),geom (w-a) N,0⟩

theorem project_state (hh : 2*h = 1) :
    state φ x (chart x D e V B q h W U Ui) (data K) = second x D e V B q h := by
  let w := chart x D e V B q h W U Ui
  have h₁ (i : Fin 16) (hi : wd (Finsupp.single i 1) = 1) :=
    project_Y φ x w i hi
  have h₂ : 2*C h = (1:R⟦X⟧) := by rw [← map_ofNat C 2,← map_mul,hh,map_one]
  change state φ x w _ = _
  simp only [state,data,second,project_mul _ _ _ (Good.var _)
    (Good.var _),map_sub,project_mul _ _ _ Good.two (Good.var _),project_two]
  rw [project_mul φ x w Good.two (Good.yx 0 (by simp [wd])),
    h₁ 0 (by simp [wd]),h₁ 1 (by simp [wd]),h₁ 2 (by simp [wd]),h₁ 5 (by simp [wd])]
  simp [project_two,project_X,wd,w,chart]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | ring1 | linear_combination (C x.val*(C D-8*(X*C e)))*h₂

theorem project_phase (m N : ℕ) (j : Fin 3) :
    site φ x (chart x D e V B q h W U Ui) (axis K m N j) =
      phase x W U Ui m N j := by
  let z := chart x D e V B q h W U Ui
  have hw : project φ x z (MvPolynomial.X (wi j)) = C (W j) := by
    rw [project_X]; fin_cases j <;> simp [wd,wi,z,chart]
  have hv : project φ x z (MvPolynomial.X (vi j)) = C (U j) := by
    rw [project_X]; fin_cases j <;> simp [wd,vi,z,chart]
  have hi : project φ x z (MvPolynomial.X (zi j)) = C (Ui j) := by
    rw [project_X]; fin_cases j <;> simp [wd,zi,z,chart]
  have ha : project φ x z (data K).a = X^2*C (x⁻¹).val := by
    change project φ x z (MvPolynomial.X 5 * MvPolynomial.X 6) = _
    rw [project_mul φ x z (Good.var _) (Good.var _)]
    simp [project_X,wd,chart,z]
    ring
  have ht : project φ x z (MvPolynomial.X 6) = X * C (x⁻¹).val := by
    simp [project_X,wd,z,chart]
  have hr : Good (ratio K) := Good.yt.neg
  have hW : Good (MvPolynomial.X (wi j) * MvPolynomial.X 6 : Jet.Ring K) :=
    (Good.var _).mul (Good.var _)
  change site φ x z _ = _
  rw [axis,phase]
  split
  · simp only [site,map_sub,map_add,project_one,ha,hv,hi,map_zero,
      project_mul _ _ _ hr ((hr.mul (Good.var _)).geom N),
      project_geom _ _ _ (hr.mul (Good.var _)),project_mul _ _ _ hr (Good.var _),
      project_ratio,scale]
  · simp only [site,map_zero,hw,project_geom _ _ _ (hW.sub ready.a),map_sub,
      project_mul _ _ _ (Good.var _) (Good.var _),ht,ha]

theorem project_adjusted (hh : 2*h = 1) (m N : ℕ) :
    project φ x (chart x D e V B q h W U Ui) (adjusted K m N) =
      Adjust.det (second x D e V B q h) (phase x W U Ui m N 0)
        (phase x W U Ui m N 1) (phase x W U Ui m N 2) := by
  rw [adjusted]
  dsimp only
  rw [project_det _ _ _ ready (axial _ _ _) (axial _ _ _) (axial _ _ _),
    project_state _ _ _ _ _ _ _ _ _ _ _ hh,project_phase,project_phase,project_phase]

end Turns.Reversal.Straight.Infinity.Jet.Transform
