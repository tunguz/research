import EvansCutoff

/-! The gauge covector in the coframe dτ, dψ+μdφ/2, dμ, (1−μ²)dφ, dy.
Lowering the index of the angular generator removes the apparent base
metric singularity. All five one-forms are smooth on each polar disk. -/
open Set Matrix Finset
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans.Symbol.Polar

def regularCoef (r m : ℝ) (i l : Idx) : ℝ :=
  let Y := (3*m^2-1)/2
  let X := 5*r+7
  match i.val,l.val with
  | 0,1 => (25/19) * r^2 * X⁻¹ * Y
  | 0,2 | 1,1 => r*(5*r+14) * X⁻¹ * Y
  | 1,2 => (1/25)*(125*r^2+350*r+1176) * X⁻¹ * Y
  | 2,3 | 3,4 => (3/20)*m*X
  | 4,0 => (1/4)*X*r⁻¹*(5*r+26)⁻¹ * Y
  | _,_ => 0

def regularVel (m : ℝ) (v : Coord) : Coord :=
  ![v 0, v 1 + m/2*v 3, v 2, (1-m^2)*v 3, v 4]

def smoothVel (σ : ℝ) (x v : Coord) : Coord :=
  ![v 0, v 1 - az x v / (2*(σ+lat σ x)), north σ x v, az x v, v 4]

def pushed (σ : ℝ) (x v : Coord) : Coord :=
  Fin.snoc (angular σ x v) (v 4)

theorem pushed_regular {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ disk)
    (hr : 0 < radius x) (v : Coord) :
    regularVel (lat σ x) (pushed σ x v) = smoothVel σ x v := by
  have h : 1 - lat σ x^2 = radius x := by rw [lat_sq hσ hx]; ring
  have hh := bundle hσ hx hr v 0
  simp only [zero_add] at hh
  funext i
  fin_cases i
  · rfl
  · exact hh
  · rfl
  · change (1-lat σ x^2)*(az x v/radius x) = az x v
    rw [h,mul_div_cancel₀ _ hr.ne']
  · rfl

private theorem num (n : ℕ) (p : Domain) :
    (OfNat.ofNat n : Function2).v.val p = (n:ℝ) := Scalar.val_nat n p

theorem lower_basis (p : Domain) (l : Idx) (v : Coord) :
    ∑ i, v i * ∑ k, (met i k).v.val p * (xiBasis k l).v.val p =
      ∑ i, regularVel p.m v i * regularCoef p.r p.m i l := by
  have hr := p.hr
  have hv := p.hv
  fin_cases l <;>
    norm_num [Idx,Fin.sum_univ_succ,met,xiBasis,regularVel,regularCoef,Den.val,
      num 3,num 5,num 7,num 14,num 125,num 350,num 931,num 1176] <;>
    field_simp <;> ring_nf <;> simp

theorem smoothVel_smooth {σ : ℝ} (hσ : σ^2 = 1) (v : Coord) (i : Idx) :
    ContDiffOn ℝ ∞ (fun x => smoothVel σ x v i) disk := by
  have hm := smooth_lat σ
  have hn : ContDiffOn ℝ ∞ (fun x => north σ x v) disk :=
    ContDiffOn.div (by fun_prop) hm (fun _ h => lat_ne hσ h)
  have hd : ContDiffOn ℝ ∞ (fun x => az x v / (2*(σ+lat σ x))) disk := by
    apply ContDiffOn.div
    · unfold az; fun_prop
    · fun_prop
    · exact fun _ _ => mul_ne_zero two_ne_zero (pole_ne hσ)
  have ha : ContDiffOn ℝ ∞ (fun x => az x v) disk := by unfold az; fun_prop
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const.sub hd
  · exact hn
  · exact ha
  · exact contDiffOn_const

theorem regularCoef_smooth (σ : ℝ) (i l : Idx) :
    ContDiffOn ℝ ∞ (fun x => regularCoef (x 4) (lat σ x) i l) disk := by
  have hm := smooth_lat σ
  have hr : ContDiffOn ℝ ∞ (fun x => (x 4)⁻¹) disk :=
    (contDiffOn_apply ℝ (fun _ => ℝ) 4 disk).inv (fun _ h => h.1.ne')
  have hX (k : ℝ) (hk : 0 < k) : ContDiffOn ℝ ∞ (fun x => (5*x 4+k)⁻¹) disk :=
    ContDiffOn.inv (by fun_prop) (fun _ h => by have := h.1; positivity)
  have hx := hX 7 (by norm_num)
  have hy := hX 26 (by norm_num)
  simp only [regularCoef]
  split <;> fun_prop

/-- The covector paired with the velocity of the polar coordinates. -/
def diskPairing (s : Rate) (g : Amplitude) (σ : ℝ) (x v : Coord) :=
  Real.exp (w s*x 0) * ∑ l, (∑ i, smoothVel σ x v i * regularCoef (x 4) (lat σ x) i l)
    * displacement (w s) g (x 4) l

theorem diskPairing_smooth (s : Rate) (g : Amplitude) {σ : ℝ}
    (hσ : σ^2 = 1) (v : Coord) :
    ContDiffOn ℝ ∞ (fun x => diskPairing s g σ x v) disk := by
  have hd := (displacement_smooth (w s) g).comp
    (contDiffOn_apply ℝ (fun _ => ℝ) 4 disk) (fun _ h => h.1)
  exact (contDiffOn_const.mul (contDiffOn_apply ℝ (fun _ => ℝ) 0 disk)).exp.mul
    (ContDiffOn.sum fun l _ => (ContDiffOn.sum fun i _ =>
      (smoothVel_smooth hσ v i).mul (regularCoef_smooth σ i l)).mul (contDiffOn_pi.mp hd l))

theorem pairing (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (v : Coord) :
    v ⬝ᵥ (background p *ᵥ xi V τ p) =
      Real.exp (p.w*τ) * ∑ l, (∑ i, regularVel p.m v i * regularCoef p.r p.m i l) *
        V p.r l := by
  simp only [← lower_basis,background,mulVec,dotProduct,of_apply,xi,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms lower_basis
#print axioms pushed_regular
#print axioms diskPairing_smooth
#print axioms pairing
end PC3461.Evans.Symbol.Polar
