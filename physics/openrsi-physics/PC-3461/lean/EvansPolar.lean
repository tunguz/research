import EvansPolarDisk

/-! Identification on the punctured disk. The angular differential
dφ = (X dY − Y dX)/(X² + Y²) appears only away from the center. -/
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol.Polar

def angular (σ : ℝ) (x v : Coord) : Fin 4 → ℝ :=
  ![v 0,v 1-σ/2*(az x v/radius x),north σ x v,az x v/radius x]

variable {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ disk) (hr : 0 < radius x)

include hσ hx hr

theorem base_round (v : Coord) :
    north σ x v ^ 2 / radius x + radius x * (az x v / radius x)^2 =
      v 2 ^ 2 + v 3 ^ 2 + north σ x v ^ 2 := by
  have hh : (1 - radius x) * north σ x v^2 = (x 2*v 2 + x 3*v 3)^2 := by
    rw [← lat_sq hσ hx,north]
    have := lat_ne hσ hx
    field_simp
  have hp : (x 2*v 2 + x 3*v 3)^2 + az x v ^ 2 = radius x*(v 2^2+v 3^2) := by
    unfold az radius
    ring
  field_simp
  linear_combination hh + hp

theorem bundle (v : Coord) (a : ℝ) :
    a + (v 1-σ/2*(az x v/radius x)) + lat σ x/2*(az x v/radius x) =
      a + v 1 - az x v/(2*(σ+lat σ x)) := by
  have hp := pole_ne (x := x) hσ
  have h : (lat σ x - σ)*(σ+lat σ x) = -radius x := by
    nlinarith [lat_sq hσ hx]
  field_simp
  linear_combination az x v * h

def point (u : ℝ) (hu : 0 < u) : Domain where
  r := x 4
  m := lat σ x
  w := u
  hr := hx.1
  hw := hu
  hm := by
    have := lat_sq hσ hx
    constructor <;> nlinarith

theorem axis_agrees (u : ℝ) (hu : 0 < u) (Q : ℝ → Fin 10 → ℝ) (v : Coord) :
    let p := point hσ hx hr u hu
    diskField u Q σ x v =
      angular σ x v ⬝ᵥ (spatial (harmonicField u Q (x 0) p) *ᵥ angular σ x v) := by
  intro p
  have h : 1 - lat σ x^2 = radius x := by rw [lat_sq hσ hx]; ring
  rw [moving]
  simp only [p,point,diskField,scale,angular,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,h]
  rw [base_round hσ hx hr,bundle hσ hx hr,mul_div_cancel₀ _ hr.ne']

#print axioms base_round
#print axioms bundle
#print axioms axis_agrees
end PC3461.Evans.Symbol.Polar
