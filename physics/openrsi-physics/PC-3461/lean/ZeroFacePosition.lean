import ZeroFacePlane
import ZeroConeCorrect

/- The position row used by Path::corrected in zero_faces.cpp.
Here R = Q_x/√Q = −b. A dot in the first part can denote either
elapsed time or a parameter at the chosen cut. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

def GP (g a R u : ℝ) := 2*g*g*(1-g) + g*(R*a+u) - a*a
def S (g a R u v : ℝ) := 2*g*(a+R*u) + g*g*v - a*u
def X (g a R u v : ℝ) := R - (3/2) * (S g a R u v / GP g a R u)
def dGP (g a R u x y k s : ℝ) :=
  (4*g-6*g*g+R*a+u)*x + g*(k*a+R*y+s) - 2*a*y
def dS (g a R u v x y k s r : ℝ) :=
  2*x*(a+R*u+g*v) + 2*g*(y+k*u+R*s) + g*g*r - y*u - a*s
def dX (g a R u v x y k s r : ℝ) :=
  k - (3/2)*(dS g a R u v x y k s r - (S g a R u v / GP g a R u) *
    dGP g a R u x y k s) / GP g a R u

variable {G A R U V : ℝ → ℝ} {w x y k s r : ℝ}

theorem gp_deriv (dg : HasDerivAt G x w) (da : HasDerivAt A y w)
    (dR : HasDerivAt R k w) (du : HasDerivAt U s w) :
    HasDerivAt (fun p => GP (G p) (A p) (R p) (U p))
      (dGP (G w) (A w) (R w) (U w) x y k s) w := by
  have term := (((dg.const_mul 2).fun_mul dg).fun_mul (dg.const_sub 1))
  refine ((term.fun_add (dg.fun_mul ((dR.fun_mul da).fun_add du))).fun_sub
    (da.fun_mul da)).congr_deriv ?_
  unfold dGP
  ring

theorem gp_time (dg : HasDerivAt G (A w) w)
    (da : HasDerivAt A (R w*A w/2+U w) w)
    (dR : HasDerivAt R (6*G w-2-R w*R w/2) w)
    (du : HasDerivAt U (R w*U w+G w*V w) w) :
    HasDerivAt (fun p => GP (G p) (A p) (R p) (U p))
      (S (G w) (A w) (R w) (U w) (V w)) w := by
  refine (gp_deriv dg da dR du).congr_deriv ?_
  unfold dGP S
  ring

theorem s_deriv (dg : HasDerivAt G x w) (da : HasDerivAt A y w)
    (dR : HasDerivAt R k w) (du : HasDerivAt U s w) (dv : HasDerivAt V r w) :
    HasDerivAt (fun p => S (G p) (A p) (R p) (U p) (V p))
      (dS (G w) (A w) (R w) (U w) (V w) x y k s r) w := by
  have term := (dg.const_mul 2).fun_mul (da.fun_add (dR.fun_mul du))
  refine ((term.fun_add ((dg.fun_mul dg).fun_mul dv)).fun_sub (da.fun_mul du)).congr_deriv ?_
  unfold dS
  ring

theorem position_deriv (dg : HasDerivAt G x w) (da : HasDerivAt A y w)
    (dR : HasDerivAt R k w) (du : HasDerivAt U s w) (dv : HasDerivAt V r w)
    (nn : GP (G w) (A w) (R w) (U w) ≠ 0) :
    HasDerivAt (fun p => X (G p) (A p) (R p) (U p) (V p))
      (dX (G w) (A w) (R w) (U w) (V w) x y k s r) w := by
  have ratio := (s_deriv dg da dR du dv).fun_div (gp_deriv dg da dR du) nn
  refine (dR.fun_sub (ratio.const_mul (3/2))).congr_deriv ?_
  unfold dX
  field_simp

/-- Add the two log equations at K=0, where J=(log(GP))_s.
Both differential equations use the independent variable −log Q. -/
theorem position_rate {J : ℝ → ℝ} {b g : ℝ}
    (hr : R w = -b) (hb : b ≠ 0)
    (dr : HasDerivAt R ((6*g-2-R w*R w/2)/b) w)
    (dj : HasDerivAt J ((4*g-2-R w*J w/2)/b) w) :
    HasDerivAt (fun p => R p - (3/2)*J p)
      (1/b + (R w - (3/2)*J w)/2) w := by
  refine (dr.fun_sub (dj.const_mul (3/2))).congr_deriv ?_
  rw [hr]
  field_simp
  ring

/-- Differentiate the right side of the added equation in a parameter. -/
theorem sixth_row {b X₀ : ℝ → ℝ} {z ξ : ℝ}
    (db : HasDerivAt b z w) (dX₀ : HasDerivAt X₀ ξ w) (hb : b w ≠ 0) :
    HasDerivAt (fun p => 1/b p + X₀ p/2) (row₆ (1/b w) z ξ) w := by
  refine (((hasDerivAt_const w (1:ℝ)).fun_div db hb).fun_add
    (dX₀.div_const 2)).congr_deriv ?_
  unfold row₆
  field_simp
  ring

/-- The terminal position is −k_R or k_R/2 on the two limiting faces.
At fixed Q its expansion has a linear variation of order √Q once k_R
is fixed. The differentiated expansion remains an explicit input. -/
theorem fixed_position {ξ q tail : ℝ → ℝ} {L : ℝ}
    (q₀ : Tendsto q atTop (𝓝 0)) (t₀ : Tendsto tail atTop (𝓝 L))
    (endpos : x = -k ∨ x = k/2) (fixed : k = 0)
    (expansion : ∀ᶠ a in atTop, ξ a = x / q a + q a * tail a) :
    Tendsto ξ atTop (𝓝 0) := by
  have eq : x = 0 := by rcases endpos with h|h <;> linarith only [fixed,h]
  simp only [eq, zero_div, zero_add] at expansion
  exact (show Tendsto (fun a => q a * tail a) atTop (𝓝 0) by
    simpa using q₀.mul t₀).congr' (EventuallyEq.symm expansion)

#print axioms gp_deriv
#print axioms gp_time
#print axioms s_deriv
#print axioms position_deriv
#print axioms position_rate
#print axioms sixth_row
#print axioms fixed_position
end PC3461.Projection.Zero.Face
