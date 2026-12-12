import GlobalResult

/- Complex coordinates of the homogeneous cover, with the second
coordinate conjugated to align the two Hopf phases. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace PC3461.Hopf
open Global AdSGeometry

def z (a : Space) (x : E) : ℂ × ℂ :=
  let p := (Global.point (X x) (Global.phase a x)).val
  (p.1,conj p.2)

def Dz (a : Space) (x : E) := fderiv ℝ (z a) x

def normSq (y : ℂ × ℂ) := ‖y.1‖^2 + ‖y.2‖^2

def herm (y w : ℂ × ℂ) := conj y.1*w.1 + conj y.2*w.2

def contact (y w : ℂ × ℂ) := (herm y w).im

theorem unit (a : Space) (x : E) : normSq (z a x) = 1 := by
  have e := (Global.point (X x) (Global.phase a x)).property
  simpa only [normSq,z,Complex.norm_conj] using
    (show normSq (Global.point (X x) (Global.phase a x)).val = 1 from e)

#print axioms unit
end PC3461.Hopf
end
