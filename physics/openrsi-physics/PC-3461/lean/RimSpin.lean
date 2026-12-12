import RimRadii

/- Orientations of the two collapsing circles may differ from the
normal frames. The resulting Cartesian maps use z or its conjugate. -/
open Set Filter Topology
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Bridge.Rim
open LensTorus Orbit

def bearing (z : ℂ) := Classical.choose (Action.polar z)
def orient (rev : Bool) (z : ℂ) := if rev then conj z else z
def twirl (l rev : Bool) (z : ℂ) : Torus :=
  arrange l (if rev then -bearing z else bearing z) 0
def rodAt (l : Bool) (P Q : Rod) : Rod := if l then P else Q

theorem bearing_spec (z : ℂ) : ((bearing z).toCircle : ℂ)*↑‖z‖=z :=
  (Classical.choose_spec (Action.polar z)).symm

theorem orient_smooth (rev : Bool) : ContDiff ℝ ∞ (orient rev) := by
  cases rev
  · exact contDiff_id
  exact Complex.conjCLE.contDiff

theorem rotate_formula (l rev : Bool) (z : ℂ) (x y : ℝ) :
    rotate (twirl l rev z) (arrange l (↑(‖z‖*x):ℂ) (y:ℂ)) =
      arrange l (orient rev z * (x:ℂ)) (y:ℂ) := by
  have hc := congrArg (fun w : ℂ => conj w) (bearing_spec z)
  simp only [map_mul,Complex.conj_ofReal] at hc
  cases l <;> cases rev <;>
    simp only [twirl,arrange,rotate,orient,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,
      Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_mul,← mul_assoc,bearing_spec,hc] <;> simp

theorem turns_flip {l : Bool} {P Q r : Rod} (sg : rodAt l P Q=r ∨ rodAt l P Q= -r) :
    ∃ rev, ∀ z, turns P Q (twirl l rev z) = circle r (bearing z) := by
  cases l <;> simp only [rodAt,Bool.false_eq_true,ite_true,ite_false] at sg <;>
    rcases sg with e|e
  · exact ⟨false,fun z => by simp [e,turns,twirl,arrange,circle]⟩
  · exact ⟨true,fun z => by simp [e,turns,twirl,arrange,circle]⟩
  · exact ⟨false,fun z => by simp [e,turns,twirl,arrange,circle]⟩
  · exact ⟨true,fun z => by simp [e,turns,twirl,arrange,circle]⟩

#print axioms rotate_formula
#print axioms turns_flip
end PC3461.Bridge.Rim
end
