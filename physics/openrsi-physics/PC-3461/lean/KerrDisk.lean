import KerrMoments

/- Identify the angular combinations directly on a transverse disk
and its surviving circle. Signs come from the two actual physical
azimuths of the black hole. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry

structure Signs (p : Horizon) where
  l : ℝ
  h : ℝ
  hl : l^2=1
  hh : h^2=1
  left : p.basis (p.frame.rod 1) = l • Horizon.e₀₁
  right : p.basis (p.frame.rod (-1)) = h • Horizon.e₁₀

theorem signs (p : Horizon) : Nonempty (Signs p) := by
  obtain ⟨l,h,hl,hh,e,f,_⟩ := p.periods
  exact ⟨l,h,hl,hh,e,f⟩

namespace Signs
open Disk
variable {p : Horizon} (d : Signs p) {s : ℝ} {b : Base}

def W (s : ℝ) (b : Base) (w : Vel) : Plane :=
  if s=1 then ![d.h*(2-t b)*w.2.2/2,d.l*j b w/2]
  else ![d.h*j b w/2,d.l*(2-t b)*w.2.2/2]
def circle (b : Base) (w : Vel) := (Disk.r b w)^2/(2*(2-t b))+(2-t b)*w.2.2^2/2
def N (s : ℝ) (b : Base) (w : Vel) : Plane :=
  if s=1 then ![circle b w,norm2 w/2] else ![norm2 w/2,circle b w]

def azimuth (p : Horizon) (s : ℝ) (b : Base) (w : Vel) :=
  p.basis (p.frame.angles.symm (axisVel p.frame.space s b w))

theorem coordinates (hs : s^2=1) (b : Base) (w : Vel) :
    azimuth p s b w =
    if s=1 then ![w.2.2*d.h,angle b w*d.l] else ![angle b w*d.h,w.2.2*d.l] := by
  have e : azimuth p s b w =
      angle b w • p.basis (p.frame.rod s) + w.2.2 • p.basis (p.frame.rod (-s)) := by
    simp only [azimuth,axisVel,map_add,map_smul,Norm.Frame.rod]
  rw [e]
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · rw [ite_eq_left rfl,d.left,d.right]
    ext i
    fin_cases i <;> simp [Horizon.e₀₁,Horizon.e₁₀]
  rw [ite_eq_right (by norm_num : (-1:ℝ)≠1),neg_neg,d.left,d.right]
  ext i
  fin_cases i <;> simp [Horizon.e₀₁,Horizon.e₁₀]

theorem moment (hs : s^2=1) (hb : 0<t b) (w : Vel) :
    d.W s b w = first (Disk.point s (t b)) (azimuth p s b w) := by
  rw [d.coordinates hs]
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  all_goals
    ext i
    fin_cases i <;> norm_num [W,first,z,y,Disk.point,line,angle] <;> field_simp; ring

private theorem dir {a : ℝ} (ha : a^2=1) (hb : 0<t b) (w : Vel) :
    norm2 w/2 = (2*Disk.r b w)^2/(16*(t b/2))+t b/2*(angle b w*a)^2 := by
  rw [mul_pow (angle _ _),ha,angle]
  field_simp
  linear_combination 16*Disk.rotation b w

private theorem dir' {a : ℝ} (ha : a^2=1) (b : Base) (w : Vel) :
    circle b w = (2*Disk.r b w)^2/(16*((2-t b)/2))+(2-t b)/2*(w.2.2*a)^2 := by
  rw [circle,mul_pow w.2.2,ha]
  simp only [div_eq_mul_inv,mul_inv]
  ring

include d in
theorem speed (hs : s^2=1) (hb : 0<t b) (w : Vel) :
    N s b w = second (Disk.point s (t b)) (dx s b w) (azimuth p s b w) := by
  rw [d.coordinates hs]
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · rw [N,ite_eq_left rfl,ite_eq_left rfl,second,show z (Disk.point 1 (t b)) = (2-t b)/2 by
      unfold z Disk.point line; ring,show y (Disk.point 1 (t b)) = t b/2 by
      unfold y Disk.point line; ring,dx,mul_one]
    ext i
    fin_cases i
    · exact dir' d.hh _ _
    exact dir d.hl hb w
  have e : (-1:ℝ) ≠ 1 := by norm_num
  rw [N,ite_eq_right e,ite_eq_right e,second,show y (Disk.point (-1) (t b)) = (2-t b)/2 by
    unfold y Disk.point line; ring,show z (Disk.point (-1) (t b)) = t b/2 by
    unfold z Disk.point line; ring,dx,mul_neg_one,neg_sq]
  ext i
  fin_cases i
  · exact dir d.hh hb w
  exact dir' d.hl _ _

#print axioms moment
#print axioms speed
end Signs
end PC3461.Kerr
end
