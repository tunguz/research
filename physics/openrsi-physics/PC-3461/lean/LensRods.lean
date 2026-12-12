import LensAxes

/- Signed rods are forced by the regular axis equations and the fixed
rotation vector. This argument allows an arbitrary real angular map. -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.LensRods
open LensAxes

def area (u v : V) := u 0 * v 1 - u 1 * v 0

/-- The signs chosen for k>0. The second components are positive, and
the area is positive because the two endpoint shear ratios increase. -/
structure Twisting (d : OrbitData) (u v : V) : Prop where
  left : RegularAxis (-1) 1 (-1) d u
  right : RegularAxis (-1) 1 1 d v
  first : 0 < u 1
  second : 0 < v 1
  det : 0 < area u v

/-- Single spin with the warp ordered increasingly. -/
structure Single (d : OrbitData) (u v : V) : Prop where
  left : RegularAxis (-1) 1 (-1) d u
  right : RegularAxis (-1) 1 1 d v
  fixed : v 1 = 0
  sign : 0 < v 0

variable {d e : OrbitData} {F : V ≃ₗ[ℝ] V} {u v p q : V} {swap : Bool}

theorem of_profile {G P A om : ℝ → ℝ} (h : AxisData (-1) 1 G P A om) :
    ∃ u v, Twisting (horizonData G P A om) u v := by
  obtain ⟨s,hs,hl⟩ := h.regular_axis (left_mem_Icc.mpr h.ordered.le) h.zeroL h.slopeL.ne'
  obtain ⟨t,ht,hr⟩ := h.regular_axis (right_mem_Icc.mpr h.ordered.le) h.zeroR h.slopeR.ne
  refine ⟨_,_,hl,hr,hs,ht,?_⟩
  change 0 < -om (-1)*s*t - s*(-om 1*t)
  rw [show -om (-1)*s*t - s*(-om 1*t) = s*t*(om 1-om (-1)) by ring]
  exact mul_pos (mul_pos hs ht) (sub_pos.mpr h.twist)

private theorem rotation (m : Match d e swap F) (u v : V) :
    area u v • ![(1:ℝ),0] = v 1 • F u - u 1 • F v := by
  have h : area u v • ![(1:ℝ),0] = v 1 • u - u 1 • v := by
    ext i
    fin_cases i <;> simp [area] <;> ring
  simpa only [map_smul, map_sub, m.rotation] using congrArg F h

private theorem sign_eq (m : Match d e swap F) (u v : V) :
    area u v * (F u) 1 = u 1 * area (F u) (F v) := by
  have ex := congrFun (rotation m u v) 0
  have ey := congrFun (rotation m u v) 1
  simp at ex ey
  unfold area at *
  linear_combination (F u) 1 * ex - (F u) 0 * ey

private theorem opposite (u v : V) : area v u = -area u v := by unfold area; ring

private theorem signs (m : Match d e swap F) (a : 0 < area u v)
    (hu : 0 < u 1) (hv : 0 < v 1) (hp : 0 < p 1) (hq : 0 < q 1)
    (eu : F u = p ∨ F u = -p) (ev : F v = q ∨ F v = -q) :
    (0 < area p q → F u = p ∧ F v = q) ∧ (area p q < 0 → F u = -p ∧ F v = -q) := by
  have x := sign_eq m u v
  have y := sign_eq m v u
  rw [opposite u v, opposite (F u) (F v), neg_mul, mul_neg, neg_inj] at y
  have ap := mul_pos a hp
  have aq := mul_pos a hq
  have a1 (w z : V) : area (-w) z = -area w z := by simp [area]; ring
  have a2 (w z : V) : area w (-z) = -area w z := by simp [area]; ring
  rcases eu with eu|eu <;> rcases ev with ev|ev <;>
    simp only [eu,ev,Pi.neg_apply,a1,a2,neg_neg,mul_neg] at x y
  · exact ⟨fun _ => ⟨eu,ev⟩, fun h => False.elim
      (by linarith only [ap,x,mul_neg_of_pos_of_neg hu h])⟩
  · have neg := neg_of_mul_neg_right (by linarith only [x,ap] : u 1 * area p q < 0) hu.le
    exfalso
    linarith only [y,aq,mul_neg_of_pos_of_neg hv neg]
  · have neg := neg_of_mul_neg_right (by linarith only [y,aq] : v 1 * area p q < 0) hv.le
    exfalso
    linarith only [x,ap,mul_neg_of_pos_of_neg hu neg]
  · exact ⟨fun h => False.elim (by linarith only [ap,x,mul_pos hu h]),fun _ => ⟨eu,ev⟩⟩

theorem twisting (m : Match d e swap F) (h : RegularSphericalData (-1) 1 e)
    (src : Twisting d u v) (dst : Twisting e p q) :
    F u = (if swap then -q else p) ∧ F v = (if swap then -p else q) := by
  have l {z : V} := m.transport (v := z) h (by norm_num) src.left
  have r {z : V} := m.transport (v := z) h (by norm_num) src.right
  cases swap
  · exact (signs m src.det src.first src.second dst.first dst.second
      (l dst.left) (r dst.right)).1 dst.det
  · have e1 : RegularAxis (-1) 1 (orient true (-1)) e q := by
      simpa [orient] using dst.right
    exact (signs m src.det src.first src.second dst.second dst.first
      (l e1) (r dst.left)).2 (by rw [opposite]; exact neg_neg_of_pos dst.det)

theorem single (m : Match d e false F) (h : RegularSphericalData (-1) 1 e)
    (src : Single d u v) (dst : Single e p q) :
    (F u = p ∨ F u = -p) ∧ F v = q := by
  refine ⟨m.transport h (by norm_num) src.left dst.left,?_⟩
  have he : v = v 0 • ![(1:ℝ),0] := by ext i; fin_cases i <;> simp [src.fixed]
  have hf : F v = v := by calc
    F v = F (v 0 • ![(1:ℝ),0]) := congrArg F he
    _ = v := by rw [map_smul,m.rotation,← he]
  rcases m.transport h (by norm_num) src.right dst.right with eq|eq
  · exact eq
  · have c := congrFun (hf.symm.trans eq) 0
    rw [Pi.neg_apply] at c
    linarith [dst.sign,src.sign]

#print axioms of_profile
#print axioms twisting
#print axioms single
end PC3461.LensRods
end
