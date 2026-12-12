import AdSGeometryBracket

/- The base Jacobian is measured by the determinant of the horizontal
metric. On a connected open chart it has one common sign. Together with
the recovered bracket this gives the horizon one-form on every leaf. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSGeometry

variable {a b : Chart} {s : Set E} {f : E → E} {x : E}

private theorem horizontal_det (h : Regular a x) (u w : E)
    (hu : u = hor x u) (hw : w = hor x w) :
    a.g x u w * a.g x w u - a.g x u u * a.g x w w =
      (a.G x * (v u*r w - v w*r u))^2 := by
  have form (y z : E) (hy : y = hor x y) (hz : z = hor x z) :
      a.g x y z = (-(a.c*(r x)^2)*v y*v z + v y*r z + r y*v z)*a.G x := by
    have e : a.g x y z = a.g x (hor x y) (hor x z) := congrArg₂ (fun p q => a.g x p q) hy hz
    rw [e]
    simp only [hor,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,h.ll,h.lm,h.ml,h.mm]
    ring
  rw [form u w hu hw, form w u hw hu, form u u hu hu, form w w hw hw]
  ring

theorem LeafIso.area (h : LeafIso a b s f) (hx : x ∈ s) :
    a.G x ^ 2 = (b.G (f x)*jac f x)^2 := by
  have src := h.src x hx
  have ht := horizontal_det (h.tgt x hx) _ _
    (h.horizontal hx (L x) src.l) (h.horizontal hx M src.m)
  rw [← h.met x hx, ← h.met x hx, ← h.met x hx, ← h.met x hx,
    src.lm, src.ml, src.mm, mul_zero, sub_zero, ← sq, ← jac_hor h hx] at ht
  exact ht

theorem Isometry.jac_cont (h : Isometry a b s f) : ContinuousOn (jac f) s := by
  have c (u : E) : ContinuousOn (fun y => D f y u) s :=
    fun y hy => ((h.d2 hy).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  exact ((v.continuous.comp_continuousOn (c T)).mul (r.continuous.comp_continuousOn (c M))).sub
    ((v.continuous.comp_continuousOn (c M)).mul (r.continuous.comp_continuousOn (c T)))

private theorem nonzero (h : LeafIso a b s f) (hx : x ∈ s) : jac f x ≠ 0 := by
  intro eq
  have ha := h.area hx
  rw [eq,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ha
  exact (pow_ne_zero 2 (h.src x hx).pos.ne') ha

/-- The sign in the reconstruction is constant on the whole patch. -/
theorem LeafIso.orientation (h : LeafIso a b s f) (hs : IsPreconnected s) :
    ∃ σ : ℝ, σ^2 = 1 ∧ ∀ x ∈ s, b.G (f x)*jac f x = σ*a.G x := by
  by_cases pos : ∀ x ∈ s, 0 < jac f x
  · refine ⟨1,by norm_num,?_⟩
    intro x hx
    rw [one_mul]
    exact (sq_eq_sq₀ (mul_pos (h.tgt x hx).pos (pos x hx)).le (h.src x hx).pos.le).mp
      (h.area hx).symm
  push Not at pos
  obtain ⟨y,hy,hneg⟩ := pos
  refine ⟨-1,by norm_num,?_⟩
  intro x hx
  have hlt : jac f x < 0 := by
    by_contra! he
    obtain ⟨z,hz,h0⟩ := hs.intermediate_value hy hx h.jac_cont
      (show (0:ℝ) ∈ Icc (jac f y) (jac f x) from ⟨hneg,he⟩)
    exact nonzero h hz h0
  have h₁ := (h.src x hx).pos
  have h₂ := mul_neg_of_pos_of_neg (h.tgt x hx).pos hlt
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (h.area hx) with eq|eq <;> linarith

def logPart (a : Chart) (x u : E) := fderiv ℝ a.G x u / a.G x
def angular (a : Chart) (x u : E) := a.g x e u / a.G x
def oneForm (a : Chart) (x u : E) := -logPart a x u + angular a x u

theorem LeafIso.warp (h : LeafIso a b s f) {σ : ℝ}
    (horient : ∀ y ∈ s, b.G (f y)*jac f y = σ*a.G y)
    (hx : x ∈ s) {u : E} (hu : u ∈ V) :
    logPart b (f x) (D f x u) = logPart a x u := by
  have ha := (along (h.src x hx).diff u).const_mul σ
  have hb := (h.tgt x hx).diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along (h.df hx) u)
    (by simp)
  have hd := hb.fun_mul (h.jac_deriv hx hu)
  have he : (fun t => b.G (f (ray x u t))*jac f (ray x u t)) =ᶠ[𝓝 0]
      (fun t => σ*a.G (ray x u t)) := by
    filter_upwards [ray_mem h.dom hx u] with t ht
    exact horient _ ht
  have ed := hd.unique (ha.congr_of_eventuallyEq he)
  simp only [ray_zero, mul_zero, add_zero] at ed
  unfold logPart
  rw [div_eq_div_iff (h.tgt x hx).pos.ne' (h.src x hx).pos.ne']
  apply mul_left_cancel₀ (nonzero h hx)
  linear_combination a.G x * ed - (fderiv ℝ a.G x u) * (horient x hx)

theorem LeafIso.angular_part (h : LeafIso a b s f) {σ : ℝ}
    (horient : ∀ y ∈ s, b.G (f y)*jac f y = σ*a.G y)
    (hx : x ∈ s) (u : E) : angular a x u = σ*angular b (f x) (D f x u) := by
  unfold angular
  rw [h.met x hx, h.bracket hx, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_div_assoc,
    div_eq_div_iff (h.src x hx).pos.ne' (h.tgt x hx).pos.ne']
  linear_combination b.g (f x) e (D f x u) * (horient x hx)

/-- A spacetime map satisfying the curvature and metric assumptions
recovers the full vertical pair up to one sign on the angular term. -/
theorem recover (h : Isometry a b s f) (hs : IsPreconnected s)
    (dense : s ⊆ closure {y ∈ s | Boosts a b f y}) :
    ∃ σ : ℝ, σ^2 = 1 ∧ ∀ x ∈ s, ∀ u ∈ V, D f x u ∈ V ∧
      (∀ w ∈ V, a.g x u w = b.g (f x) (D f x u) (D f x w)) ∧
      oneForm a x u = -logPart b (f x) (D f x u) + σ*angular b (f x) (D f x u) := by
  have leaf := of_dense h dense
  obtain ⟨σ,sgn,eq⟩ := leaf.orientation hs
  refine ⟨σ,sgn,?_⟩
  intro x hx u hu
  refine ⟨leaf.vert x hx u hu, fun w _ => h.met x hx u w, ?_⟩
  rw [oneForm,leaf.warp eq hx hu,leaf.angular_part eq hx]

#print axioms LeafIso.area
#print axioms LeafIso.orientation
#print axioms LeafIso.warp
#print axioms LeafIso.angular_part
#print axioms recover
end PC3461.AdSGeometry
end
