import BaseRadial

/- Once R = k r is fixed, the remaining metric equations admit two
local time laws. The second has a pole at r = 0. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Base
open Global AdSGeometry

variable {x : E} {s : Set E} {f : E → E} {k : ℝ}

def orientation (k : ℝ) (f : E → E) (x : E) := 1-k*r x^2*v (D f x M)

theorem Local.line (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y)
    (hx : x ∈ s) (u : E) : r (D f x u) = k*r u := by
  exact (proj r (along (h.df hx) u)).unique (((proj r (ray_d x u)).const_mul k).congr_of_eventuallyEq
    ((ray_mem h.dom hx u).mono (fun _ ht => hr _ ht)))

theorem Local.cross (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y)
    (hx : x ∈ s) (u : E) :
    k*orientation k f x*v (D f x u) = v u - k*v (D f x M)*r u := by
  have e := h.met x hx M u
  rw [g,g,h.line hr hx,h.line hr hx,vM,rM,hr x hx] at e
  unfold orientation
  linear_combination -e

theorem Local.sign (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y)
    (hx : x ∈ s) : orientation k f x ^ 2 = 1 := by
  have e := h.cross hr hx M
  rw [vM,rM] at e
  unfold orientation at *
  linear_combination -r x^2*e

theorem Local.alternative (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y) :
    (∀ x ∈ s, orientation k f x = 1) ∨ (∀ x ∈ s, orientation k f x = -1) := by
  have ct : ContinuousOn (orientation k f) s := by
    intro x hx
    have dk := (h.d2 hx).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold orientation
    fun_prop
  by_contra! hn
  obtain ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩ := hn
  have ex := (sq_eq_one_iff.mp (h.sign hr hx)).resolve_left nx
  have ey := (sq_eq_one_iff.mp (h.sign hr hy)).resolve_right ny
  obtain ⟨z,hz,ez⟩ := h.conn.isPreconnected.intermediate_value hx hy ct
    (show (0:ℝ) ∈ Icc _ _ by rw [ex,ey]; constructor <;> norm_num)
  have e := h.sign hr hz
  rw [ez] at e
  norm_num at e

private theorem forward (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y)
    (pos : ∀ x ∈ s, orientation k f x = 1) :
    ∃ d, ∀ x ∈ s, k*v (f x)-v x = d := by
  apply Global.constant h.dom h.conn.isPreconnected
  · intro x hx
    have df := h.df hx
    fun_prop
  intro x hx u
  refine (((proj v (along (h.df hx) u)).const_mul k).fun_sub (proj v (ray_d x u))).congr_deriv ?_
  have em := h.cross hr hx M
  have e := h.cross hr hx u
  rw [pos _ hx,vM,rM] at em
  rw [pos _ hx] at e
  change k*v (D f x u)-v u = 0
  linear_combination e - r u/2*em

private theorem backward (h : Local s f) (hr : ∀ y ∈ s, r (f y) = k*r y)
    (neg : ∀ x ∈ s, orientation k f x = -1) :
    ∃ d, ∀ x ∈ s, (k*v (f x)+v x-d)*r x = -2 := by
  have rn (x) (hx : x ∈ s) : r x ≠ 0 := by
    intro e
    have hn := neg x hx
    norm_num [orientation,e] at hn
  let F (y : E) := k*v (f y)+v y+2/r y
  have df (x) (hx : x ∈ s) : DifferentiableAt ℝ F x := by
    have hd := h.df hx
    unfold F
    fun_prop (disch := exact rn x hx)
  have dd (x) (hx : x ∈ s) (u : E) : HasDerivAt (fun t => F (ray x u t)) 0 0 := by
    refine ((((proj v (along (h.df hx) u)).const_mul k).fun_add (proj v (ray_d x u))).fun_add
      ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div (proj r (ray_d x u))
        (by rw [ray_zero]; exact rn x hx))).congr_deriv ?_
    have e := h.cross hr hx u
    rw [neg _ hx] at e
    have hn := neg x hx
    unfold orientation at hn
    simp only [ray_zero]
    field_simp [rn x hx]
    linear_combination -r x^2*e - r u*hn
  obtain ⟨d,hd⟩ := Global.constant h.dom h.conn.isPreconnected df dd
  refine ⟨d,fun x hx => ?_⟩
  rw [← hd x hx]
  unfold F
  field_simp [rn x hx]
  ring

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space}

theorem affine (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ c d : ℝ, c ≠ 0 ∧ ∀ y, (φ y).1 = c*y.1+d ∧ (φ y).2.1 = y.2.1/c := by
  obtain ⟨k,nz,hr⟩ := radial ha hb eq
  have h := actual ha hb eq (common_connected ha hb φ).1
  have rk : ∀ y ∈ common a b q w φ, r (base a q φ y) = k*r y := fun y _ => hr (projection a q y)
  rcases h.alternative rk with pos|neg
  · obtain ⟨d,hd⟩ := forward h rk pos
    have all : ∀ y, k*(φ y).1-y.1=d :=
      extend (φ := φ) ha hb (by fun_prop) continuous_const hd
    refine ⟨k⁻¹,d/k,inv_ne_zero nz,fun y => ⟨?_,?_⟩⟩
    · field_simp
      linarith [all y]
    rw [hr,div_inv_eq_mul,mul_comm]
  obtain ⟨d,hd⟩ := backward h rk neg
  have all : ∀ y, (k*(φ y).1+y.1-d)*y.2.1= -2 :=
    extend (φ := φ) ha hb (by fun_prop) continuous_const hd
  have impossible := all (0,0,orbit q (initial 0))
  norm_num at impossible

#print axioms Local.alternative
#print axioms affine
end PC3461.Base
end
