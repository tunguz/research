import PairTwist

/- Recovery of Γ up to a single constant and of the distinguished
angular generator with its corresponding scale. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Pair
open Global

variable {a b : Space} {f : T → T} {x : T} {c : ℝ}

theorem positive (a : Space) (hx : x ∈ dom) : 0 < a.G x.1 :=
  a.model.pg _ (Ioo_subset_Icc_self hx)

theorem Local.oriented (ha : Twisted a) (hb : Twisted b) (h : Local a b f x) :
    jac f x = 1 ∧ Real.sqrt a.K / a.G x.1^3 = Real.sqrt b.K / b.G (f x).1^3 := by
  have eq := h.twist ha hb i j k
  rw [density ha h.left,density hb h.right,show vol i j k=1 by norm_num [vol,i,j,k],mul_one] at eq
  change -_ = -_ * jac f x at eq
  have ja := h.met.jacobian h.left h.right
  have p1 := div_pos (Real.sqrt_pos.mpr ha.pos) (pow_pos (positive a h.left) 3)
  have p2 := div_pos (Real.sqrt_pos.mpr hb.pos) (pow_pos (positive b h.right) 3)
  rcases sq_eq_one_iff.mp ja with u|u <;> rw [u] at eq
  · exact ⟨u,by linarith⟩
  linarith

def Scaling (a b : Space) (f : T → T) (x : T) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, b.G (f y).1 = c * a.G y.1

theorem Local.scale (ha : Twisted a) (hb : Twisted b) (h : Local a b f x) :
    ∃ c : ℝ, 0 < c ∧ Scaling a b f x c := by
  let c := b.G (f x).1/a.G x.1
  have p := positive a h.left
  have l := positive b h.right
  have hc : 0 < c := div_pos l p
  have cube {y : T} (g : Local a b f y) :
      (b.G (f y).1 / a.G y.1)^3 = Real.sqrt b.K / Real.sqrt a.K := by
    have t := (g.oriented ha hb).2
    have u := positive a g.left
    have v := positive b g.right
    have e := Real.sqrt_pos.mpr ha.pos
    rw [div_pow, div_eq_div_iff (pow_pos u _).ne' e.ne']
    rw [div_eq_div_iff (pow_pos u _).ne' (pow_pos v _).ne'] at t
    simpa only [mul_comm] using t
  refine ⟨c,hc,?_⟩
  filter_upwards [h.near] with y hy
  have e := (pow_left_inj₀ (div_pos (positive b hy.right) (positive a hy.left)).le
    hc.le (by decide : (3:ℕ)≠0)).mp ((cube hy).trans (cube h).symm)
  exact (div_eq_iff (positive a hy.left).ne').mp e

theorem Scaling.first (h : Local a b f x) (s : Scaling a b f x c) (u : T) :
    deriv b.G (f x).1 * (D f x u).1 = c * (deriv a.G x.1 * u.1) := by
  have da := (PositiveReduction.dif a.model.cg (show X x ∈ J from h.left)).comp_of_eq 0
    (proj X (ray_d x u)) (by rw [ray_zero])
  have db := (PositiveReduction.dif b.model.cg (show X (f x) ∈ J from h.right)).comp_of_eq 0
    (proj X (along h.df u)) (by rw [ray_zero])
  have e : Scaling a b f (ray x u 0) c := by rwa [ray_zero]
  exact db.unique ((da.const_mul c).congr_of_eventuallyEq ((ray_d x u).continuousAt.eventually e))

def grad (a : Space) (x : T) : T := (flux a.Q a.G x.1,0,0)
def lap (a : Space) (x : T) := a.P x.1/a.G x.1-2+2*a.G x.1

theorem grad_dual (a : Space) (hx : x ∈ dom) (u : T) :
    gram a x (grad a x) u = deriv a.G x.1*u.1 := by
  have pg := positive a hx
  have pq := a.model.pq _ (show x.1 ∈ J from hx)
  simp [gram,diag,grad,shear,flux]
  field_simp
  simp

theorem gen_dual (a : Space) (hx : x ∈ dom) (u : T) :
    gram a x j u = a.G x.1*one a x u+deriv a.G x.1*u.1 := by
  have pg := positive a hx
  rw [one,mul_div_cancel₀ _ pg.ne']
  simp [gram,diag,shear,j]

theorem mul (a : Space) (x u z : T) (c : ℝ) :
    gram a x (c • u) z = c * gram a x u z := by
  simp [gram,diag,shear]
  ring

theorem Scaling.grad_eq (h : Local a b f x) (s : Scaling a b f x c) :
    grad b (f x) = c • D f x (grad a x) := by
  apply dual b h.right
  intro p
  obtain ⟨u,rfl⟩ := (h.met.bij h.left).2 p
  rw [mul,← h.met,grad_dual a h.left,grad_dual b h.right,s.first h]

theorem Scaling.gen_eq (h : Local a b f x) (s : Scaling a b f x c) :
    j = c • D f x j := by
  apply dual b h.right
  intro p
  obtain ⟨u,rfl⟩ := (h.met.bij h.left).2 p
  rw [mul,← h.met,gen_dual a h.left,gen_dual b h.right,s.first h,
    s.self_of_nhds,h.data.self_of_nhds.2]
  ring

theorem Scaling.norm (h : Local a b f x) (s : Scaling a b f x c) :
    b.P (f x).1 = c^2*a.P x.1 := by
  have norm (a : Space) (x : T) : gram a x j j = a.P x.1 := by simp [gram,diag,shear,j]
  have sym (u v : T) : gram b (f x) u v = gram b (f x) v u := by unfold gram diag; ring
  rw [← norm,← norm]
  conv_lhs => rw [s.gen_eq h]
  rw [mul,sym,mul,← h.met,← mul_assoc,← sq]

#print axioms Local.oriented
#print axioms Local.scale
#print axioms Scaling.grad_eq
#print axioms Scaling.gen_eq
#print axioms Scaling.norm
end PC3461.Pair
end
