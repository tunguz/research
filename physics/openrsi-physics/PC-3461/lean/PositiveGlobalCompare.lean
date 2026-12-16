import PositiveGlobalLocal

/-! Equal dimensionless parameters force the angular fields to agree
up to one constant change of basis and a possible exchange of axes.
The calculation includes the zero twist case. -/
open Set Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace PC3461.PositiveGlobal
local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1

variable {d e : OrbitData} {Λ m a c n b k r u x : ℝ}

theorem unit_interval (hu : u^2 = 1) (hx : x ∈ I) : u*x ∈ I := by
  rcases sq_eq_one_iff.mp hu with h|h <;> rw [h] <;> constructor <;> linarith [hx.1,hx.2]

theorem unit_open (hu : u^2 = 1) (hx : x ∈ J) : u*x ∈ J := by
  rcases sq_eq_one_iff.mp hu with h|h <;> rw [h] <;> constructor <;> linarith [hx.1,hx.2]

structure Align (r u : ℝ) (d e : OrbitData) : Prop where
  pos : 0 < r
  sign : u^2 = 1
  warp : ∀ x ∈ I, e.gamma (u*x) = r*d.gamma x
  radial : ∀ x ∈ I, e.determinant (u*x) = d.determinant x
  leading : ∀ x ∈ I, e.g11 (u*x) = r^2*d.g11 x

theorem scaling (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (hs : |a|/m = |b|/n) (ht : c/m = k/n) :
    ∃ r u : ℝ, 0 < r ∧ u^2 = 1 ∧ n = r*m ∧ b = u*r*a ∧ k = r*c := by
  have hm := (abs_nonneg a).trans_lt q.positive
  have hn := (abs_nonneg b).trans_lt w.positive
  let r := n/m
  have hr : 0 < r := div_pos hn hm
  have he : |b| = |r*a| := by
    rw [abs_mul,abs_of_pos hr]
    unfold r
    rw [div_eq_div_iff hm.ne' hn.ne'] at hs
    field_simp
    linarith
  have hk : k = r*c := by
    unfold r
    rw [div_eq_div_iff hm.ne' hn.ne'] at ht
    field_simp
    linarith
  have hmn : n = r*m := (div_mul_cancel₀ n hm.ne').symm
  rcases abs_eq_abs.mp he with h|h
  · exact ⟨r,1,hr,by norm_num,hmn,by simpa using h,hk⟩
  exact ⟨r,-1,hr,by norm_num,hmn,by simpa using h,hk⟩

theorem align (rd : RegularSphericalData (-1) 1 d)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ (r*m) (u*r*a) (r*c) e)
    (hr : 0 < r) (hu : u^2 = 1) : Align r u d e := by
  have hg (y : ℝ) (hy : y ∈ I) : e.gamma (u*y) = r*d.gamma y := by
    rw [w.warp (unit_interval hu hy),q.warp hy]
    linear_combination r*a*y*hu
  refine ⟨hr,hu,hg,?_,?_⟩
  · intro y hy
    apply mul_left_cancel₀ (mul_pos hr (rd.gamma_positive _ hy)).ne'
    rw [← hg y hy,w.radial _ (unit_interval hu hy),hg y hy,mul_assoc r (d.gamma y),q.radial _ hy]
    rcases sq_eq_one_iff.mp hu with h|h <;> rw [h] <;> ring
  intro y hy
  apply mul_left_cancel₀ (mul_pos hr (rd.gamma_positive _ hy)).ne'
  rw [← hg y hy,w.angular _ (unit_interval hu hy),hg y hy]
  linear_combination -r^3 * q.angular y hy - (r*c+2*Λ*(r*m))*r^2*a^2*hu

theorem mixed (rd : RegularSphericalData (-1) 1 d)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ (r*m) (u*r*a) (r*c) e)
    (h : Align r u d e) :
    ∃ σ τ : ℝ, σ^2 = 1 ∧ ∀ x ∈ J, e.g12 (u*x) = σ*d.g12 x + τ*d.g11 x := by
  obtain ⟨l,_,hl,hd⟩ := q.rotation
  obtain ⟨j,_,hj,he⟩ := w.rotation
  have hu := h.sign
  have hq : (u*j)^2 = (r^3*l)^2 := by
    rw [mul_pow,hu,mul_pow,hj,hl]
    rcases sq_eq_one_iff.mp hu with h'|h' <;> rw [h'] <;> ring
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ u*j = σ*(r^3*l) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with hh|hh
    · exact ⟨1,by norm_num,by simpa using hh⟩
    exact ⟨-1,by norm_num,by simpa using hh⟩
  let f := fun y => r^2*(e.g12 (u*y)/e.g11 (u*y)) - σ*(d.g12 y/d.g11 y)
  have df (y : ℝ) (hy : y ∈ J) : HasDerivAt f 0 y := by
    have hh := (he (u*y) (unit_open hu hy)).comp y ((hasDerivAt_id' y).const_mul u)
    refine ((hh.const_mul (r^2)).fun_sub ((hd y hy).const_mul σ)).congr_deriv ?_
    rw [h.warp _ (Ioo_subset_Icc_self hy),h.leading _ (Ioo_subset_Icc_self hy)]
    have hr := h.pos.ne'
    have gp := (rd.gamma_positive _ (Ioo_subset_Icc_self hy)).ne'
    have hp := (rd.angular_positive _ hy).1.ne'
    field_simp
    linear_combination hs
  have diff : DifferentiableOn ℝ f J :=
    fun y hy => (df y hy).differentiableAt.differentiableWithinAt
  have zero : EqOn (deriv f) 0 J := fun y hy => (df y hy).deriv
  refine ⟨σ,f 0,hσ,?_⟩
  intro y hy
  have hfy : f y = f 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo diff zero hy
    (by norm_num : (0:ℝ) ∈ J)
  rw [← hfy]
  unfold f
  rw [h.leading _ (Ioo_subset_Icc_self hy)]
  have hr := h.pos.ne'
  have hp := (rd.angular_positive _ hy).1.ne'
  field_simp
  ring

theorem lower (rd : RegularSphericalData (-1) 1 d) (h : Align r u d e)
    (hx : x ∈ J) {σ τ : ℝ} (hs : σ^2 = 1) (he : e.g12 (u*x) = σ*d.g12 x + τ*d.g11 x) :
    r^2 * e.g22 (u*x) = d.g22 x + 2*σ*τ*d.g12 x + τ^2*d.g11 x := by
  have eq := h.radial _ (Ioo_subset_Icc_self hx)
  unfold OrbitData.determinant at eq
  rw [h.leading _ (Ioo_subset_Icc_self hx),he] at eq
  apply mul_left_cancel₀ (rd.angular_positive _ hx).1.ne'
  linear_combination eq + d.g12 x ^ 2 * hs

#print axioms scaling
#print axioms align
#print axioms mixed
#print axioms lower
end PC3461.PositiveGlobal
end
