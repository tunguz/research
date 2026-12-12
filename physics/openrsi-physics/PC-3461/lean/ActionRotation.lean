import ActionFrame

/- The orientation-preserving orthogonal group fixing a nonzero
vector acts by circle multiplication on its perpendicular plane. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Action

structure Special (R : Endo) : Prop where
  metric : ∀ u v, dot (R u) (R v) = dot u v
  volume : ∀ u v w, dot (cross (R u) (R v)) (R w) = dot (cross u v) w

variable {R : Endo}

theorem Special.injective (h : Special R) : Function.Injective R := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  have d := dot_pos ne
  rw [← h.metric,map_sub,e,sub_self] at d
  simp [dot] at d

theorem Special.axis (h : Special R) (u v : T) : R (cross u v) = cross (R u) (R v) := by
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (f:=R.toLinearMap) h.injective
    (R (cross u v)-cross (R u) (R v))
  have e (x y w : T) : dot (x-y) w = dot x w-dot y w := by simp [dot]; ring
  have d := dot_pos ne
  change R z = _ at hz
  have m : 0 < dot (R (cross u v)-cross (R u) (R v)) (R z) := by rwa [hz]
  rw [e,h.metric,h.volume,sub_self] at m
  exact lt_irrefl _ m

def phase (a : Frame) (R : Endo) : ℂ := ⟨dot a.f (R a.f),dot a.g (R a.f)⟩

namespace Frame
variable {a : Frame}

theorem fix_axis (h : Special R) (e : R a.e=a.e) : R a.f = a.combine (0,phase a R) := by
  obtain ⟨x,hx⟩ := a.bijective.surjective (R a.f)
  have i := (a.rows x).1
  have j := (a.rows x).2.1
  have k := (a.rows x).2.2
  rw [hx,← e,h.metric,a.ef] at i
  rw [hx] at j k
  rw [← hx]
  apply congrArg a.combine
  exact Prod.ext i.symm (Complex.ext j.symm k.symm)

theorem norm_phase (h : Special R) (e : R a.e=a.e) : ‖phase a R‖ = 1 := by
  have d := a.norm (0,phase a R)
  rw [← fix_axis h e,h.metric,a.ff] at d
  have q : ‖phase a R‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simpa [dot] using d.symm
  rcases sq_eq_one_iff.mp q with k|k
  · exact k
  linarith [norm_nonneg (phase a R)]

theorem rotate (h : Special R) (e : R a.e=a.e) (x : T) :
    R (a.combine x) = a.combine (x.1,phase a R*x.2) := by
  have g : R a.g = (phase a R).re • a.g + (phase a R).im • -a.f := by
    change R (cross a.e a.f) = _
    rw [h.axis,e,fix_axis h e,a.normal,cross_add,cross_smul,cross_smul]
    have k : cross a.e a.g = -a.f := by
      rw [Frame.g,cross_cross,a.ef,a.ee,zero_smul,one_smul,zero_sub]
    rw [k]
    rfl
  rw [a.combine_eq,map_add,map_add,map_smul,map_smul,map_smul,e,g,fix_axis h e,a.normal,
    a.combine_eq]
  simp only [Complex.mul_re,Complex.mul_im]
  module

theorem identity (h : Special R) (e : R a.e=a.e) (p : phase a R=1) :
    ∀ y, R y = y := by
  intro y
  obtain ⟨x,rfl⟩ := a.bijective.surjective y
  rw [rotate h e,p,one_mul]

theorem pinned (h : Special R) (e : R a.e=a.e) (p : phase a R ≠ 1) {y : T}
    (hy : R y = y) : ∃ t : ℝ, y = t • a.e := by
  obtain ⟨x,rfl⟩ := a.bijective.surjective y
  rw [rotate h e] at hy
  have eq : phase a R*x.2 = x.2 := congrArg Prod.snd (a.bijective.injective hy)
  have hz : x.2 = 0 := by
    by_contra k
    exact p (mul_right_cancel₀ k (eq.trans (one_mul x.2).symm))
  exact ⟨x.1,by rw [← a.along,← hz]⟩

theorem phase_add {S U : Endo} (h : Special R) (e : R a.e=a.e)
    (g : Special S) (f : S a.e=a.e) (k : ∀ x, U x = R (S x)) :
    phase a U = phase a R*phase a S := by
  have m : U a.f = a.combine (0,phase a R*phase a S) := by
    rw [k,fix_axis g f,rotate h e]
  obtain ⟨_,r,i⟩ := a.rows (0,phase a R*phase a S)
  rw [← m] at r i
  exact Complex.ext r i

end Frame

theorem dot_cont (u : T) : Continuous (dot u) := by unfold dot; fun_prop
theorem phase_cont (a : Frame) : Continuous (phase a) := by
  have q : Continuous (fun R : Endo => R a.f) := by fun_prop
  apply Continuous.congr (f:=fun R : Endo =>
    (↑(dot a.f (R a.f)):ℂ)+↑(dot a.g (R a.f))*Complex.I)
  · exact (Complex.continuous_ofReal.comp ((dot_cont a.f).comp q)).add
      ((Complex.continuous_ofReal.comp ((dot_cont a.g).comp q)).mul continuous_const)
  intro R
  apply Complex.ext <;> simp [phase]

#print axioms Special.axis
#print axioms Frame.rotate
#print axioms Frame.pinned
#print axioms Frame.phase_add
end PC3461.Action
end
