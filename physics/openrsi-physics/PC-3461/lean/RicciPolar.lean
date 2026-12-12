import RicciPull

/- Polarization and nondegeneracy of a field given by its Lorentzian quadratic form. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global Atlas

def Polar (g : E → ℝ) (B : AdSGeometry.Metric) : Prop :=
  ∀ u w, B u w = (g (u+w)-g u-g w)/2

theorem of_lorentz {g : E → ℝ} (h : Lorentz g) :
    ∃ B : AdSGeometry.Metric, Polar g B := by
  obtain ⟨A,B,C,D,F,_,_,_,_,_,sq⟩ := h
  let f := fun u z => A*(-v (F u)*v (F z)+r (F u)*r (F z))+
    B*ξ (F u)*ξ (F z)+C*θ (F u)*θ (F z)+D*η (F u)*η (F z)
  refine ⟨LinearMap.mk₂ ℝ f ?_ ?_ ?_ ?_,?_⟩
  all_goals
    try unfold Polar
    intros
    simp only [LinearMap.mk₂_apply,f,sq,map_add,map_smul,smul_eq_mul]
    ring

def asChart (g : E → E → ℝ) : Chart := by
  classical
  exact ⟨fun x => if h : ∃ B, Polar (g x) B then h.choose else 0, fun _ => 0, 0⟩

theorem polarized {g : E → E → ℝ} {x : E} (h : Lorentz (g x)) :
    Polar (g x) ((asChart g).g x) := by
  unfold asChart
  simp only [dite_eq_left (of_lorentz h)]
  exact (of_lorentz h).choose_spec

theorem polar_invertible {g : E → E → ℝ} {x : E} (h : Lorentz (g x)) :
    Nonsingular (asChart g) x := by
  apply nonsingular
  intro u hu
  have v' := polarized h
  obtain ⟨A,B,C,D,F,pa,pb,pc,pd,b,sq⟩ := h
  obtain ⟨z,hz⟩ := b.2 (-v (F u),r (F u),ξ (F u),θ (F u),η (F u))
  have e : A*((v (F u))^2+(r (F u))^2) + B*(ξ (F u))^2 +
      C*(θ (F u))^2 + D*(η (F u))^2 = 0 := by
    rw [← hu z,v',sq,sq,sq,map_add,hz]
    simp only [map_add]
    change _ = (A*(-(v (F u)+-v (F u))^2+(r (F u)+r (F u))^2) +
      B*(ξ (F u)+ξ (F u))^2 + C*(θ (F u)+θ (F u))^2 + D*(η (F u)+η (F u))^2-_-_)/2
    simp only [show v (-v (F u),r (F u),ξ (F u),θ (F u),η (F u)) = -v (F u) from rfl,
      show r (-v (F u),r (F u),ξ (F u),θ (F u),η (F u)) = r (F u) from rfl,
      show ξ (-v (F u),r (F u),ξ (F u),θ (F u),η (F u)) = ξ (F u) from rfl,
      show θ (-v (F u),r (F u),ξ (F u),θ (F u),η (F u)) = θ (F u) from rfl,
      show η (-v (F u),r (F u),ξ (F u),θ (F u),η (F u)) = η (F u) from rfl]
    ring
  have sep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=0) : a=0 ∧ b=0 :=
    ⟨by linarith,by linarith⟩
  obtain ⟨e,d⟩ := sep (by positivity) (by positivity) e
  obtain ⟨e,c⟩ := sep (by positivity) (by positivity) e
  obtain ⟨e,b'⟩ := sep (by positivity) (by positivity) e
  obtain ⟨e,a⟩ := sep (by positivity) (by positivity) ((mul_eq_zero.mp e).resolve_left pa.ne')
  apply b.1
  rw [map_zero]
  apply coords <;> simp only [map_zero]
  · exact sq_eq_zero_iff.mp e
  · exact sq_eq_zero_iff.mp a
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp b').resolve_left pb.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp c).resolve_left pc.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp d).resolve_left pd.ne')

#print axioms polarized
#print axioms polar_invertible
end PC3461.Ricci
end
