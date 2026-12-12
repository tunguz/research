import ActionPrincipal

/- A primitive circle orbit has a disk normal slice, with ordinary
weight-one rotations. Passing to the quotient gives a half-interval.
In particular every sufficiently close non-axis orbit is free. -/
open Set Filter Topology Metric
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Action
open LensTorus Orbit
variable {H X : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  [TopologicalSpace X] {q : H → X} {a : Normal p} {b : Frame} {P Q : Rod} {r : ℝ}

def disk (b : Frame) : ℂ →L[ℝ] T := b.combine.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
def turn (Q : Rod) : UnitAddCircle →+ Torus where
  toFun := circle Q
  map_zero' := by simp [circle]
  map_add' := by intros; simp [circle,smul_add]

theorem polar (z : ℂ) : ∃ t : UnitAddCircle, z = (t.toCircle:ℂ)*↑‖z‖ := by
  by_cases e : z=0
  · exact ⟨0,by simp [e]⟩
  have n : ‖z / ↑‖z‖‖=1 := by simp [(norm_ne_zero_iff.mpr e)]
  exact ⟨angle _ n,by rw [angle_to,div_mul_cancel₀ _ (by simp [e])]⟩

namespace Axis
variable (d : Axis a b P Q)
include d

theorem transverse_disk :
    Transverse a (ContinuousLinearMap.toSpanSingleton ℝ (direction Q)) (disk b) := by
  refine ⟨rfl,?_⟩
  intro y z eq
  obtain ⟨c,hc,f⟩ := d.tangent
  change velocity a.chart (y • direction Q) + b.combine (0,z)=0 at eq
  rw [map_smul,f,smul_smul,← b.along,← map_add] at eq
  have j := b.bijective.injective (eq.trans (map_zero b.combine).symm)
  have m : y*c=0 := by simpa using congrArg Prod.fst j
  exact ⟨(mul_eq_zero.mp m).resolve_right hc,by simpa using congrArg Prod.snd j⟩

theorem angles : Angular p (ContinuousLinearMap.toSpanSingleton ℝ (direction Q))
    ((↑) : ℝ → UnitAddCircle) (turn Q) where
  zero := rfl
  covers := fun y => (flow_rod Q y).symm
  open_map := (AddCircle.isCoveringMap_coe 1).isOpenMap
  parameter := AddCircle.continuous_mk' _
  group := by change Continuous (circle Q); unfold circle; fun_prop
  free := d.transverse

theorem tubular [ContinuousVAdd Torus H] [T2Space H] : ∃ r, Tube a (turn Q) (disk b) r :=
  d.transverse_disk.tube_chart d.angles

variable (k : Tube a (turn Q) (disk b) r)
include k

theorem compare {t : Torus} {x y : ℂ} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r)
    (eq : t +ᵥ a.chart (disk b x) = a.chart (disk b y)) :
    ∃ s : UnitAddCircle, t=circle P s ∧ (s.toCircle:ℂ)*x=y := by
  obtain ⟨⟨s,u⟩,e⟩ := onto (show det P Q ≠ 0 by rw [d.basis]; decide) t
  change circle P s+circle Q u=t at e
  rw [← e,add_comm,add_vadd] at eq
  have rot : circle P s +ᵥ a.chart (disk b x) = a.chart (disk b ((s.toCircle:ℂ)*x)) :=
    d.acts _ (k.source hx)
  rw [rot] at eq
  have m : (s.toCircle:ℂ)*x ∈ ball 0 r := by simpa [mem_ball,norm_mul] using hx
  obtain ⟨u₀,f⟩ := k.unique u _ _ m hy eq
  exact ⟨s,by rw [← e,u₀]; simp [circle],f⟩

theorem half [ContinuousVAdd Torus H] (h : Quotient q) : Local q p := by
  let F (x : ℝ) := a.chart (disk b (x:ℂ))
  have inc (x : ℝ) (hx : x ∈ Ico 0 r) : (x:ℂ) ∈ ball 0 r := by
    simpa [mem_ball,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  refine ⟨r,k.pos,F,by simp [F,a.center],
    Or.inr ⟨P,d.primitive,⟨?_,?_,?_⟩,d.stabilizer,?_⟩⟩
  · exact a.chart.continuousOn.comp
      ((disk b).continuous.comp Complex.continuous_ofReal).continuousOn
      (fun x hx => k.source (inc x hx))
  · intro x hx y hy e
    obtain ⟨t,ht⟩ := (h.fibers _ _).mp e
    obtain ⟨s,_,hs⟩ := d.compare k (inc x hx) (inc y hy) ht
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
      using congrArg norm hs
  · intro U o
    let V := ball (0:ℂ) r ∩ (norm ⁻¹' U)
    have v : IsOpen V := isOpen_ball.inter (o.preimage continuous_norm)
    have eq : (q ∘ F) '' (Ico 0 r ∩ U) = (q ∘ a.chart ∘ disk b) '' V := by
      ext y
      constructor
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        exact ⟨↑x,⟨inc x hx,show ‖(x:ℂ)‖ ∈ U by
          simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hy⟩,rfl⟩
      rintro ⟨z,⟨hz,hu⟩,rfl⟩
      have hw : ‖z‖ ∈ Ico 0 r := ⟨norm_nonneg _,by simpa [mem_ball] using hz⟩
      obtain ⟨t,ht⟩ := polar z
      refine ⟨‖z‖,⟨hw,hu⟩,(h.fibers _ _).mpr ⟨circle P t,?_⟩⟩
      have e : circle P t +ᵥ F ‖z‖ = a.chart (disk b ((t.toCircle:ℂ)*↑‖z‖)) :=
        d.acts _ (k.source (inc _ hw))
      rwa [← ht] at e
    rw [eq]
    exact k.quotient_open h v inter_subset_left
  intro x hx t ht
  have m := inc x ⟨hx.1.le,hx.2⟩
  obtain ⟨s,rfl,hs⟩ := d.compare k m m ht
  have j : (s.toCircle:ℂ)=1 :=
    mul_right_cancel₀ (show (x:ℂ)≠0 by exact_mod_cast hx.1.ne') (hs.trans (one_mul _).symm)
  have z : s=0 := toCircle_inj (by simp [j])
  simp [z,circle]

end Axis

theorem local_slice [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H]
    (h : Quotient q) (g : Geometry H) (p : H) (o : Oriented (g.chart p)) : Local q p := by
  rcases g.isotropy (g.chart p) o with ⟨i,f⟩|⟨b,P,Q,d⟩
  · exact principal h _ i f
  obtain ⟨r,k⟩ := d.tubular
  exact d.half k h

#print axioms Axis.tubular
#print axioms Axis.compare
#print axioms Axis.half
#print axioms local_slice
end PC3461.Action
end
