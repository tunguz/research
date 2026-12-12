import ActionOrbit

/- A common unit tangent to the orbit identifies the stabilizer
action with multiplication on a complex plane. A nonzero vector
in the velocity kernel supplies the entire circle of rotations. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus Orbit

def angle (z : ℂ) (h : ‖z‖=1) : UnitAddCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using h⟩

theorem angle_to (z : ℂ) (h : ‖z‖=1) : ((angle z h).toCircle : ℂ) = z := by
  erw [← AddCircle.homeomorphCircle_apply one_ne_zero,angle,Homeomorph.apply_symm_apply]

theorem angle_cont {z : ℝ → ℂ} (c : Continuous z) (h : ∀ t, ‖z t‖=1) :
    Continuous (fun t => angle (z t) (h t)) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
    (c.subtype_mk (fun t => by change z t ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using h t))

theorem toCircle_inj : Function.Injective (fun s : UnitAddCircle => (s.toCircle:ℂ)) := by
  intro s t h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}

structure Aligned (a : Normal p) (b : Frame) : Prop where
  along : ∃ v : Plane, velocity a.chart v=b.e
  oriented : Oriented a
  fixed : ∀ t : Torus, t +ᵥ p=p → R a.chart t b.e=b.e

variable [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H]

theorem Geometry.aligned (g : Geometry H) (a : Normal p) (o : Oriented a) :
    ∃ b : Frame, Aligned a b := by
  obtain ⟨v,hv⟩ := g.has_velocity a
  obtain ⟨b,hb⟩ := Frame.exists_frame hv
  have ev : velocity a.chart ((size (velocity a.chart v))⁻¹ • v) = b.e := by
    rw [map_smul]
    exact (congrArg ((size (velocity a.chart v))⁻¹ • ·) hb).trans
      (inv_smul_smul₀ (size_pos hv).ne' _)
  refine ⟨b,⟨_,ev⟩,o,?_⟩
  intro t ht
  rw [← ev,a.R_fix ht]

namespace Aligned
variable {a : Normal p} {b : Frame} (d : Aligned a b)
include d

omit [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H] in
theorem norm (t : Torus) (h : t +ᵥ p=p) :
    ‖phase b (R a.chart t)‖=1 := Frame.norm_phase (d.oriented t h) (d.fixed t h)

omit [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H] in
theorem rotate (t : Torus) (h : t +ᵥ p=p) (x : T) :
    R a.chart t (b.combine x) = b.combine (x.1,phase b (R a.chart t)*x.2) :=
  Frame.rotate (d.oriented t h) (d.fixed t h) x

theorem injective (g : Geometry H) {s t : Torus} (hs : s +ᵥ p=p) (ht : t +ᵥ p=p)
    (e : phase b (R a.chart s) = phase b (R a.chart t)) : s=t := by
  apply g.separate a hs ht
  intro y
  obtain ⟨x,rfl⟩ := b.bijective.surjective y
  rw [d.rotate s hs,d.rotate t ht,e]

omit [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H] in
theorem phase_zero : phase b (R a.chart 0) = 1 := by
  have h := d.rotate 0 (zero_vadd _ _) (0,1)
  rw [a.R_zero] at h
  simpa using (congrArg Prod.snd (b.bijective.injective h)).symm

theorem primitive_axis (g : Geometry H) {v : Plane} (hv : v ≠ 0)
    (ev : velocity a.chart v=0) :
    ∃ P : Rod, IsCoprime P.1 P.2 ∧ ∀ s : UnitAddCircle,
      circle P s +ᵥ p=p ∧ phase b (R a.chart (circle P s))=s.toCircle := by
  have f := a.kernel.mp ev
  let z (t : ℝ) := phase b (R a.chart (flow v t))
  have h (t : ℝ) : ‖z t‖=1 := d.norm _ (f t)
  let F (t : ℝ) := angle (z t) (h t)
  have c : Continuous F := angle_cont ((phase_cont b).comp (a.flow_continuous f)) h
  have e (t : ℝ) : ((F t).toCircle:ℂ)=z t := angle_to _ _
  have add (t u : ℝ) : F (t+u)=F t+F u := by
    apply toCircle_inj
    simp only [e,AddCircle.toCircle_add,Circle.coe_mul]
    unfold z
    rw [flow_add]
    exact Frame.phase_add (d.oriented _ (f t)) (d.fixed _ (f t))
      (d.oriented _ (f u)) (d.fixed _ (f u)) (a.R_add (f t) (f u))
  have k (t : ℝ) : F t=0 ↔ flow v t=0 := by
    constructor
    · intro ht
      apply d.injective g (f t) (zero_vadd _ _)
      change z t = _
      rw [← e,ht,d.phase_zero]
      simp
    intro ht
    apply toCircle_inj
    change ((F t).toCircle:ℂ)=_
    rw [e]
    simp [z,ht,d.phase_zero]
  obtain ⟨P,hP,l,hl,_,u⟩ := rod_of_flow hv c add k
  refine ⟨P,hP,?_⟩
  intro s
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective s
  have eq := (u (x/l)).1
  rw [div_mul_cancel₀ _ hl] at eq
  rw [← hx,← eq,← (u _).2]
  exact ⟨f _,(e _).symm⟩

theorem full_rank (g : Geometry H) (i : Function.Injective (velocity a.chart)) :
    ∀ t : Torus, t +ᵥ p=p → t=0 := by
  intro t ht
  by_contra hn
  have m : phase b (R a.chart t) ≠ 1 :=
    fun h => hn (d.injective g ht (zero_vadd _ _) (h.trans d.phase_zero.symm))
  obtain ⟨v,hv⟩ := d.along
  have c (u : Plane) : ∃ x : ℝ, u=x • v := by
    obtain ⟨x,hx⟩ := Frame.pinned (d.oriented _ ht) (d.fixed _ ht) m (a.R_fix ht u)
    exact ⟨x,i (by rw [map_smul,hv,hx])⟩
  obtain ⟨x,hx⟩ := c (1,0)
  obtain ⟨y,hy⟩ := c (0,1)
  have a₁ : (1:ℝ)=x*v.1 := congrArg Prod.fst hx
  have a₂ : (0:ℝ)=x*v.2 := congrArg Prod.snd hx
  have b₂ : (1:ℝ)=y*v.2 := congrArg Prod.snd hy
  rcases mul_eq_zero.mp a₂.symm with j|j
  · simp [j] at a₁
  simp [j] at b₂

#print axioms injective
#print axioms primitive_axis
#print axioms full_rank
end Aligned
end PC3461.Action
end
