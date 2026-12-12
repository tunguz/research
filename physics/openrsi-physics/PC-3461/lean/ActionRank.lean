import ActionReflection

/- An orthogonal map fixing the two independent orbit directions is
determined by its sign on the normal line. The only possible
exceptional stabilizer has precisely two elements. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}
  {a : Normal p} {s t : Torus} {n : T}

abbrev line (n : T) := ContinuousLinearMap.toSpanSingleton ℝ n

structure RankTwo (a : Normal p) (n : T) : Prop where
  unit : dot n n=1
  normal : ∀ v, dot n (velocity a.chart v)=0
  transverse : Transverse a (ContinuousLinearMap.id ℝ Plane) (line n)

namespace RankTwo
variable (r : RankTwo a n)
include r

theorem span (x : T) : ∃ v : Plane, ∃ z : ℝ, velocity a.chart v+z • n=x := by
  let D := (velocity a.chart).coprod (line n)
  have f : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro w hw
    exact Prod.ext (r.transverse.kernel _ _ hw).1 (r.transverse.kernel _ _ hw).2
  have s : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap)
      r.transverse.dim).mp f
  obtain ⟨⟨v,z⟩,e⟩ := s x
  exact ⟨v,z,e⟩

variable [ContinuousVAdd Torus H]

theorem sign (ht : t +ᵥ p=p) : R a.chart t n=n ∨ R a.chart t n= -n := by
  obtain ⟨v,z,h⟩ := r.span (R a.chart t n)
  have d : dot (R a.chart t n) (velocity a.chart v)=0 := by
    calc
      _ = dot (R a.chart t n) (R a.chart t (velocity a.chart v)) := by rw [a.R_fix ht]
      _ = _ := by rw [a.metric _ ht,r.normal]
  rw [← h,dot_comm,dot_add,dot_smul,dot_comm _ n,r.normal,mul_zero,add_zero] at d
  have w : velocity a.chart v=0 := by
    by_contra u
    exact (dot_pos u).ne' d
  rw [w,zero_add] at h
  have m := a.metric _ ht n n
  rw [← h,dot_smul',dot_smul,r.unit,mul_one,← sq] at m
  rw [← h]
  rcases sq_eq_one_iff.mp m with e|e <;> simp [e]

variable [T2Space H] [PreconnectedSpace H]

theorem separate (g : Geometry H) (ht : t +ᵥ p=p) (hs : s +ᵥ p=p)
    (e : R a.chart t n=R a.chart s n) : t=s := by
  apply g.separate a ht hs
  intro x
  obtain ⟨v,z,rfl⟩ := r.span x
  rw [map_add,map_add,map_smul,map_smul,a.R_fix ht,a.R_fix hs,e]

theorem identity (g : Geometry H) (ht : t +ᵥ p=p) (e : R a.chart t n=n) : t=0 :=
  r.separate g ht (zero_vadd _ _) (e.trans (a.R_zero _).symm)

theorem flip (g : Geometry H) (ht : t +ᵥ p=p) (nt : t ≠ 0) : R a.chart t n= -n :=
  (r.sign ht).resolve_left (fun e => nt (r.identity g ht e))

theorem torsion (g : Geometry H) (t : Torus) (ht : t +ᵥ p=p) : (2:ℤ) • t=0 := by
  by_cases nt : t=0
  · simp [nt]
  rw [two_smul]
  exact r.identity g (by rw [add_vadd,ht,ht]) (by
    rw [a.R_add ht ht,r.flip g ht nt,map_neg,r.flip g ht nt,neg_neg])

theorem order_two (g : Geometry H) (ht : t +ᵥ p=p) (nt : t ≠ 0) (s : Torus) :
    s +ᵥ p=p ↔ s=0 ∨ s=t := by
  constructor
  · intro hs
    by_cases ns : s=0
    · exact Or.inl ns
    exact Or.inr (r.separate g hs ht ((r.flip g hs ns).trans (r.flip g ht nt).symm))
  rintro (rfl|rfl)
  · exact zero_vadd _ _
  exact ht

theorem reflect (g : Geometry H) (ht : t +ᵥ p=p) (nt : t ≠ 0) {x : ℝ}
    (hx : line n x ∈ a.chart.source) :
    t +ᵥ a.chart (line n x) = a.chart (line n (-x)) := by
  rw [a.radial t ht _ hx]
  simp [line,r.flip g ht nt]

#print axioms span
#print axioms sign
#print axioms torsion
#print axioms order_two
#print axioms reflect
end RankTwo
end PC3461.Action
end
