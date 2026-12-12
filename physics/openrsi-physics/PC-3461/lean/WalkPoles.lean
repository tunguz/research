import WalkEvaluate
import RadialPolar

/- Match each one-sided coefficient germ with the oriented Cartesian disk of the same primitive action. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}
namespace Track
variable (k : Track a d) {p : H} {n : T} {b t z : ℝ} {w : Torus}
local notation "I" => Icc 0 k.L
local notation "J" => Ioo 0 k.L

variable [ContinuousVAdd Torus H]
def Foot (k : Track a d) (s : ℝ) (P : Rod) :=
  ∃ (p : H) (b : Frame) (Q : Rod) (t : Torus), Axis (a.action.chart p) b P Q ∧
    ∀ᶠ u in 𝓝[≥] (0:ℝ), k.path (k.raw.ray s u)=t +ᵥ a.coord p (u • b.f)

theorem foot {s : ℝ} (e : (t=0 ∧ s=1) ∨ (t=k.L ∧ s= -1)) :
    ∃ (P : Rod) (c : Polar.Chart k.raw s),
      c.u=rod P ∧ Line.AxisAt (k.path t) P ∧ k.Foot s P := by
  have ht : t ∈ I := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact left_mem_Icc.mpr k.positive.le
    exact right_mem_Icc.mpr k.positive.le
  obtain ⟨p,n,z,b,w,h,u,v⟩ := k.represent ht
  have m : (k.pos t=left ∧ s=1) ∨ (k.pos t=right ∧ s= -1) := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨k.pos_zero,rfl⟩
    exact Or.inr ⟨k.pos_L,rfl⟩
  rcases u with ⟨i,_⟩|⟨u,rfl,r,P,Q,c,rfl⟩
  · rcases m with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] at i
    · exact (lt_irrefl _ i.1).elim
    exact (lt_irrefl _ i.2).elim
  have b₀ : b=s := by
    have ne : left ≠ right := fun k => by
      have := congrArg Subtype.val k
      norm_num [left,right] at this
    rcases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases m with ⟨m,rfl⟩|⟨m,rfl⟩
    all_goals first | rfl | exact (ne (m.symm.trans u)).elim | exact (ne (u.symm.trans m)).elim
  subst b
  have cp : d.σ p = d.σ (k.path t) := by
    have q := v.self_of_nhdsWithin ht
    simp only [sub_self,zero_mul,zero_add,zero_smul,Data.coord,(a.action.chart p).center] at q
    exact (d.quotient.fibers _ _).mpr ⟨w,q.symm⟩
  have l := k.evaluate (p:=p) (n:=r.f) (z:=0)
    (by rw [zero_smul]; exact (a.action.chart _).at_zero) v
  have tend : Tendsto (k.raw.ray s) (𝓝[≥] (0:ℝ)) (𝓝[I] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    have eq : k.raw.ray s 0=t := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [raw]
    refine ⟨eq ▸ ((Raw.Axis.dRay k.raw s 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds),?_⟩
    filter_upwards [Icc_mem_nhdsGE k.positive] with y hy
    rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
    · rwa [Raw.ray_left]
    rw [Raw.ray_right]
    exact ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  obtain ⟨o,j⟩ := Field.polar (k:=k.raw) a c h k.positive (by
    filter_upwards [tend.eventually l] with y hy
    have e' : 0+(k.raw.ray s y-t)*s=y := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [raw]
    rwa [e'] at hy)
  refine ⟨P,o,j,Line.same_axis d.quotient cp P ⟨c.primitive,c.stabilizer⟩,p,r,Q,w,c,?_⟩
  filter_upwards [tend.eventually v] with y hy
  have e' : 0+(k.raw.ray s y-t)*s=y := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [raw]
  rwa [e'] at hy

theorem endpoint {s : ℝ} (e : (t=0 ∧ s=1) ∨ (t=k.L ∧ s= -1)) :
    ∃ (P : Rod) (c : Polar.Chart k.raw s),
      c.u=rod P ∧ Line.AxisAt (k.path t) P := by
  obtain ⟨P,c,h,l,_⟩ := k.foot e
  exact ⟨P,c,h,l⟩

end Track

#print axioms Track.foot
#print axioms Track.endpoint
end PC3461.Walk
end
