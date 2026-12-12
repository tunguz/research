import NormalLinear

/- Restrict the initial normal charts to the smaller radial balls.
Coordinates, all transition functions and both fields are unchanged.
The restricted charts satisfy the geometric action interface. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Field.Atlas
open LensTorus PC3461.Action
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {a : Atlas H} {p : H} {r : ℝ}

def Region.normal (j : a.Region p r) : Normal p where
  chart := (a.coord p).restrOpen (round r) (round_open _)
  at_zero := ⟨a.at_zero _,round_zero j.pos⟩
  center := a.point _
  smooth := fun t u hu ht => (a.smooth p p (t,u) hu.1 ht.1).of_le (by simp)
  metric := fun _ ht => a.orthogonal ht
  radial := fun _ ht _ hx => j.radial ht hx.2

def restrict (a : Atlas H) (r : H → ℝ) (j : ∀ p, a.Region p (r p)) : Data H where
  action := ⟨fun p => (j p).normal,a.effective⟩
  g := a.g
  h := a.h
  smooth_g := fun p u hu => a.smooth_g p u hu.1
  smooth_h := fun p u hu => a.smooth_h p u hu.1
  sym := fun p u hu => a.sym p u hu.1
  positive := fun p u hu => a.positive p u hu.1
  gauss := fun p u hu => a.gauss p u hu.1
  center := a.center
  smooth := fun p q x hx ht => a.smooth p q x hx.1 ht.1
  invariant := fun p q t u hu ht => a.invariant p q t u hu.1 ht.1

structure Agreement (a : Atlas H) (d : Data H) : Prop where
  metric : d.g=a.g
  form : d.h=a.h
  source : ∀ p, (d.coord p).source ⊆ (a.coord p).source
  centered : ∀ p, (d.coord p).source ∈ 𝓝 0
  chart : ∀ p x, d.coord p x = a.coord p x
  inverse : ∀ p y, (d.coord p).symm y=(a.coord p).symm y
  transitions : ∀ p q t, transition (d.coord p) (d.coord q) t=transition (a.coord p) (a.coord q) t
  invariant_ball : ∀ p (t : Torus), t +ᵥ p=p → ∀ x ∈ (d.coord p).source,
    R (d.coord p) t x ∈ (d.coord p).source

theorem data [ContinuousVAdd Torus H] [T2Space H] (a : Atlas H) :
    ∃ d : Data H, Agreement a d := by
  choose r j using a.region
  let d := a.restrict r j
  refine ⟨d,rfl,rfl,fun _ _ hx => hx.1,
    fun p => (d.coord p).open_source.mem_nhds (d.action.chart p).at_zero,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro p t ht x hx
  have k : dot x x < (r p)^2 := hx.2
  have m : R (a.coord p) t x ∈ round (r p) := by
    change dot _ _ < _
    rw [a.orthogonal ht]
    exact k
  exact ⟨(j p).source m,m⟩

#print axioms Region.normal
#print axioms restrict
#print axioms data
end PC3461.Field.Atlas
end
