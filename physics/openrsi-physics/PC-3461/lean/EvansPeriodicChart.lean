import EvansCutoffPeriods

/-! Differentiation respects the joint period lattice of the two
physical phases. Each lift is tested on identical small translations
of the real coordinate chart, even in directions transverse to a
torus orbit. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

abbrev RealChart := Idx → ℝ

def realPatch (d : ℝ) : Set RealChart :=
  {x | x 4 ∈ Ioo (0:ℝ) d ∧ x 2 ∈ Ioo (-1:ℝ) 1}

theorem realPatch_open (d : ℝ) : IsOpen (realPatch d) :=
  (isOpen_Ioo.preimage (continuous_apply (4:Idx))).inter
    (isOpen_Ioo.preimage (continuous_apply (2:Idx)))

def phasePoint (t τ μ : ℝ) (a : ℝ × ℝ) : RealChart := ![τ,a.1,μ,a.2,t]

def periodicOn (d : ℝ) (f : RealChart → ℝ) : Prop :=
  ∀ (t : ℝ), t ∈ Ioo (0:ℝ) d → ∀ (τ μ : ℝ), μ ∈ Ioo (-1:ℝ) 1 →
    ∀ a b : ℝ × ℝ, hopf a.1 + azimuth a.2 = hopf b.1 + azimuth b.2 →
      f (phasePoint t τ μ a) = f (phasePoint t τ μ b)

theorem phasePoint_add (t τ μ : ℝ) (a : ℝ × ℝ) (z : RealChart) :
    phasePoint t τ μ a + z = phasePoint (t + z 4) (τ + z 0) (μ + z 2)
      (a.1 + z 1, a.2 + z 3) := by
  funext i
  fin_cases i <;> rfl

theorem phase_add (a b : ℝ × ℝ) :
    hopf (a.1+b.1) + azimuth (a.2+b.2) =
      (hopf a.1 + azimuth a.2) + (hopf b.1 + azimuth b.2) := by
  have h (p q : ℝ) : hopf (p+q) = hopf p + hopf q := by
    simp [hopf,add_div]
  have g (p q : ℝ) : azimuth (p+q) = azimuth p + azimuth q := by
    simp [azimuth,add_div]
    exact add_comm _ _
  rw [h,g,add_add_add_comm]

theorem periodic_gradient {d : ℝ} {f : RealChart → ℝ}
    (hf : ContDiffOn ℝ 1 f (realPatch d)) (hp : periodicOn d f) (v : RealChart) :
    periodicOn d (fun x => fderiv ℝ f x v) := by
  intro t ht τ μ hm a b he
  have hd (p : ℝ × ℝ) : HasFDerivAt (fun z => f (phasePoint t τ μ p + z))
      (fderiv ℝ f (phasePoint t τ μ p)) 0 := by
    have hx : phasePoint t τ μ p ∈ realPatch d := ⟨ht,hm⟩
    have h := (hf.differentiableOn one_ne_zero _ hx).differentiableAt
      ((realPatch_open d).mem_nhds hx)
    have hg := (hasFDerivAt_id (𝕜 := ℝ) (0:RealChart)).const_add (phasePoint t τ μ p)
    have hy : HasFDerivAt f (fderiv ℝ f (phasePoint t τ μ p))
        (phasePoint t τ μ p + id 0) := by simpa using h.hasFDerivAt
    exact hy.comp 0 hg
  have hx : phasePoint t τ μ a ∈ realPatch d := ⟨ht,hm⟩
  have hs : ContinuousAt (fun z => phasePoint t τ μ a + z) (0:RealChart) :=
    continuousAt_const.add continuousAt_id
  have hh : (fun z => f (phasePoint t τ μ a + z)) =ᶠ[𝓝 0]
      (fun z => f (phasePoint t τ μ b + z)) := by
    filter_upwards [hs.eventually ((realPatch_open d).eventually_mem (by simpa using hx))]
      with z hz
    rw [phasePoint_add,phasePoint_add]
    exact hp _ hz.1 _ _ hz.2 _ _ (by
      rw [phase_add a (z 1,z 3),phase_add b (z 1,z 3),he])
  exact congrArg (fun L : RealChart →L[ℝ] ℝ => L v)
    ((hd a).unique ((hd b).congr_of_eventuallyEq hh))

#print axioms realPatch_open
#print axioms periodic_gradient
end PC3461.Evans.Geometry
