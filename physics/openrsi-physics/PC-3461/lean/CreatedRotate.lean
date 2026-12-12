import CreatedAction
import CreatedSmooth

/- Compatibility of the centered tensors on all chart overlaps
and under every angular translate. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Created
open Global LensTorus PC3461.Action PC3461.Field
variable {n : ℕ} [NeZero n] {q : (ZMod n)ˣ} {M : Space}
    {p r : Horizon q} (j : Center p) (k : Center r)
    {x : T} {t : Torus} (hx : x ∈ j.chart.source) (hy : t +ᵥ j.chart x ∈ k.chart.target)

namespace Center

def turn (t : Torus) := Field.transition j.chart k.chart t
def handover (t : Torus) := offset k.base ∘ j.turn k t ∘ (offset j.base).symm
theorem paired (t : Torus) (x : T) :
    j.handover k t (offset j.base x)=offset k.base (j.turn k t x) := by
  simp [handover]

include hx hy

theorem smooth_turn : ContDiffAt ℝ ∞ (j.turn k t) x := by
  obtain ⟨u,rfl⟩ := LensLattice.surjective t
  exact (j.moves k (u,x) hx hy).comp (f:=fun y : T => (u,y)) x (by fun_prop)

omit hx in
theorem target : j.turn k t x ∈ k.chart.source := k.chart.map_target hy

theorem handover_rep :
    Pair.Represents q q (Spherical.rotation q t) j.s j.ψ k.s k.ψ
      (j.handover k t) (offset j.base x) := by
  have g := (continuous_const_vadd t).continuousAt.comp (j.chart.continuousAt hx)
  have a : Tendsto (offset j.base).symm (𝓝 (offset j.base x)) (𝓝 x) := by
    simpa using (offset j.base).symm.continuous.tendsto (offset j.base x)
  filter_upwards [a.eventually (g.eventually (k.chart.open_target.eventually_mem hy))] with y iy
  let z := (offset j.base).symm y
  have e : k.chart (j.turn k t z)=t +ᵥ j.chart z := k.chart.right_inv iy
  rw [j.rep,k.rep,show offset j.base z=y from (offset j.base).apply_symm_apply y] at e
  exact e

theorem smooth_handover : ContDiffAt ℝ ∞ (j.handover k t) (offset j.base x) := by
  have h : ContDiffAt ℝ ∞ (j.turn k t) ((offset j.base).symm (offset j.base x)) := by
    rw [Homeomorph.symm_apply_apply]
    exact j.smooth_turn k hx hy
  exact (offset_smooth k.base).contDiffAt.comp _ (h.comp _ (reverse_smooth j.base).contDiffAt)

theorem handover_D (u : T) :
    fderiv ℝ (j.handover k t) (offset j.base x) (lin u)=lin (fderiv ℝ (j.turn k t) x u) := by
  have e : j.handover k t ∘ offset j.base = offset k.base ∘ j.turn k t :=
    funext (j.paired k t)
  have d := ((j.smooth_handover k hx hy).differentiableAt (by simp)).hasFDerivAt.comp x
    (offset_D j.base x)
  rw [e] at d
  exact DFunLike.congr_fun (d.unique ((offset_D k.base _).comp x
    ((j.smooth_turn k hx hy).differentiableAt (by simp)).hasFDerivAt)) u

theorem invariant (fa : Full M) (ha : Twisted M)
    (A : Atlas.Filling M j.s) (D : Atlas.Filling M k.s) (Λ : ℝ) :
    let f := j.turn k t
    (∀ u w, G Λ D.field (offset k.base (f x)) (fderiv ℝ f x u) (fderiv ℝ f x w) =
      G Λ A.field (offset j.base x) u w) ∧
    ∀ u, B D.field (offset k.base (f x)) (fderiv ℝ f x u)=B A.field (offset j.base x) u := by
  have b := j.inside x hx
  have c := k.inside _ (j.target k hy)
  have d : j.handover k t (offset j.base x) ∈ Pair.solid := by rw [paired]; exact c
  have i := ((Spherical.rotation_preserves q fa ha t).1 _ _ _ _ j.sign k.sign A D _ b _
    (j.smooth_handover k hx hy).continuousAt d (j.handover_rep k hx hy)).2
  have e (u : T) :
      Pair.metric D.field (offset k.base (j.turn k t x)) (lin (fderiv ℝ (j.turn k t) x u)) =
        Pair.metric A.field (offset j.base x) (lin u) ∧
      Pair.form D.field (offset k.base (j.turn k t x)) (lin (fderiv ℝ (j.turn k t) x u)) =
        Pair.form A.field (offset j.base x) (lin u) := by
    have z := i (lin u)
    rw [paired,Pair.D,j.handover_D k hx hy] at z
    exact ⟨z.1.symm,z.2.symm⟩
  dsimp only
  constructor
  · intro u w
    rw [polar D fa ha k.sign Λ c,polar A fa ha j.sign Λ b,← map_add,
      (e _).1,(e _).1,(e _).1]
  intro u
  rw [covector D fa ha k.sign c,covector A fa ha j.sign b,(e _).2]

end Center
#print axioms Center.invariant
end PC3461.Created
end
