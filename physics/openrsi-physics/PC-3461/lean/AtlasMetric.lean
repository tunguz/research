import AtlasRegular
import SmoothLift

/- Metric isometries in the atlas covering the *entire* quotient.
The definition quantifies over every continuous local representative.
No assumption about the axis set or the chart decomposition occurs in
the regular-overlap hypothesis used to prove this condition. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    {s ψ t χ : ℝ} {x : E} {f : E → E} {φ : Spacetime q ≃ₜ Spacetime w}

def Preserves (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (φ : Spacetime q → Spacetime w) : Prop :=
  ∀ s ψ t χ : ℝ, s^2=1 → t^2=1 → ∀ (A : Filling a s) (B : Filling b t),
  ∀ x ∈ dom, ∀ f : E → E, ContinuousAt f x → f x ∈ dom → Represents q w φ s ψ t χ f x →
    ContDiffAt ℝ ∞ f x ∧ ∀ u, A.field x u = B.field (f x) (D f x u)

theorem frequent (ha : Twisted a) (hb : Twisted b)
    (φ : Spacetime q ≃ₜ Spacetime w) (s ψ : ℝ) (hx : x ∈ dom) :
    ∃ᶠ y in 𝓝 x, project q s ψ y ∈ projection a q '' band ∧
      φ (project q s ψ y) ∈ projection b w '' band := by
  have src := ambient ha q
  have tgt := ambient hb w
  have d := src.dense.inter_of_isOpen_left (tgt.dense.preimage φ.isOpenMap) src.isOpen
  obtain ⟨e,he,eq⟩ := chart q s ψ _ hx
  rw [eq]
  have c := mem_closure_iff_frequently.mp (d (e x))
  rw [← e.map_nhds_eq he,frequently_map] at c
  exact c

theorem extend (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) : Preserves a b q w φ := by
  intro s ψ t χ hs ht A B x hx f cf hf h
  have sm := h.smooth (eq.smoothLift ha hb) hx hf cf
  refine ⟨sm,fun u => ?_⟩
  have cl : ContinuousAt (fun y => A.field y u) x :=
    (A.smooth ha hs hx u).continuousAt.comp (f := fun y : E => (y,u))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  have dr : ContinuousAt (fun y => D f y u) x :=
    (sm.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have cr : ContinuousAt (fun y => B.field (f y) (D f y u)) x :=
    (B.smooth hb ht hf (D f x u)).continuousAt.comp (f := fun y => (f y,D f y u))
      (cf.prodMk_nhds dr)
  apply tendsto_nhds_unique_of_frequently_eq cl.tendsto cr.tendsto
  have ev := ((sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  apply ((frequent ha hb φ s ψ hx).and_eventually
    ((opened.eventually_mem hx).and ((cf.eventually (opened.eventually_mem hf)).and
      (ev.and (show Represents q w φ s ψ t χ f x from h).eventually_nhds)))).mono
  rintro y ⟨⟨hy,hz⟩,h1,h2,df,rep'⟩
  have here : project w t χ (f y) = φ (project q s ψ y) := rep'.self_of_nhds
  rw [← here] at hz
  exact Represents.regular A B fa fb ha hb eq hs ht h1 h2 ((interior ha q hs ψ h1).mp hy)
    ((interior hb w ht χ h2).mp hz) (df.differentiableAt (by simp)) rep' u

theorem consistent (fa : Full a) (ha : Twisted a) (q : (ZMod m)ˣ) :
    Preserves a a q q (Homeomorph.refl _) :=
  extend fa fa ha ha (Global.identity fa ha q)

#print axioms frequent
#print axioms extend
#print axioms consistent
end PC3461.Atlas
end
