import PairRestrict

/- Equivalence of isometry of the horizon pair and isometry of the
throat. In the forward direction the product extension itself is an
isometry. In the reverse direction any spacetime isometry gives the
profile and label test, and a canonical horizon isometry then exists. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {s ψ t χ : ℝ} {x y : T}
    {f : T → T} {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {φ : Horizon q ≃ₜ Horizon w}

theorem Represents.up (h : Represents q w φ s ψ t χ f x) (U R : ℝ) :
    Atlas.Represents q w (promote φ) s ψ t χ (extend f) (U,R,x) := by
  filter_upwards [Cone.tail.continuous.continuousAt.eventually
    (show Represents q w φ s ψ t χ f (Cone.tail (U,R,x)) from h)] with y hy
  exact congrArg (fun z => (v y,r y,z)) hy

theorem landing (hb : Twisted b)
    (iso : Atlas.Preserves a b q w (promote φ)) : Preserves a b q w φ := by
  intro s ψ t χ hs ht A B x hx f cf hf h
  have step {y : T} (hy : y ∈ solid) (fy : f y ∈ solid)
      (cy : ContinuousAt f y) (rep : Represents q w φ s ψ t χ f y) (R : ℝ) :
      ContDiffAt ℝ ∞ (extend f) (0,R,y) ∧
      ∀ u, A.field (0,R,y) u = B.field (extend f (0,R,y))
        (AdSGeometry.D (extend f) (0,R,y) u) := by
    have c : ContinuousAt (extend f) (0,R,y) :=
      v.continuous.continuousAt.prodMk_nhds (r.continuous.continuousAt.prodMk_nhds
        (cy.comp Cone.tail.continuous.continuousAt))
    exact iso s ψ t χ hs ht A B (0,R,y) hy (extend f) c fy (rep.up 0 R)
  have sm : ContDiffAt ℝ ∞ f x := Cone.tail.contDiff.contDiffAt.comp x
    ((step hx hf cf h 0).1.comp x Cone.inc.contDiff.contDiffAt)
  refine ⟨sm,Transfer.eqAt ?_ (sm.differentiableAt (by simp))
    ((warp_smooth B hb ht hf).differentiableAt (by simp))⟩
  filter_upwards [solid_open.eventually_mem hx,cf.eventually (solid_open.eventually_mem hf),
    (sm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),h.eventually_nhds]
    with y hy fy dy he
  intro R u
  have e := (step hy fy dy.continuousAt he R).2 u
  rw [dext (x:=(0,R,y)) (dy.differentiableAt (by simp))] at e
  exact e

theorem product_iff (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    Preserves a b q w φ ↔ Atlas.Preserves a b q w (promote φ) :=
  ⟨fun h => Atlas.extend fa fb ha hb ((h.reg fa fb ha hb).extend_map fa fb ha hb),landing hb⟩

theorem classification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Horizon q ≃ₜ Horizon w, Preserves a b q w φ) ↔
      m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  constructor
  · rintro ⟨φ,h⟩
    exact (Atlas.classification q w fa fb ha hb).mp ⟨_,(product_iff fa fb ha hb).mp h⟩
  rintro ⟨rfl,kk,u,sg,same,lab⟩
  have l := eq_of_heq lab
  exact ⟨exchangeHomeo l,landing hb (Atlas.extend fa fb ha hb
    (sufficient fa fb ha hb kk sg same l))⟩

theorem isometry_iff (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Horizon q ≃ₜ Horizon w, Preserves a b q w φ) ↔
    (∃ Φ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a b q w Φ) :=
  (classification q w fa fb ha hb).trans (Atlas.classification q w fa fb ha hb).symm

#print axioms landing
#print axioms product_iff
#print axioms classification
#print axioms isometry_iff
end PC3461.Pair
end
